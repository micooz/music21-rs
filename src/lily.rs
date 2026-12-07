//! LilyPond, written as music21's `lily.translate` writes it.
//!
//! music21 builds a tree of LilyPond objects (`lily.lilyObjects`) and writes
//! it out, each object indented by how many objects stand above it -- which
//! depends on the order the tree was put together in, since an object takes
//! the parent it was last given as an attribute, or the first list it was
//! put in, and none when it is appended to a list afterwards. The tree is
//! kept here as music21 builds it, parents and all, so the text comes out
//! as music21's does, space for space.
//!
//! ```
//! use music21::lily::{LilyOptions, to_lilypond};
//! use music21::tinynotation::from_tiny_notation;
//!
//! let line = from_tiny_notation("4/4 c4 d8 e f#4. g8")?;
//! let text = to_lilypond(&line, &LilyOptions::default())?;
//! assert!(text.starts_with("\\version \"2.24\""));
//! assert!(text.contains("fis' 4."));
//! # Ok::<(), music21::Error>(())
//! ```

mod beams;

use crate::bar::{BarlineType, RepeatDirection};
use crate::chord::Chord;
use crate::clef::Clef;
use crate::defaults::FloatType;
use crate::duration::Duration;
use crate::error::{Error, Result};
use crate::expressions::Expression;
use crate::key::Key;
use crate::metadata::Metadata;
use crate::meter::TimeSignature;
use crate::notation::{Beams, StemDirection, Syllabic, TieType};
use crate::note::Note;
use crate::pitch::Pitch;
use crate::rest::Rest;
use crate::stream::{Stream, StreamElement, StreamKind};
use crate::tempo::MetronomeMark;
use std::collections::HashMap;

/// How a LilyPond file is written.
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[non_exhaustive]
pub struct LilyOptions {
    /// The LilyPond version the file says it is for, major and minor:
    /// music21 asks the LilyPond it finds installed.
    pub version: (u32, u32),
}

impl Default for LilyOptions {
    fn default() -> Self {
        Self { version: (2, 24) }
    }
}

fn lily_error(message: impl Into<String>) -> Error {
    Error::Notation(message.into())
}

// ------------------------------------------------------------------ tree

/// A child of a LilyPond object: another object, or text as it stands.
#[derive(Clone, Debug)]
enum Item {
    Node(usize),
    Text(String),
}

/// The kinds of music21's LilyPond objects this writer makes.
#[derive(Clone, Debug)]
enum Kind {
    Top {
        contents: Vec<Item>,
    },
    Header {
        body: Option<usize>,
    },
    HeaderBody {
        assignments: Vec<Item>,
    },
    Assignment {
        id: String,
        value: String,
    },
    Embedded(String),
    ScoreBlock {
        body: usize,
    },
    ScoreBody {
        music: usize,
    },
    OutputDef {
        minimal_breaking: bool,
    },
    Layout,
    MusicList {
        contents: Vec<Item>,
    },
    Music {
        composite: usize,
    },
    Sequential {
        list: usize,
        start_staff: bool,
    },
    Simultaneous {
        list: usize,
    },
    SimpleMusic {
        chord: usize,
    },
    ContextModification {
        list: Vec<String>,
    },
    Composite {
        prefix: Option<usize>,
        grouped: Option<usize>,
        lyrics: Option<usize>,
    },
    Grouped {
        simultaneous: Option<usize>,
        sequential: Option<usize>,
    },
    OptionalId(String),
    Prefix {
        kind: &'static str,
        context: String,
        id: Option<usize>,
        modification: Option<usize>,
        music: usize,
        fraction: String,
    },
    NewLyrics {
        lists: Vec<usize>,
    },
    EventChord {
        simple: Option<usize>,
        post: Vec<String>,
        note_chord: Option<usize>,
    },
    NoteChordElement {
        body: usize,
        duration: usize,
        post: Vec<String>,
    },
    ChordBody {
        elements: Vec<usize>,
    },
    ChordBodyElement {
        parts: Vec<Item>,
    },
    Pitch {
        name: String,
        quotes: String,
    },
    Duration {
        number: String,
        dots: u32,
    },
    SimpleElement {
        parts: Vec<Item>,
    },
    LyricElement(String),
}

#[derive(Clone, Debug)]
struct Node {
    parent: Option<usize>,
    kind: Kind,
}

#[derive(Default)]
struct Tree {
    nodes: Vec<Node>,
}

impl Tree {
    /// A new object, its object attributes taking it as their parent and
    /// those in its lists taking it where they have none yet: music21's
    /// `__setattr__` as `__init__` sets each attribute.
    fn add(&mut self, kind: Kind) -> usize {
        let index = self.nodes.len();
        let (attributes, listed) = children(&kind);
        self.nodes.push(Node { parent: None, kind });
        for child in attributes {
            self.nodes[child].parent = Some(index);
        }
        for child in listed {
            self.adopt(index, child);
        }
        index
    }

    /// An attribute set to an object: it takes this parent, whatever it had.
    fn set_parent(&mut self, child: usize, parent: usize) {
        self.nodes[child].parent = Some(parent);
    }

    /// A list set with an object in it: it takes this parent only where it
    /// has none.
    fn adopt(&mut self, parent: usize, child: usize) {
        if self.nodes[child].parent.is_none() {
            self.nodes[child].parent = Some(parent);
        }
    }

    fn contents_mut(&mut self, node: usize) -> Result<&mut Vec<Item>> {
        match &mut self.nodes[node].kind {
            Kind::MusicList { contents } | Kind::Top { contents } => Ok(contents),
            _ => Err(lily_error(
                "Cannot get a currentMusicList from contextObject",
            )),
        }
    }

    /// `newlineIndent`: a newline and a space for every object above.
    fn newline_indent(&self, node: usize) -> String {
        let mut depth = 0;
        let mut current = self.nodes[node].parent;
        while let Some(parent) = current {
            depth += 1;
            current = self.nodes[parent].parent;
        }
        format!("\n{}", " ".repeat(depth))
    }

    /// `str()`: the object written out, a blank line closed up.
    fn str_of(&self, node: usize) -> String {
        self.string_output(node).replace("\n\n", "\n")
    }

    fn item(&self, item: &Item) -> String {
        match item {
            Item::Node(node) => self.str_of(*node),
            Item::Text(text) => text.clone(),
        }
    }

    /// `newlineSeparateStringOutputIfNotNone`.
    fn newline_separated(&self, node: usize, items: &[Item]) -> String {
        let indent = self.newline_indent(node);
        items.iter().map(|item| self.item(item) + &indent).collect()
    }

    /// `encloseCurly` of one object.
    fn enclose(&self, node: usize, inner: Option<String>) -> String {
        let Some(inner) = inner else {
            return " { } ".to_string();
        };
        let indent = self.newline_indent(node);
        format!(" {{ {indent}{inner}{indent} }} {indent}")
    }

    fn string_output(&self, node: usize) -> String {
        match &self.nodes[node].kind {
            Kind::Top { contents } => self.newline_separated(node, contents),
            Kind::Header { body } => {
                format!(
                    "\\header{}",
                    self.enclose(node, body.map(|body| self.str_of(body)))
                )
            }
            Kind::HeaderBody { assignments } => self.newline_separated(node, assignments),
            Kind::Assignment { id, value } => [id.as_str(), "=", &quote(value), " "].join(" "),
            Kind::Embedded(content) => content.clone(),
            Kind::ScoreBlock { body } => {
                format!("\\score {}", self.enclose(node, Some(self.str_of(*body))))
            }
            Kind::ScoreBody { music } | Kind::Music { composite: music } => {
                self.string_output(*music)
            }
            Kind::OutputDef { minimal_breaking } => {
                if *minimal_breaking {
                    "\\paper { page-breaking = #ly:minimal-breaking }".to_string()
                } else {
                    "\\paper { }".to_string()
                }
            }
            Kind::Layout => {
                let lines = [
                    "\\layout {",
                    " \\context {",
                    "   \\RemoveEmptyStaves",
                    "   \\override VerticalAxisGroup.remove-first = ##t",
                    " }",
                    "}",
                ];
                let indent = self.newline_indent(node);
                lines.iter().map(|line| format!("{line}{indent}")).collect()
            }
            Kind::MusicList { contents } => self.newline_separated(node, contents),
            Kind::Sequential { list, start_staff } => format!(
                "{{ {}{} }} {}",
                if *start_staff { "\\startStaff " } else { "" },
                self.string_output(*list),
                self.newline_indent(node)
            ),
            Kind::Simultaneous { list } => {
                let indent = self.newline_indent(node);
                format!("{indent}<< {} >>{indent}", self.string_output(*list))
            }
            Kind::SimpleMusic { chord } => self.string_output(*chord),
            Kind::ContextModification { list } => {
                let indent = self.newline_indent(node);
                format!(
                    "\\with  {{ {indent}{}{indent} }} {indent}",
                    list.join(&indent)
                )
            }
            Kind::Composite {
                prefix,
                grouped,
                lyrics,
            } => {
                let lyrics = lyrics.map(|lyrics| self.str_of(lyrics)).unwrap_or_default();
                let music = prefix.or(*grouped).expect("composite music holds music");
                format!("{}\n{lyrics}", self.str_of(music))
            }
            Kind::Grouped {
                simultaneous,
                sequential,
            } => self.str_of(
                simultaneous
                    .or(*sequential)
                    .expect("grouped music holds music"),
            ),
            Kind::OptionalId(content) => format!(" = {content}"),
            Kind::Prefix {
                kind,
                context,
                id,
                modification,
                music,
                fraction,
            } => {
                if *kind == "tuplet" {
                    return format!("\\tuplet {fraction} {} ", self.str_of(*music));
                }
                let mut out = format!("\\{kind} {context} ");
                if let Some(id) = id {
                    out += &(self.str_of(*id) + " ");
                }
                if let Some(modification) = modification {
                    out += &(self.str_of(*modification) + " ");
                }
                out + &self.str_of(*music) + " "
            }
            Kind::NewLyrics { lists } => lists
                .iter()
                .map(|list| format!("\\addlyrics {}", self.string_output(*list)))
                .collect(),
            Kind::EventChord {
                simple,
                post,
                note_chord,
            } => {
                if let Some(note_chord) = note_chord {
                    return self.str_of(*note_chord) + " ";
                }
                let mut out = simple.map(|simple| self.str_of(simple)).unwrap_or_default();
                for event in post {
                    out += &format!(" {event}");
                }
                out + " "
            }
            Kind::NoteChordElement {
                body,
                duration,
                post,
            } => {
                let mut out = self.str_of(*body);
                out += &(self.str_of(*duration) + " ");
                for event in post {
                    out += &format!("{event} ");
                }
                out
            }
            Kind::ChordBody { elements } => {
                let inner: Vec<String> = elements
                    .iter()
                    .map(|element| self.str_of(*element))
                    .collect();
                ["<", &inner.join(" "), "> "].join(" ")
            }
            Kind::ChordBodyElement { parts } => parts
                .iter()
                .map(|part| self.item(part))
                .collect::<Vec<_>>()
                .join(" "),
            Kind::Pitch { name, quotes } => format!("{name}{quotes} "),
            Kind::Duration { number, dots } => {
                format!("{number}{} ", ".".repeat(*dots as usize))
            }
            Kind::SimpleElement { parts } => parts.iter().map(|part| self.item(part)).collect(),
            Kind::LyricElement(text) => format!("{text} "),
        }
    }
}

/// The objects a kind holds as attributes, and those it holds in lists.
fn children(kind: &Kind) -> (Vec<usize>, Vec<usize>) {
    let nodes = |items: &[Item]| -> Vec<usize> {
        items
            .iter()
            .filter_map(|item| match item {
                Item::Node(node) => Some(*node),
                Item::Text(_) => None,
            })
            .collect()
    };
    match kind {
        Kind::Top { contents } | Kind::MusicList { contents } => (Vec::new(), nodes(contents)),
        Kind::HeaderBody { assignments } => (Vec::new(), nodes(assignments)),
        Kind::Header { body } => (body.iter().copied().collect(), Vec::new()),
        Kind::ScoreBlock { body } => (vec![*body], Vec::new()),
        Kind::ScoreBody { music } | Kind::Music { composite: music } => (vec![*music], Vec::new()),
        Kind::Sequential { list, .. } | Kind::Simultaneous { list } => (vec![*list], Vec::new()),
        Kind::SimpleMusic { chord } => (vec![*chord], Vec::new()),
        Kind::Composite {
            prefix,
            grouped,
            lyrics,
        } => (
            [*prefix, *grouped, *lyrics].into_iter().flatten().collect(),
            Vec::new(),
        ),
        Kind::Grouped {
            simultaneous,
            sequential,
        } => (
            [*simultaneous, *sequential].into_iter().flatten().collect(),
            Vec::new(),
        ),
        Kind::Prefix {
            id,
            modification,
            music,
            ..
        } => (
            [*id, *modification, Some(*music)]
                .into_iter()
                .flatten()
                .collect(),
            Vec::new(),
        ),
        Kind::NewLyrics { lists } => (Vec::new(), lists.clone()),
        Kind::EventChord {
            simple, note_chord, ..
        } => (
            [*simple, *note_chord].into_iter().flatten().collect(),
            Vec::new(),
        ),
        Kind::NoteChordElement { body, duration, .. } => (vec![*body, *duration], Vec::new()),
        Kind::ChordBody { elements } => (Vec::new(), elements.clone()),
        Kind::ChordBodyElement { parts } | Kind::SimpleElement { parts } => {
            (Vec::new(), nodes(parts))
        }
        _ => (Vec::new(), Vec::new()),
    }
}

/// `quoteString`: in double quotes, a space after.
fn quote(text: &str) -> String {
    format!("{} ", string_literal(text))
}

/// Text as one LilyPond string: in double quotes, with each backslash and
/// quote inside escaped, so nothing in it is read as LilyPond or Scheme.
fn string_literal(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

/// `makeLettersOnlyId`: every character not a letter turned into one.
fn letters_only(text: &str) -> String {
    text.chars()
        .map(|c| {
            if c.is_alphabetic() {
                c
            } else {
                char::from_u32(c as u32 % 26 + 97).unwrap_or('a')
            }
        })
        .collect()
}

// ------------------------------------------------------------ translator

/// music21's `LilypondConverter`.
struct Converter<'a> {
    tree: Tree,
    top: usize,
    context: usize,
    stored: Vec<usize>,
    current_measure: Option<&'a Stream>,
    in_word: bool,
    /// The time signature last written, which a pickup with none of its
    /// own is a part of.
    meter: Option<TimeSignature>,
    /// The number given to the next stream with no id of its own, where
    /// music21 writes the address of the object.
    unnamed: usize,
    suppress_measure_metadata: bool,
    ignore_page_layout: bool,
    rest_direction_overrides: Vec<(FloatType, &'static str)>,
    rest_position_overrides: Vec<(FloatType, i32)>,
    split_rest_position: Option<i32>,
    staff_lowest_line: i32,
    measure_clefs: Vec<(FloatType, i32)>,
    marks: HashMap<usize, SpanMarks>,
    next_slur_id: usize,
    beam_repairs: HashMap<usize, Beams>,
    repeat_starts: HashMap<usize, u32>,
    measure_dynamics: Vec<(FloatType, String)>,
}

#[derive(Clone, Default)]
struct SpanMarks {
    slur_starts: Vec<usize>,
    slur_stops: Vec<usize>,
    pedal_bounce: bool,
}

/// The id music21 writes for a stream: its own, or one made for it.
fn stream_id(stream: &Stream, unnamed: &mut usize) -> String {
    match stream.id() {
        Some(id) => id.to_string(),
        None => {
            *unnamed += 1;
            format!("{}", 1_000_000 + *unnamed)
        }
    }
}

fn is_part(stream: &Stream) -> bool {
    matches!(stream.kind(), StreamKind::Part | StreamKind::PartStaff)
}

fn measure_metadata(element: &StreamElement) -> bool {
    matches!(
        element,
        StreamElement::Clef(_)
            | StreamElement::KeySignature(_)
            | StreamElement::Key(_)
            | StreamElement::TimeSignature(_)
            | StreamElement::MetronomeMark(_)
            | StreamElement::Layout(_)
    )
}

fn dynamic_command(value: &str) -> Option<&str> {
    matches!(
        value,
        "ppppp"
            | "pppp"
            | "ppp"
            | "pp"
            | "p"
            | "mp"
            | "mf"
            | "f"
            | "ff"
            | "fff"
            | "ffff"
            | "fffff"
            | "sf"
            | "sfz"
            | "sffz"
            | "fp"
            | "rfz"
    )
    .then_some(value)
}

impl<'a> Converter<'a> {
    fn prepare_spanners(&mut self, stream: &'a Stream) -> Result<()> {
        let leaves = stream.leaves();
        for span in stream.spanners() {
            use crate::spanner::{PedalObjectKind, PedalType, SpannerKind};
            if span.kind() == SpannerKind::PedalMark
                && span
                    .pedal()
                    .is_some_and(|pedal| pedal.pedal_type == Some(PedalType::Sustain))
            {
                for position in span.spanned().iter().flatten() {
                    if let Some((_, element @ StreamElement::PedalObject(mark))) =
                        leaves.get(*position).copied()
                        && mark.kind() == PedalObjectKind::Bounce
                    {
                        self.marks
                            .entry(element as *const StreamElement as usize)
                            .or_default()
                            .pedal_bounce = true;
                    }
                }
            }
            if span.kind() != SpannerKind::Slur {
                continue;
            }
            let Some(first) = span
                .spanned()
                .first()
                .and_then(|i| *i)
                .and_then(|i| leaves.get(i))
            else {
                continue;
            };
            let Some(last) = span
                .spanned()
                .last()
                .and_then(|i| *i)
                .and_then(|i| leaves.get(i))
            else {
                continue;
            };
            let first = first.1 as *const StreamElement as usize;
            let last = last.1 as *const StreamElement as usize;
            self.next_slur_id += 1;
            let id = self.next_slur_id;
            self.marks.entry(first).or_default().slur_starts.push(id);
            self.marks.entry(last).or_default().slur_stops.push(id);
        }
        for event in stream.events() {
            if let StreamElement::Stream(inner) = event.element() {
                self.prepare_spanners(inner)?;
            }
        }
        Ok(())
    }

    fn prepare_repeats(&mut self, stream: &'a Stream) -> Result<()> {
        let measures: Vec<&Stream> = stream
            .events()
            .iter()
            .filter_map(|event| match event.element() {
                StreamElement::Stream(inner) if inner.kind() == StreamKind::Measure => {
                    Some(&**inner)
                }
                _ => None,
            })
            .collect();
        let mut starts = Vec::new();
        let mut implicit = 0;
        for (index, measure) in measures.iter().enumerate() {
            if measure.left_barline().and_then(|b| b.repeat_direction())
                == Some(RepeatDirection::Start)
            {
                starts.push(index);
            }
            if let Some(bar) = measure
                .right_barline()
                .filter(|b| b.repeat_direction() == Some(RepeatDirection::End))
            {
                let start = starts.pop().unwrap_or(implicit);
                self.repeat_starts.insert(
                    measures[start] as *const Stream as usize,
                    bar.repeat_times().unwrap_or(2),
                );
                implicit = index + 1;
            }
        }
        if !starts.is_empty() {
            return Err(lily_error("repeat start has no end"));
        }
        for event in stream.events() {
            if let StreamElement::Stream(inner) = event.element() {
                self.prepare_repeats(inner)?;
            }
        }
        Ok(())
    }

    fn new() -> Self {
        let mut tree = Tree::default();
        let top = tree.add(Kind::Top {
            contents: Vec::new(),
        });
        Self {
            tree,
            top,
            context: top,
            stored: Vec::new(),
            current_measure: None,
            in_word: false,
            meter: None,
            unnamed: 0,
            suppress_measure_metadata: false,
            ignore_page_layout: false,
            rest_direction_overrides: Vec::new(),
            rest_position_overrides: Vec::new(),
            split_rest_position: None,
            staff_lowest_line: 31,
            measure_clefs: Vec::new(),
            marks: HashMap::new(),
            next_slur_id: 0,
            beam_repairs: HashMap::new(),
            repeat_starts: HashMap::new(),
            measure_dynamics: Vec::new(),
        }
    }

    fn new_context(&mut self, context: usize) {
        self.stored.push(self.context);
        self.context = context;
    }

    fn restore_context(&mut self) {
        self.context = self.stored.pop().unwrap_or(self.top);
    }

    /// Appends an object to the context's contents and gives it the context
    /// as its parent, as music21 does after appending.
    fn append_to_context(&mut self, node: usize) -> Result<()> {
        let context = self.context;
        self.tree.contents_mut(context)?.push(Item::Node(node));
        self.tree.set_parent(node, context);
        Ok(())
    }

    fn embedded(&mut self, content: impl Into<String>) -> usize {
        self.tree.add(Kind::Embedded(content.into()))
    }

    /// `loadObjectFromScore`.
    fn load_score(&mut self, score: &'a Stream, options: &LilyOptions) -> Result<()> {
        let (repairs, isolated) = beams::repairs(score);
        self.beam_repairs = repairs;
        self.prepare_spanners(score)?;
        self.prepare_repeats(score)?;
        let version = self.embedded(format!(
            "\\version {}",
            quote(&format!("{}.{}", options.version.0, options.version.1))
        ));
        let header = self.tree.add(Kind::Header { body: None });
        let score_block = self.score_block(score)?;
        // LilyPond's optimal page breaker can assert on imported forced breaks.
        let minimal_breaking = !self.ignore_page_layout
            && score.leaves().iter().any(|(_, element)| {
                matches!(
                    element,
                    StreamElement::Layout(crate::layout::Layout::Page(_))
                )
            });
        let output = self.tree.add(Kind::OutputDef { minimal_breaking });
        let layout = self.tree.add(Kind::Layout);
        let warning = (isolated > 0).then(|| self.embedded(format!(
            "#(ly:warning \"music21-rs: omitted {isolated} isolated beam marks with no matching note\")"
        )));
        let contents: Vec<Item> = [
            Some(version),
            warning,
            Some(header),
            Some(score_block),
            Some(output),
            Some(layout),
        ]
        .into_iter()
        .flatten()
        .map(Item::Node)
        .collect();
        if let Some(metadata) = score.metadata() {
            self.set_header(metadata, header);
        }
        // The contents go to the context music21 is left in, which is the
        // top unless a tuplet started and never stopped, or the other way.
        let context = self.context;
        if matches!(self.tree.nodes[context].kind, Kind::Composite { .. }) {
            return Err(lily_error(
                "a tuplet opened and never closed, or closed and never opened, leaves nowhere to write the score",
            ));
        }
        for item in &contents {
            if let Item::Node(node) = item {
                self.tree.adopt(context, *node);
            }
        }
        *self.tree.contents_mut(context)? = contents;
        Ok(())
    }

    /// `setHeaderFromMetadata`: the best title and the alternative title.
    fn set_header(&mut self, metadata: &Metadata, header: usize) {
        let body = self.tree.add(Kind::HeaderBody {
            assignments: Vec::new(),
        });
        if let Kind::Header { body: held } = &mut self.tree.nodes[header].kind {
            *held = Some(body);
        }
        self.tree.set_parent(body, header);
        let best = ["title", "popularTitle", "alternativeTitle", "movementName"]
            .iter()
            .find_map(|name| {
                metadata
                    .string_value(name)
                    .filter(|title| !title.is_empty())
            });
        for (id, value) in [
            ("title", best),
            (
                "subtitle",
                metadata
                    .string_value("alternativeTitle")
                    .filter(|title| !title.is_empty()),
            ),
        ] {
            let Some(value) = value else {
                continue;
            };
            let assignment = self.tree.add(Kind::Assignment {
                id: id.to_string(),
                value,
            });
            if let Kind::HeaderBody { assignments } = &mut self.tree.nodes[body].kind {
                assignments.push(Item::Node(assignment));
            }
            self.tree.set_parent(assignment, body);
        }
    }

    /// `lyScoreBlockFromScore`.
    fn score_block(&mut self, score: &'a Stream) -> Result<usize> {
        let composite = self.tree.add(Kind::Composite {
            prefix: None,
            grouped: None,
            lyrics: None,
        });
        self.new_context(composite);
        let parts: Vec<&'a Stream> = score
            .events()
            .iter()
            .filter_map(|event| match event.element() {
                StreamElement::Stream(inner) if is_part(inner) => Some(&**inner),
                _ => None,
            })
            .collect();
        if parts.is_empty() {
            let prefix = self.prefix_from_stream(score, None, None, false, None)?;
            if let Kind::Composite { prefix: held, .. } = &mut self.tree.nodes[composite].kind {
                *held = Some(prefix);
            }
            self.tree.set_parent(prefix, composite);
        } else {
            let grouped = self.grouped_from_parts(&parts)?;
            if let Kind::Composite { grouped: held, .. } = &mut self.tree.nodes[composite].kind {
                *held = Some(grouped);
            }
            self.tree.set_parent(grouped, composite);
        }
        let music = self.tree.add(Kind::Music { composite });
        let body = self.tree.add(Kind::ScoreBody { music });
        let block = self.tree.add(Kind::ScoreBlock { body });
        self.restore_context();
        Ok(block)
    }

    /// `lyGroupedMusicListFromScoreWithParts`.
    fn grouped_from_parts(&mut self, parts: &[&'a Stream]) -> Result<usize> {
        let grouped = self.tree.add(Kind::Grouped {
            simultaneous: None,
            sequential: None,
        });
        let list = self.tree.add(Kind::MusicList {
            contents: Vec::new(),
        });
        let simultaneous = self.tree.add(Kind::Simultaneous { list });
        if let Kind::Grouped {
            simultaneous: held, ..
        } = &mut self.tree.nodes[grouped].kind
        {
            *held = Some(simultaneous);
        }
        self.tree.set_parent(simultaneous, grouped);
        self.new_context(list);
        let mut composites = Vec::new();
        for part in parts {
            composites.push(self.prefix_from_stream(part, None, None, false, None)?);
        }
        self.restore_context();
        for composite in &composites {
            self.tree.adopt(list, *composite);
        }
        if let Kind::MusicList { contents } = &mut self.tree.nodes[list].kind {
            *contents = composites.into_iter().map(Item::Node).collect();
        }
        Ok(grouped)
    }

    /// `lyPrefixCompositeMusicFromStream`.
    fn prefix_from_stream(
        &mut self,
        stream: &'a Stream,
        context_type: Option<&str>,
        kind: Option<&'static str>,
        start_staff: bool,
        voice_style: Option<&str>,
    ) -> Result<usize> {
        if is_part(stream) {
            self.staff_lowest_line = 31;
            self.measure_clefs.clear();
        }
        let id_text = stream_id(stream, &mut self.unnamed);
        let (context, id) = match context_type {
            Some(context) => (
                context.to_string(),
                Some(self.tree.add(Kind::OptionalId(letters_only(&id_text)))),
            ),
            None if is_part(stream) => (
                "Staff".to_string(),
                Some(self.tree.add(Kind::OptionalId(letters_only(&id_text)))),
            ),
            None if stream.kind() == StreamKind::Voice && stream.id().is_some() => (
                "Voice".to_string(),
                Some(self.tree.add(Kind::OptionalId(string_literal(&format!(
                    "ossia-voice-{}",
                    id_text
                ))))),
            ),
            None => ("Voice".to_string(), None),
        };
        let mut modifications = Vec::new();
        if crate::makenotation::beams_made(stream) {
            modifications.push("\\autoBeamOff ".to_string());
        }
        let lines = staff_lines(stream);
        if lines != 5 {
            modifications.push(format!("\\override StaffSymbol.line-count = #{lines}"));
        }
        let lyrics = self.new_lyrics(stream);
        let sequential = self.sequential_from_stream(stream, start_staff)?;
        if let Some(style) = voice_style {
            let list = match self.tree.nodes[sequential].kind {
                Kind::Sequential { list, .. } => list,
                _ => unreachable!(),
            };
            self.tree
                .contents_mut(list)?
                .insert(0, Item::Text(format!("{style} ")));
        }
        let grouped = self.tree.add(Kind::Grouped {
            simultaneous: None,
            sequential: Some(sequential),
        });
        let composite = self.tree.add(Kind::Composite {
            prefix: None,
            grouped: Some(grouped),
            lyrics: Some(lyrics),
        });
        let music = self.tree.add(Kind::Music { composite });
        let modification = (!modifications.is_empty()).then(|| {
            self.tree.add(Kind::ContextModification {
                list: modifications,
            })
        });
        Ok(self.tree.add(Kind::Prefix {
            kind: kind.unwrap_or(
                if stream.kind() == StreamKind::Voice && stream.id().is_some() {
                    "context"
                } else {
                    "new"
                },
            ),
            context,
            id,
            modification,
            music,
            fraction: String::new(),
        }))
    }

    /// `lyNewLyricsFromStream`.
    fn new_lyrics(&mut self, stream: &Stream) -> usize {
        let mut lists = Vec::new();
        for (_, lyrics) in stream_lyrics(stream) {
            let mut items = vec![Item::Text("\\set ignoreMelismata = ##t ".to_string())];
            self.in_word = false;
            for lyric in lyrics {
                let text = self.lyric_text(lyric);
                items.push(Item::Node(self.tree.add(Kind::LyricElement(text))));
            }
            self.in_word = false;
            let list = self.tree.add(Kind::MusicList { contents: items });
            let sequential = self.tree.add(Kind::Sequential {
                list,
                start_staff: false,
            });
            lists.push(self.tree.add(Kind::Grouped {
                simultaneous: None,
                sequential: Some(sequential),
            }));
        }
        self.tree.add(Kind::NewLyrics { lists })
    }

    /// `lyLyricElementFromM21Lyric`.
    fn lyric_text(&mut self, lyric: Option<&crate::notation::Lyric>) -> String {
        let mut in_word = self.in_word;
        let text = match lyric {
            None => " _ ".to_string(),
            Some(lyric) if lyric.text().is_empty() => " _ ".to_string(),
            Some(lyric) => {
                let mut text = string_literal(&lyric.text());
                match lyric.syllabic() {
                    Syllabic::End => {
                        text += "__";
                        in_word = false;
                    }
                    Syllabic::Begin | Syllabic::Middle => {
                        text += " --";
                        in_word = true;
                    }
                    _ => {}
                }
                text
            }
        };
        self.in_word = in_word;
        text
    }

    /// `lySequentialMusicFromStream`.
    fn sequential_from_stream(&mut self, stream: &'a Stream, start_staff: bool) -> Result<usize> {
        let list = self.tree.add(Kind::MusicList {
            contents: Vec::new(),
        });
        let sequential = self.tree.add(Kind::Sequential { list, start_staff });
        self.new_context(list);
        self.append_stream(stream)?;
        if let Some(bar) = self.close_measure() {
            // Appended, so it takes no parent.
            self.tree.contents_mut(list)?.push(Item::Node(bar));
        }
        self.restore_context();
        Ok(sequential)
    }

    /// `appendObjectsToContextFromStream`: the stream's elements a group of
    /// those at one offset at a time, voices together at once.
    fn append_stream(&mut self, stream: &'a Stream) -> Result<()> {
        let events = stream.events();
        let mut start = 0;
        let mut dynamic_index = 0;
        while start < events.len() {
            let offset = events[start].offset();
            let mut end = start + 1;
            while end < events.len() && events[end].offset() == offset {
                end += 1;
            }
            let group = &events[start..end];
            if stream.kind() == StreamKind::Voice
                || (stream.kind() == StreamKind::Measure
                    && group.iter().any(|event| {
                        matches!(
                            event.element(),
                            StreamElement::Note(_)
                                | StreamElement::Chord(_)
                                | StreamElement::Rest(_)
                        )
                    }))
            {
                while let Some((at, value)) = self.measure_dynamics.get(dynamic_index) {
                    if *at > offset + 1e-9 {
                        break;
                    }
                    if let Some(value) = dynamic_command(value) {
                        let command =
                            self.embedded(format!("\\once \\omit DynamicText <>\\{value} "));
                        self.append_to_context(command)?;
                    }
                    dynamic_index += 1;
                }
            }
            self.split_rest_position = None;
            if stream.kind() == StreamKind::Voice
                && group.iter().any(
                    |event| matches!(event.element(), StreamElement::Rest(rest) if !rest.hidden()),
                )
            {
                self.split_rest_position = self
                    .rest_position_overrides
                    .iter()
                    .find(|(at, _)| (*at - offset).abs() < 1e-9)
                    .map(|(_, pos)| *pos);
                if let Some((_, position)) = self
                    .rest_position_overrides
                    .iter()
                    .find(|(at, _)| (*at - offset).abs() < 1e-9)
                    .copied()
                {
                    let command = self.embedded(format!(
                        "\\once \\override Rest.staff-position = #{position}"
                    ));
                    self.append_to_context(command)?;
                }
                if let Some((_, direction)) = self
                    .rest_direction_overrides
                    .iter()
                    .find(|(at, _)| (*at - offset).abs() < 1e-9)
                    .copied()
                {
                    let command =
                        self.embedded(format!("\\once \\override Rest.direction = #{direction}"));
                    self.append_to_context(command)?;
                }
            }
            if group.len() == 1 {
                if !(stream.kind() == StreamKind::Measure
                    && matches!(
                        group[0].element(),
                        StreamElement::Dynamic(_)
                            | StreamElement::PedalObject(_)
                            | StreamElement::PedalBoundary(_)
                    ))
                {
                    self.append_element(group[0].element())?;
                }
            } else {
                let voices: Vec<&'a Stream> = group
                    .iter()
                    .filter_map(|event| match event.element() {
                        StreamElement::Stream(inner) if inner.kind() == StreamKind::Voice => {
                            Some(&**inner)
                        }
                        _ => None,
                    })
                    .collect();
                if !voices.is_empty() {
                    let grouped = self.tree.add(Kind::Grouped {
                        simultaneous: None,
                        sequential: None,
                    });
                    let list = self.tree.add(Kind::MusicList {
                        contents: Vec::new(),
                    });
                    let simultaneous = self.tree.add(Kind::Simultaneous { list });
                    if let Kind::Grouped {
                        simultaneous: held, ..
                    } = &mut self.tree.nodes[grouped].kind
                    {
                        *held = Some(simultaneous);
                    }
                    self.tree.set_parent(simultaneous, grouped);
                    let mut composites = Vec::new();
                    let single = voices.len() == 1;
                    // Choose each rest against the sounding pitches and other
                    // rests at this time, relative to the active clef. Keep a
                    // deterministic distance from noteheads and rest glyphs.
                    let mut positions: Vec<Vec<(FloatType, i32)>> = vec![Vec::new(); voices.len()];
                    if voices.len() >= 3 {
                        let mut used: Vec<(FloatType, FloatType, i32, i32)> = Vec::new();
                        for (index, voice) in voices.iter().enumerate() {
                            for event in voice.events() {
                                if !matches!(event.element(), StreamElement::Rest(rest) if !rest.hidden())
                                {
                                    continue;
                                }
                                let at = event.offset();
                                let end = at + event.element().quarter_length();
                                let height = match event.element() {
                                    StreamElement::Rest(rest) => {
                                        match rest.duration().type_and_dots().map(|(kind, _)| kind)
                                        {
                                            Some(
                                                crate::duration::DurationType::Whole
                                                | crate::duration::DurationType::Half,
                                            ) => 2,
                                            Some(crate::duration::DurationType::ThirtySecond) => 12,
                                            Some(crate::duration::DurationType::SixtyFourth) => 14,
                                            Some(
                                                crate::duration::DurationType::HundredTwentyEighth,
                                            ) => 16,
                                            Some(
                                                crate::duration::DurationType::TwoHundredFiftySixth
                                                | crate::duration::DurationType::FiveHundredTwelfth
                                                | crate::duration::DurationType::TenTwentyFourth
                                                | crate::duration::DurationType::TwentyFortyEighth,
                                            ) => 20,
                                            _ => 8,
                                        }
                                    }
                                    _ => 8,
                                };
                                let lowest = self
                                    .measure_clefs
                                    .iter()
                                    .filter(|(time, _)| *time <= at + 1e-9)
                                    .map(|(_, line)| *line)
                                    .next_back()
                                    .unwrap_or(self.staff_lowest_line);
                                let mut obstacles = Vec::new();
                                for other in &voices {
                                    for item in other.events() {
                                        if item.offset() > at + 1e-9
                                            || item.offset() + item.element().quarter_length()
                                                <= at + 1e-9
                                        {
                                            continue;
                                        }
                                        match item.element() {
                                            StreamElement::Note(n) => obstacles.push(
                                                n.pitch().diatonic_note_number() - lowest - 4,
                                            ),
                                            StreamElement::Chord(chord) => {
                                                obstacles.extend(chord.notes().iter().map(|n| {
                                                    n.pitch().diatonic_note_number() - lowest - 4
                                                }))
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                                let occupied: Vec<(i32, i32)> = used
                                    .iter()
                                    .filter(|(start, stop, _, _)| {
                                        *start < end - 1e-9 && *stop > at + 1e-9
                                    })
                                    .map(|(_, _, p, h)| (*p, *h))
                                    .collect();
                                let preferred = if index % 2 == 0 { 4 } else { -4 };
                                let mut candidates: Vec<i32> = (-128i32..=128)
                                    .step_by(2)
                                    .filter(|pos| {
                                        obstacles.iter().all(|n| (*pos - *n).abs() >= height + 2)
                                            && occupied.iter().all(|(r, h)| {
                                                (*pos - *r).abs() >= height.max(*h) + 2
                                            })
                                    })
                                    .collect();
                                candidates.sort_by_key(|pos| {
                                    (
                                        (pos - preferred).abs() + (pos.abs() - 4).max(0),
                                        pos.abs(),
                                        *pos,
                                    )
                                });
                                let position = candidates.first().copied().ok_or_else(|| {
                                    lily_error(
                                        "cannot find safe rest position in experimental range",
                                    )
                                })?;
                                used.push((at, end, position, height));
                                positions[index].push((at, position));
                            }
                        }
                    }
                    // LilyPond's rest-only collision handler needs at least one
                    // rest in each direction, even for separately positioned rests.
                    let mut rest_changes: Vec<Vec<(FloatType, &'static str)>> =
                        vec![Vec::new(); voices.len()];
                    for (index, voice) in voices.iter().enumerate() {
                        for event in voice.events() {
                            if !matches!(event.element(), StreamElement::Rest(rest) if !rest.hidden())
                            {
                                continue;
                            }
                            let at = event.offset();
                            let mut rest_indices = Vec::new();
                            let mut has_other = false;
                            for (other_index, other) in voices.iter().enumerate() {
                                for candidate in other
                                    .events()
                                    .iter()
                                    .filter(|candidate| (candidate.offset() - at).abs() < 1e-9)
                                {
                                    match candidate.element() {
                                        StreamElement::Rest(rest) if !rest.hidden() => {
                                            rest_indices.push(other_index)
                                        }
                                        StreamElement::Rest(_) => {}
                                        other if other.duration().is_some() => has_other = true,
                                        _ => {}
                                    }
                                }
                            }
                            if !has_other
                                && rest_indices.len() > 1
                                && rest_indices.last() == Some(&index)
                                && rest_indices.iter().all(|other| other % 2 == index % 2)
                            {
                                rest_changes[index]
                                    .push((at, if index % 2 == 0 { "DOWN" } else { "UP" }));
                            }
                        }
                    }
                    for (index, voice) in voices.into_iter().enumerate() {
                        let style = if single {
                            "\\oneVoice \\revert Rest.staff-position \\revert NoteColumn.horizontal-shift".to_string()
                        } else if index < 4 {
                            format!(
                                "{} \\revert Rest.staff-position",
                                ["\\voiceOne", "\\voiceTwo", "\\voiceThree", "\\voiceFour"][index]
                            )
                        } else {
                            format!(
                                "{} \\revert Rest.staff-position \\override NoteColumn.horizontal-shift = #{}",
                                if index % 2 == 0 {
                                    "\\voiceOne"
                                } else {
                                    "\\voiceTwo"
                                },
                                index / 2
                            )
                        };
                        let saved = std::mem::replace(
                            &mut self.rest_direction_overrides,
                            std::mem::take(&mut rest_changes[index]),
                        );
                        let saved_pos = std::mem::replace(
                            &mut self.rest_position_overrides,
                            std::mem::take(&mut positions[index]),
                        );
                        let composite =
                            self.prefix_from_stream(voice, None, None, false, Some(&style));
                        self.rest_direction_overrides = saved;
                        self.rest_position_overrides = saved_pos;
                        composites.push(composite?);
                    }
                    for composite in &composites {
                        self.tree.adopt(list, *composite);
                    }
                    if let Kind::MusicList { contents } = &mut self.tree.nodes[list].kind {
                        *contents = composites.into_iter().map(Item::Node).collect();
                    }
                    self.append_to_context(grouped)?;
                }
                for event in group {
                    if !matches!(event.element(), StreamElement::Stream(inner) if inner.kind() == StreamKind::Voice)
                        && !(stream.kind() == StreamKind::Measure
                            && matches!(
                                event.element(),
                                StreamElement::Dynamic(_)
                                    | StreamElement::PedalObject(_)
                                    | StreamElement::PedalBoundary(_)
                            ))
                    {
                        self.append_element(event.element())?;
                    }
                }
            }
            start = end;
        }
        Ok(())
    }

    /// `appendM21ObjectToContext`.
    fn append_element(&mut self, element: &'a StreamElement) -> Result<()> {
        if self.suppress_measure_metadata && measure_metadata(element) {
            return Ok(());
        }
        let marks = self
            .marks
            .get(&(element as *const StreamElement as usize))
            .cloned()
            .unwrap_or_default();
        if marks.pedal_bounce {
            let mark = self.embedded("<>\\sustainOff <>\\sustainOn ");
            self.append_to_context(mark)?;
        }
        if let StreamElement::Note(note) = element
            && let Some(grace) = note.duration().and_then(Duration::grace)
        {
            let duration = note.duration().unwrap();
            let (kind, dots) = duration
                .type_and_dots()
                .unwrap_or((crate::duration::DurationType::Eighth, 0));
            let mut written = note.clone();
            written.set_duration(Duration::from_type_with_dots(kind, dots));
            written.set_beams(crate::notation::Beams::default());
            let open = self.embedded(if grace.slash() {
                "\\acciaccatura { "
            } else {
                "\\grace { "
            });
            self.append_to_context(open)?;
            self.append_note(&written)?;
            for id in &marks.slur_stops {
                let mark = self.embedded(format!("\\={id}) "));
                self.append_to_context(mark)?;
            }
            for id in &marks.slur_starts {
                let mark = self.embedded(format!("\\={id}( "));
                self.append_to_context(mark)?;
            }
            let close = self.embedded("} ");
            self.append_to_context(close)?;
            return Ok(());
        }
        if !matches!(element, StreamElement::Stream(_))
            && let Some(duration) = element.duration()
            && duration.is_complex()
        {
            for (index, (_, piece)) in crate::makenotation::element_at_durations(element, duration)?
                .into_iter()
                .enumerate()
            {
                if index > 0
                    && matches!(element, StreamElement::Rest(_))
                    && let Some(position) = self.split_rest_position
                {
                    let command = self.embedded(format!(
                        "\\once \\override Rest.staff-position = #{position}"
                    ));
                    self.append_to_context(command)?;
                }
                self.append_owned(piece)?;
                if index == 0 {
                    for id in &marks.slur_starts {
                        let mark = self.embedded(format!("\\={id}( "));
                        self.append_to_context(mark)?;
                    }
                }
            }
            for id in &marks.slur_stops {
                let mark = self.embedded(format!("\\={id}) "));
                self.append_to_context(mark)?;
            }
            return Ok(());
        }
        match element {
            StreamElement::Stream(measure) if measure.kind() == StreamKind::Measure => {
                if let Some(bar) = self.close_measure() {
                    self.append_to_context(bar)?;
                }
                if let Some(times) = self
                    .repeat_starts
                    .get(&(measure.as_ref() as *const Stream as usize))
                {
                    let mark = self.embedded(format!("\\repeat volta {times} {{ "));
                    self.append_to_context(mark)?;
                }
                if let Some(pad) = self.padding(measure)? {
                    self.append_to_context(pad)?;
                }
                self.measure_clefs = measure
                    .events()
                    .iter()
                    .filter_map(|event| match event.element() {
                        StreamElement::Clef(clef) => {
                            clef.lowest_line().map(|line| (event.offset(), line))
                        }
                        _ => None,
                    })
                    .collect();
                self.measure_dynamics = measure
                    .events()
                    .iter()
                    .filter_map(|event| match event.element() {
                        StreamElement::Dynamic(dynamic) => {
                            Some((event.offset(), dynamic.value().to_string()))
                        }
                        _ => None,
                    })
                    .collect();
                self.measure_dynamics.sort_by(|a, b| a.0.total_cmp(&b.0));
                let begin = self.embedded("<< { ");
                self.append_to_context(begin)?;
                self.suppress_measure_metadata = true;
                self.append_stream(measure)?;
                self.suppress_measure_metadata = false;
                let next = self.embedded("} \\new Voice { ");
                self.append_to_context(next)?;
                let mut at = 0.0;
                for event in measure.events() {
                    if !measure_metadata(event.element())
                        && !matches!(
                            event.element(),
                            StreamElement::Dynamic(_)
                                | StreamElement::PedalObject(_)
                                | StreamElement::PedalBoundary(_)
                        )
                    {
                        continue;
                    }
                    let gap = event.offset() - at;
                    if gap > 1e-9 {
                        use crate::common::numbertools::{OffsetQL, op_frac};
                        let (n, d) = match op_frac(gap)? {
                            OffsetQL::Fraction {
                                numerator,
                                denominator,
                            } => (numerator, denominator * 4),
                            OffsetQL::Float(value) => ((value * 65536.0).round() as i64, 262144),
                        };
                        let skip = self.embedded(format!("s1*{n}/{d} "));
                        self.append_to_context(skip)?;
                    }
                    at = event.offset();
                    self.append_element(event.element())?;
                }
                let end = self.embedded("} >> ");
                self.append_to_context(end)?;
                if let Some((_, line)) = self.measure_clefs.last() {
                    self.staff_lowest_line = *line;
                }
                self.current_measure = Some(measure);
            }
            StreamElement::Stream(inner) => {
                let style = (inner.kind() == StreamKind::Voice)
                    .then_some("\\oneVoice \\revert Rest.staff-position");
                let prefix = self.prefix_from_stream(inner, None, None, false, style)?;
                self.append_to_context(prefix)?;
            }
            other => {
                let mut written = other.clone();
                if let Some(beams) = self
                    .beam_repairs
                    .get(&(element as *const StreamElement as usize))
                {
                    match &mut written {
                        StreamElement::Note(note) => note.set_beams(beams.clone()),
                        StreamElement::Chord(chord) => chord.set_beams(beams.clone()),
                        _ => {}
                    }
                }
                self.append_owned(written)?;
            }
        }
        for id in &marks.slur_stops {
            let mark = self.embedded(format!("\\={id}) "));
            self.append_to_context(mark)?;
        }
        for id in &marks.slur_starts {
            let mark = self.embedded(format!("\\={id}( "));
            self.append_to_context(mark)?;
        }
        Ok(())
    }

    /// `appendM21ObjectToContext` for what is not a stream.
    fn append_owned(&mut self, element: StreamElement) -> Result<()> {
        match &element {
            StreamElement::Note(note) => self.append_note(note)?,
            StreamElement::Rest(rest) => self.append_rest(rest)?,
            StreamElement::Chord(chord) => self.append_chord(chord, chord.duration())?,
            // music21's chord symbol is a chord, with no length to write.
            StreamElement::ChordSymbol(symbol) => {
                let chord = Chord::new(symbol.pitches()?)?;
                self.append_chord(&chord, Some(symbol.duration()))?;
            }
            StreamElement::Clef(clef) => {
                let scheme = self.embedded(clef_scheme(clef));
                self.append_to_context(scheme)?;
            }
            StreamElement::KeySignature(signature) => {
                let scheme = self.embedded(key_scheme(&signature.as_key("major")));
                self.append_to_context(scheme)?;
            }
            StreamElement::Key(key) => {
                let scheme = self.embedded(key_scheme(key));
                self.append_to_context(scheme)?;
            }
            StreamElement::TimeSignature(meter) => {
                self.meter = Some(meter.clone());
                let scheme = self.embedded(time_scheme(meter));
                self.append_to_context(scheme)?;
            }
            StreamElement::MetronomeMark(mark) => {
                if let Some(scheme) = tempo_scheme(mark)? {
                    let scheme = self.embedded(scheme);
                    self.append_to_context(scheme)?;
                }
            }
            StreamElement::Dynamic(mark) => {
                if let Some(value) = dynamic_command(mark.value()) {
                    let scheme = self.embedded(format!("<>\\{value} "));
                    self.append_to_context(scheme)?;
                }
            }
            StreamElement::PedalBoundary(mark) => {
                let value = match mark {
                    crate::stream::PedalBoundary::Start => "<>\\sustainOn ",
                    crate::stream::PedalBoundary::Stop => "<>\\sustainOff ",
                };
                let scheme = self.embedded(value);
                self.append_to_context(scheme)?;
            }
            StreamElement::Layout(crate::layout::Layout::System(_)) if !self.ignore_page_layout => {
                let scheme = self.embedded("\\break");
                self.append_to_context(scheme)?;
            }
            StreamElement::Layout(crate::layout::Layout::Page(_)) if !self.ignore_page_layout => {
                let scheme = self.embedded("\\pageBreak");
                self.append_to_context(scheme)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// `setContextForTupletStart`: a `\tuplet` the notes go into, where a
    /// tuplet's bracket starts.
    fn tuplet_start(&mut self, duration: Option<&Duration>) -> Result<()> {
        let Some(first) = duration.and_then(|duration| duration.tuplets().into_iter().next())
        else {
            return Ok(());
        };
        if first.tuplet_type() != Some(crate::duration::TupletType::Start) {
            return Ok(());
        }
        let fraction = format!("{}/{}", first.tuplet_actual().0, first.tuplet_normal().0);
        let list = self.tree.add(Kind::MusicList {
            contents: Vec::new(),
        });
        let sequential = self.tree.add(Kind::Sequential {
            list,
            start_staff: false,
        });
        let prefix = self.tree.add(Kind::Prefix {
            kind: "tuplet",
            context: String::new(),
            id: None,
            modification: None,
            music: sequential,
            fraction,
        });
        self.append_to_context(prefix)?;
        self.new_context(list);
        Ok(())
    }

    /// `setContextForTupletStop`.
    fn tuplet_stop(&mut self, duration: Option<&Duration>) {
        if duration
            .and_then(|duration| duration.tuplets().into_iter().next())
            .is_some_and(|first| first.tuplet_type() == Some(crate::duration::TupletType::Stop))
        {
            self.restore_context();
        }
    }

    /// `appendBeamCode`: how many beams leave the stem on each side.
    fn beam_code(&mut self, beams: &Beams) -> Result<()> {
        let (mut left, mut right) = (0, 0);
        for beam in beams.beams() {
            match beam.beam_type().map_or("", |kind| kind.as_str()) {
                "start" => right += 1,
                "continue" => {
                    right += 1;
                    left += 1;
                }
                "stop" => left += 1,
                "partial" => {
                    if beam
                        .direction()
                        .is_some_and(|direction| direction.as_str() == "left")
                    {
                        left += 1;
                    } else {
                        right += 1;
                    }
                }
                _ => {}
            }
        }
        if left > 0 {
            let scheme = self.embedded(format!("\\set stemLeftBeamCount = #{left}"));
            self.append_to_context(scheme)?;
        }
        if right > 0 {
            let scheme = self.embedded(format!("\\set stemRightBeamCount = #{right}"));
            self.append_to_context(scheme)?;
        }
        Ok(())
    }

    /// `appendStemCode`: a stem said to go up or down.
    fn stem_code(&mut self, direction: StemDirection) -> Result<()> {
        let said = match direction {
            StemDirection::Up => "UP",
            StemDirection::Down => "DOWN",
            _ => return Ok(()),
        };
        let scheme = self.embedded(format!("\\once \\override Stem.direction = #{said} "));
        self.append_to_context(scheme)
    }

    /// `appendContextFromNoteOrRest` for a note.
    fn append_note(&mut self, note: &Note) -> Result<()> {
        let duration = note.duration();
        if duration.is_some_and(Duration::is_grace) {
            return Ok(());
        }
        self.tuplet_start(duration)?;
        self.beam_code(note.beams())?;
        self.stem_code(note.stem_direction())?;
        let mut parts = Vec::new();
        if let Some(color) = note.color().filter(|color| !color.is_empty())
            && !note.hidden()
        {
            let color = string_literal(color);
            parts.push(Item::Text(format!("\\override NoteHead.color = {color}\n")));
            parts.push(Item::Text(format!("\\override Stem.color = {color}\n")));
        }
        if note.hidden() {
            parts.push(Item::Text("s ".to_string()));
        } else {
            parts.push(Item::Node(self.pitch_node(note.pitch())?));
            parts.extend(accidental_marks(note.pitch()));
        }
        let length = self.duration_node(&element_duration(duration))?;
        parts.push(Item::Node(length));
        if let Some(first) = note.beams().beams().first() {
            match first.beam_type().map_or("", |kind| kind.as_str()) {
                "start" => parts.push(Item::Text("[ ".to_string())),
                "stop" => parts.push(Item::Text("] ".to_string())),
                _ => {}
            }
        }
        let mut post = post_events(note.tie().map(|tie| tie.tie_type()), note.expressions());
        if note
            .articulations()
            .iter()
            .any(|mark| mark.is_a("Staccato"))
        {
            post.push("\\staccato".to_string());
        }
        self.push_simple(parts, post)?;
        self.tuplet_stop(duration);
        Ok(())
    }

    /// `appendContextFromNoteOrRest` for a rest.
    fn append_rest(&mut self, rest: &Rest) -> Result<()> {
        let duration = Some(rest.duration());
        if rest.duration().is_grace() {
            return Ok(());
        }
        self.tuplet_start(duration)?;
        let mut parts = vec![Item::Text(
            if rest.hidden() { "s " } else { "r " }.to_string(),
        )];
        let length = self.duration_node(rest.duration())?;
        parts.push(Item::Node(length));
        let post = post_events(rest.tie().map(|tie| tie.tie_type()), rest.expressions());
        self.push_simple(parts, post)?;
        self.tuplet_stop(duration);
        Ok(())
    }

    fn push_simple(&mut self, parts: Vec<Item>, post: Vec<String>) -> Result<()> {
        let simple = self.tree.add(Kind::SimpleElement { parts });
        let chord = self.tree.add(Kind::EventChord {
            simple: Some(simple),
            post,
            note_chord: None,
        });
        let music = self.tree.add(Kind::SimpleMusic { chord });
        self.append_to_context(music)
    }

    /// `appendContextFromChord`, whose beams and stem music21 writes twice:
    /// once before the chord and once as it makes the chord.
    fn append_chord(&mut self, chord: &Chord, duration: Option<&Duration>) -> Result<()> {
        self.tuplet_start(duration)?;
        self.beam_code(chord.beams())?;
        self.stem_code(chord.stem_direction())?;
        let mut elements = Vec::new();
        for note in chord.notes() {
            let mut parts = vec![Item::Node(self.pitch_node(note.pitch())?)];
            parts.extend(accidental_marks(note.pitch()));
            if note
                .tie()
                .is_some_and(|tie| tie.tie_type() != TieType::Stop)
            {
                parts.push(Item::Text("~".to_string()));
            }
            elements.push(self.tree.add(Kind::ChordBodyElement { parts }));
        }
        let body = self.tree.add(Kind::ChordBody { elements });
        let length = self.duration_node(&element_duration(duration))?;
        let mut post = Vec::new();
        if let Some(first) = chord.beams().beams().first() {
            match first.beam_type().map_or("", |kind| kind.as_str()) {
                "start" => post.push("[".to_string()),
                "stop" => post.push("]".to_string()),
                _ => {}
            }
        }
        post.extend(post_events(None, chord.expressions()));
        if chord
            .articulations()
            .iter()
            .any(|mark| mark.is_a("Staccato"))
        {
            post.push("\\staccato".to_string());
        }
        let note_chord = self.tree.add(Kind::NoteChordElement {
            body,
            duration: length,
            post,
        });
        let event = self.tree.add(Kind::EventChord {
            simple: None,
            post: Vec::new(),
            note_chord: Some(note_chord),
        });
        let music = self.tree.add(Kind::SimpleMusic { chord: event });
        self.append_to_context(music)?;
        self.tuplet_stop(duration);
        Ok(())
    }

    /// `lyPitchFromPitch`.
    fn pitch_node(&mut self, pitch: &Pitch) -> Result<usize> {
        let quotes = octave_marks(pitch)?;
        Ok(self.tree.add(Kind::Pitch {
            name: base_name(pitch),
            quotes,
        }))
    }

    /// `lyMultipliedDurationFromDuration`.
    fn duration_node(&mut self, duration: &Duration) -> Result<usize> {
        let (number, dots) = duration_number(duration)?;
        Ok(self.tree.add(Kind::Duration { number, dots }))
    }

    /// `closeMeasure`: the barline closing the measure last written.
    fn close_measure(&mut self) -> Option<usize> {
        let measure = self.current_measure.take()?;
        let mut bar = match measure.right_barline() {
            Some(barline) if barline.repeat_direction() == Some(RepeatDirection::End) => {
                "} ".to_string()
            }
            None => format!("\\bar {}", quote("|")),
            Some(barline) => format!("\\bar {}", quote(barline_sign(barline.bar_type()))),
        };
        bar += &format!(" %{{ end measure {} %}} ", measure.number());
        Some(self.embedded(bar))
    }

    /// `getSchemeForPadding`: a pickup, as the 32nds of its bar it fills.
    fn padding(&mut self, measure: &Stream) -> Result<Option<usize>> {
        let padding = measure.padding_left();
        if padding == 0.0 {
            return Ok(None);
        }
        let bar =
            meter_of(measure, self.meter.clone()).map_or(4.0, |meter| meter.bar_quarter_length());
        let remaining = bar - padding;
        if remaining <= 0.0 {
            return Err(lily_error("your first pickup measure is non-existent!"));
        }
        Ok(Some(self.embedded(format!(
            "\\partial 32*{} ",
            (remaining * 8.0) as i64
        ))))
    }
}

/// The time signature a measure says, or the one in force before it.
fn meter_of(measure: &Stream, fallback: Option<TimeSignature>) -> Option<TimeSignature> {
    measure
        .events()
        .iter()
        .find_map(|event| match event.element() {
            StreamElement::TimeSignature(meter) => Some(meter.clone()),
            _ => None,
        })
        .or(fallback)
}

/// A duration, or a quarter where there is none.
fn element_duration(duration: Option<&Duration>) -> Duration {
    duration.cloned().unwrap_or_else(Duration::quarter)
}

/// The note-value number LilyPond writes for a duration and its dots.
fn duration_number(duration: &Duration) -> Result<(String, u32)> {
    let name = crate::braille::basic::duration_type(duration);
    let number: FloatType = match name.as_str() {
        "duplex-maxima" => 0.0625,
        "maxima" => 0.125,
        "longa" => 0.25,
        "breve" => 0.5,
        "zero" => 0.0,
        "inexpressible" | "complex" => {
            return Err(lily_error(format!(
                "DurationException for durationObject {}: Could not determine durationNumber from {name}",
                duration_repr(duration)
            )));
        }
        "whole" => 1.0,
        "half" => 2.0,
        "quarter" => 4.0,
        "eighth" => 8.0,
        other => other
            .trim_end_matches(|c: char| c.is_ascii_alphabetic())
            .parse()
            .unwrap_or(0.0),
    };
    if number == 0.0 {
        return Err(lily_error(format!(
            "Cannot translate an object of zero duration {}",
            duration_repr(duration)
        )));
    }
    let written = if number < 1.0 {
        if number == 0.5 {
            "\\breve".to_string()
        } else if number == 0.25 {
            "\\longa".to_string()
        } else {
            return Err(lily_error("Cannot support durations longer than longa"));
        }
    } else {
        format!("{}", number as i64)
    };
    Ok((written, crate::braille::basic::duration_dots(duration)))
}

fn duration_repr(duration: &Duration) -> String {
    format!(
        "<music21.duration.Duration {}>",
        crate::braille::basic::quarter_length_repr(duration.quarter_length())
    )
}

/// `baseNameFromPitch`: the letter, with LilyPond's Dutch accidental.
fn base_name(pitch: &Pitch) -> String {
    let mut name = pitch.step().as_char().to_ascii_lowercase().to_string();
    if let Some(accidental) = pitch.written_accidental() {
        name += match accidental.name() {
            "double-sharp" => "isis",
            "double-flat" => "eses",
            "one-and-a-half-sharp" => "isih",
            "one-and-a-half-flat" => "eseh",
            "sharp" => "is",
            "flat" => "es",
            "half-sharp" => "ih",
            "half-flat" => "eh",
            _ => "",
        };
    }
    name
}

/// `octaveCharactersFromPitch`: commas below the third octave, quotes above.
fn octave_marks(pitch: &Pitch) -> Result<String> {
    let Some(octave) = pitch.octave() else {
        return Err(lily_error(
            "a pitch with no octave has no place on the staff",
        ));
    };
    Ok(if octave < 3 {
        ",".repeat((3 - octave) as usize)
    } else {
        "'".repeat((octave - 3) as usize)
    })
}

/// An accidental always shown is forced, one in parentheses cautionary.
fn accidental_marks(pitch: &Pitch) -> Vec<Item> {
    let mut marks = Vec::new();
    if let Some(accidental) = pitch.written_accidental() {
        if accidental.display_type() == "always" {
            marks.push(Item::Text("! ".to_string()));
        }
        if accidental.display_style() == "parentheses" {
            marks.push(Item::Text("? ".to_string()));
        }
    }
    marks
}

/// `postEventsFromObject`: a tie going on, and fermatas.
fn post_events(tie: Option<TieType>, expressions: &[Expression]) -> Vec<String> {
    let mut post = Vec::new();
    if tie.is_some_and(|tie| tie != TieType::Stop) {
        post.push("~ ".to_string());
    }
    for expression in expressions {
        if matches!(expression, Expression::Fermata(_)) {
            post.push("\\fermata ".to_string());
        }
    }
    post
}

/// `lyEmbeddedScmFromClef`.
fn clef_scheme(clef: &Clef) -> String {
    let kind = clef.kind();
    let classes: Vec<&str> = std::iter::once(kind.class_name())
        .chain(kind.parents().iter().copied())
        .collect();
    let name = [
        ("Treble8vbClef", "treble_8"),
        ("Treble8vaClef", "treble^8"),
        ("TrebleClef", "treble"),
        ("Bass8vbClef", "bass_8"),
        ("Bass8vaClef", "bass^8"),
        ("BassClef", "bass"),
        ("AltoClef", "alto"),
        ("TenorClef", "tenor"),
        ("SopranoClef", "soprano"),
        ("PercussionClef", "percussion"),
    ]
    .iter()
    .find(|(class, _)| classes.contains(class))
    .map_or("", |(_, name)| name);
    format!("\\clef {}\n", quote(name))
}

/// `lyEmbeddedScmFromKeySignature`.
///
/// The mode is written as a LilyPond command, so only a name from
/// [`crate::key::MODES`] is written. A key holding any other mode, which
/// only a deserialized one can, is written as the major key of its
/// signature.
fn key_scheme(key: &Key) -> String {
    if !crate::key::MODES.contains(&key.mode()) {
        return key_scheme(&key.key_signature().as_key("major"));
    }
    format!("\\key {} \\{} \n", base_name(&key.tonic()), key.mode())
}

/// `lyEmbeddedScmFromTimeSignature`.
fn time_scheme(meter: &TimeSignature) -> String {
    format!("\\time {}\n", meter.ratio_string())
}

/// `lyEmbeddedScmFromMetronomeMark`: nothing for a mark with no number.
fn tempo_scheme(mark: &MetronomeMark) -> Result<Option<String>> {
    let Some(number) = mark.number() else {
        return Ok(None);
    };
    let (steno, dots) = duration_number(mark.referent())?;
    let steno = format!("{steno}{} ", ".".repeat(dots as usize));
    Ok(Some(format!(
        "\\tempo {steno} = {}\n",
        if number.fract() == 0.0 {
            format!("{}", number as i64)
        } else {
            crate::statistics::python_repr(number)
        }
    )))
}

/// `barlineDict`: LilyPond's sign for a barline.
fn barline_sign(bar: BarlineType) -> &'static str {
    match bar {
        BarlineType::Regular => "|",
        BarlineType::Dotted => ";",
        BarlineType::Dashed => "!",
        BarlineType::Heavy => ".",
        BarlineType::Double => "||",
        BarlineType::Final => "|.",
        BarlineType::HeavyLight => ".|",
        BarlineType::HeavyHeavy => "..",
        BarlineType::Tick => "'",
        BarlineType::Short => ",",
        BarlineType::None => "",
    }
}

/// `staffLines`: the first staff layout at the start that says, else five.
fn staff_lines(stream: &Stream) -> i64 {
    for (offset, element) in stream.recurse() {
        if offset > 0.0 {
            break;
        }
        if let StreamElement::Layout(crate::layout::Layout::Staff(staff)) = element
            && let Some(lines) = staff.staff_lines
        {
            return lines;
        }
    }
    5
}

/// `Stream.lyrics(skipTies=True)`: for each verse, the lyric of every note
/// the stream holds, or of its measures, a note tied over skipped.
fn stream_lyrics(stream: &Stream) -> Vec<(i64, Vec<Option<&crate::notation::Lyric>>)> {
    let mut verses: Vec<(i64, Vec<Option<&crate::notation::Lyric>>)> = Vec::new();
    let mut count = 0usize;
    let mut notes: Vec<&StreamElement> = Vec::new();
    for event in stream.events() {
        match event.element() {
            StreamElement::Stream(measure) if measure.kind() == StreamKind::Measure => {
                notes.extend(
                    measure
                        .events()
                        .iter()
                        .map(|event| event.element())
                        .filter(|element| is_not_rest(element)),
                );
            }
            element if is_not_rest(element) => notes.push(element),
            _ => {}
        }
    }
    for element in notes {
        let tie = match element {
            StreamElement::Note(note) => note.tie().map(|tie| tie.tie_type()),
            StreamElement::Chord(chord) => chord.tie().map(|tie| tie.tie_type()),
            _ => None,
        };
        if tie.is_some_and(|tie| tie != TieType::Start) {
            continue;
        }
        let lyrics: &[crate::notation::Lyric] = match element {
            StreamElement::Note(note) => note.lyrics(),
            StreamElement::Chord(chord) => chord.lyrics(),
            _ => &[],
        };
        let mut said: Vec<i64> = Vec::new();
        for lyric in lyrics {
            let number = lyric.number() as i64;
            match verses.iter_mut().find(|(known, _)| *known == number) {
                Some((_, list)) => list.push(Some(lyric)),
                None => {
                    let mut list = vec![None; count];
                    list.push(Some(lyric));
                    verses.push((number, list));
                }
            }
            said.push(number);
        }
        for (number, list) in &mut verses {
            if !said.contains(number) {
                list.push(None);
            }
        }
        count += 1;
    }
    verses.sort_by_key(|(number, _)| *number);
    verses
}

/// music21's `NotRest`: a note, chord, stroke or chord symbol.
fn is_not_rest(element: &StreamElement) -> bool {
    matches!(
        element,
        StreamElement::Note(_)
            | StreamElement::Chord(_)
            | StreamElement::Unpitched(_)
            | StreamElement::PercussionChord(_)
            | StreamElement::ChordSymbol(_)
    )
}

/// A stream written as LilyPond, as music21's `LilypondConverter`'s
/// `textFromMusic21Object` writes it: a score's parts each on a staff, its
/// voices, measures with their barlines, pickups, clefs, keys, meters,
/// tempi, breaks, notes, rests and chords with their beams, stems, ties,
/// fermatas, tuplets and colours, and each part's lyrics. A stream that is
/// not a score is written as the one part of a score.
///
/// A stream with no id is named by a number of the writer's own, where
/// music21 takes the address of the object, which changes from run to run.
///
/// # Errors
///
/// A note of no length, or of one longer than a longa or no note value
/// writes, or a pickup longer than its bar, which music21 refuses.
pub fn to_lilypond(stream: &Stream, options: &LilyOptions) -> Result<String> {
    to_lilypond_with_layout(stream, options, false)
}

/// Write LilyPond while optionally discarding imported page and system breaks.
///
/// # Errors
///
/// Returns an error when a duration or musical structure cannot be written.
pub fn to_lilypond_with_layout(
    stream: &Stream,
    options: &LilyOptions,
    ignore_page_layout: bool,
) -> Result<String> {
    let wrapped;
    let score = if stream.kind() == StreamKind::Score {
        stream
    } else {
        let mut score = Stream::with_kind(StreamKind::Score);
        if matches!(stream.kind(), StreamKind::Measure | StreamKind::Voice) {
            let mut part = Stream::with_kind(StreamKind::Part);
            part.insert(0.0, StreamElement::Stream(Box::new(stream.clone())));
            score.insert(0.0, StreamElement::Stream(Box::new(part)));
        } else {
            score.insert(0.0, StreamElement::Stream(Box::new(stream.clone())));
        }
        wrapped = score;
        &wrapped
    };
    let mut converter = Converter::new();
    converter.ignore_page_layout = ignore_page_layout;
    converter.load_score(score, options)?;
    let written = converter.tree.str_of(converter.top);
    Ok(collapse_blank_lines(&written).trim().to_string())
}

/// `re.sub(r'\s*\n\s*\n', '\n', text)`: a run of whitespace holding two
/// newlines or more, up to its last newline, is one newline.
fn collapse_blank_lines(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    let mut index = 0;
    while index < chars.len() {
        if !chars[index].is_whitespace() {
            out.push(chars[index]);
            index += 1;
            continue;
        }
        let mut end = index;
        while end < chars.len() && chars[end].is_whitespace() {
            end += 1;
        }
        let newlines: Vec<usize> = (index..end).filter(|&at| chars[at] == '\n').collect();
        if let [_, .., last] = newlines[..] {
            out.push('\n');
            out.extend(&chars[last + 1..end]);
        } else {
            out.extend(&chars[index..end]);
        }
        index = end;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tinynotation::from_tiny_notation;

    #[test]
    fn blank_lines_are_closed_up_as_python_closes_them() {
        assert_eq!(collapse_blank_lines("a \n \n b"), "a\n b");
        assert_eq!(collapse_blank_lines("a\n\n\nb"), "a\nb");
        assert_eq!(collapse_blank_lines("a\nb"), "a\nb");
    }

    #[test]
    fn ids_are_made_of_letters_as_music21_makes_them() {
        assert_eq!(letters_only("P1"), "Px");
        assert_eq!(letters_only("Soprano"), "Soprano");
    }

    #[test]
    fn a_line_is_written_as_music21_writes_it() {
        let line = from_tiny_notation("4/4 c4 d8 e f#4. g8 a2 r2").unwrap();
        let text = to_lilypond(&line, &LilyOptions::default()).unwrap();
        assert!(text.contains("\\time 4/4"));
        assert!(text.contains("fis' 4."));
        assert!(text.contains("\\bar \"|.\"  %{ end measure 2 %}"));
    }

    /// Text from a score that would end its string early and run Scheme.
    const SCHEME_CALL: &str = "\\\" #(system \"touch x\") %";
    /// That text as one LilyPond string.
    const ESCAPED: &str = "\"\\\\\\\" #(system \\\"touch x\\\") %\"";

    fn one_note(edit: impl FnOnce(&mut crate::Note)) -> Stream {
        let mut note = crate::Note::from_name("C4").unwrap();
        edit(&mut note);
        let mut line = Stream::new();
        line.push(note);
        line
    }

    #[test]
    fn titles_and_lyrics_stay_inside_their_strings() {
        let line = one_note(|note| {
            note.lyrics_mut()
                .push(crate::notation::Lyric::new(SCHEME_CALL));
        });
        let mut score = Stream::with_kind(StreamKind::Score);
        score.push(line);
        let mut metadata = crate::metadata::Metadata::new();
        metadata.add_text("title", SCHEME_CALL);
        score.set_metadata(Some(metadata));
        let text = to_lilypond(&score, &LilyOptions::default()).unwrap();
        assert!(text.contains(&format!("title = {ESCAPED}")), "{text}");
        assert_eq!(text.matches(ESCAPED).count(), 2, "{text}");
    }

    #[test]
    fn a_colour_stays_inside_its_string() {
        let line = one_note(|note| note.set_color(Some(SCHEME_CALL.to_string())));
        let text = to_lilypond(&line, &LilyOptions::default()).unwrap();
        assert!(
            text.contains(&format!("\\override NoteHead.color = {ESCAPED}\n")),
            "{text}"
        );
        assert!(
            text.contains(&format!("\\override Stem.color = {ESCAPED}\n")),
            "{text}"
        );
    }

    #[test]
    fn a_key_writes_only_a_mode_lilypond_knows() {
        let mut line = Stream::new();
        line.push(Key::new(
            crate::Pitch::from_name("C").unwrap(),
            "major #(system \"touch x\") %",
            0,
        ));
        line.push(crate::Note::from_name("C4").unwrap());
        let text = to_lilypond(&line, &LilyOptions::default()).unwrap();
        assert!(!text.contains("#(system"), "{text}");
        assert!(text.contains("\\key c \\major"), "{text}");

        let mut line = Stream::new();
        line.push(Key::from_tonic_mode("D", "dorian").unwrap());
        line.push(crate::Note::from_name("D4").unwrap());
        let text = to_lilypond(&line, &LilyOptions::default()).unwrap();
        assert!(text.contains("\\key d \\dorian"), "{text}");
    }

    #[cfg(feature = "musicxml")]
    #[test]
    fn musicxml_expression_marks_are_written_at_their_notes() {
        let xml = include_str!("musicxml/fixtures/expressions.musicxml");
        let score = crate::musicxml::from_musicxml_for_lilypond(xml).unwrap();
        let text = to_lilypond(&score, &LilyOptions::default()).unwrap();
        let at = |fragment: &str| {
            text.find(fragment)
                .unwrap_or_else(|| panic!("missing {fragment}: {text}"))
        };
        assert!(at("\\repeat volta 2") < at("g' 4"));
        assert!(text.contains("\\sustainOn"));
        assert!(at("g' 4") < at("\\staccato"));
        assert!(at("\\staccato") < at("( "));
        assert!(at("( ") < at("a' 4"));
        assert!(at("a' 4") < at(") "));
        assert!(text.contains("\\sustainOff"));
        assert!(text.contains("<>\\p"));
    }

    #[cfg(feature = "musicxml")]
    #[test]
    fn lyrics_follow_the_voice_without_a_fabricated_staff_id() {
        let xml = include_str!("musicxml/fixtures/expressions.musicxml");
        let score = crate::musicxml::from_musicxml_for_lilypond(xml).unwrap();
        let text = to_lilypond(&score, &LilyOptions::default()).unwrap();
        assert!(text.contains("\\addlyrics"));
        assert!(!text.contains("alignBelowContext"), "{text}");
        assert!(text.contains("\\set ignoreMelismata = ##t"), "{text}");
    }

    #[cfg(feature = "musicxml")]
    #[test]
    fn overlapping_musicxml_slurs_keep_distinct_start_and_end_ids() {
        let score = crate::musicxml::from_musicxml_for_lilypond(include_str!(
            "musicxml/fixtures/overlapping-slurs.musicxml"
        ))
        .unwrap();
        let text = to_lilypond(&score, &LilyOptions::default()).unwrap();
        for id in 1..=4 {
            assert_eq!(text.matches(&format!("\\={id}(")).count(), 1, "{text}");
            assert_eq!(text.matches(&format!("\\={id})")).count(), 1, "{text}");
        }
    }

    #[cfg(feature = "musicxml")]
    #[test]
    fn slur_from_grace_note_attaches_inside_grace_music() {
        let xml = r#"<score-partwise version="4.0"><part-list><score-part id="P1"><part-name>Flute</part-name></score-part></part-list>
        <part id="P1"><measure number="1"><attributes><divisions>1</divisions></attributes>
        <note><grace slash="no"/><pitch><step>G</step><octave>4</octave></pitch><voice>1</voice><type>16th</type><notations><slur type="start" number="1"/></notations></note>
        <note><pitch><step>C</step><octave>5</octave></pitch><duration>1</duration><voice>1</voice><type>quarter</type><notations><slur type="stop" number="1"/></notations></note>
        </measure></part></score-partwise>"#;
        let score = crate::musicxml::from_musicxml_for_lilypond(xml).unwrap();
        let text = to_lilypond(&score, &LilyOptions::default()).unwrap();
        let grace = text.find("\\grace {").unwrap();
        let start = text.find("\\=1(").unwrap();
        let close = text[start..].find('}').unwrap() + start;
        let stop = text.find("\\=1)").unwrap();
        assert!(grace < start && start < close && close < stop, "{text}");
        assert!(text[grace..start].contains("g' 16"), "{text}");
    }

    #[cfg(feature = "musicxml")]
    #[test]
    fn explicit_page_breaks_use_minimal_page_breaking() {
        let xml = r#"<score-partwise version="4.0"><part-list><score-part id="P1"><part-name>Flute</part-name></score-part></part-list>
        <part id="P1"><measure number="1"><attributes><divisions>1</divisions></attributes><note><pitch><step>C</step><octave>4</octave></pitch><duration>1</duration><type>quarter</type></note></measure>
        <measure number="2"><print new-page="yes"/><note><pitch><step>D</step><octave>4</octave></pitch><duration>1</duration><type>quarter</type></note></measure></part></score-partwise>"#;
        let score = crate::musicxml::from_musicxml_for_lilypond(xml).unwrap();
        let text = to_lilypond_with_layout(&score, &LilyOptions::default(), false).unwrap();
        assert!(text.contains("\\pageBreak"));
        assert!(text.contains("page-breaking = #ly:minimal-breaking"));
        let ignored = to_lilypond_with_layout(&score, &LilyOptions::default(), true).unwrap();
        assert!(!ignored.contains("\\pageBreak"));
        assert!(!ignored.contains("ly:minimal-breaking"));
        let ordinary = crate::musicxml::from_musicxml_for_lilypond(include_str!(
            "musicxml/fixtures/overlapping-slurs.musicxml"
        ))
        .unwrap();
        let ordinary = to_lilypond(&ordinary, &LilyOptions::default()).unwrap();
        assert!(!ordinary.contains("ly:minimal-breaking"));
    }
}
