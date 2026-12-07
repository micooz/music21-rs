use std::collections::HashMap;

use crate::notation::{BeamType, Beams};
use crate::stream::{Stream, StreamElement, StreamKind};

type Key = (usize, String);
struct Event<'a> {
    element: &'a StreamElement,
    at: f64,
}

fn collect<'a>(
    stream: &'a Stream,
    at: f64,
    part: usize,
    voice: &str,
    groups: &mut HashMap<Key, Vec<Event<'a>>>,
) {
    let part = if matches!(stream.kind(), StreamKind::Part | StreamKind::PartStaff) {
        stream as *const Stream as usize
    } else {
        part
    };
    let anonymous;
    let voice = if stream.kind() == StreamKind::Voice {
        match stream.id() {
            Some(id) => id,
            None => {
                anonymous = format!("@{:p}", stream);
                &anonymous
            }
        }
    } else {
        voice
    };
    for event in stream.events() {
        let offset = at + event.offset();
        match event.element() {
            StreamElement::Stream(inner) => collect(inner, offset, part, voice, groups),
            e @ (StreamElement::Note(_) | StreamElement::Chord(_) | StreamElement::Rest(_))
                if !e.duration().is_some_and(|d| d.is_grace()) =>
            {
                groups
                    .entry((part, voice.to_string()))
                    .or_default()
                    .push(Event {
                        element: e,
                        at: offset,
                    });
            }
            _ => {}
        }
    }
}

fn beams(element: &StreamElement) -> Option<&Beams> {
    match element {
        StreamElement::Note(n) => Some(n.beams()),
        StreamElement::Chord(c) => Some(c.beams()),
        _ => None,
    }
}

pub(super) fn repairs(score: &Stream) -> (HashMap<usize, Beams>, usize) {
    let mut groups = HashMap::new();
    collect(score, 0.0, 0, "", &mut groups);
    let mut output = HashMap::new();
    let mut isolated = 0;
    for events in groups.values_mut() {
        events.sort_by(|a, b| a.at.total_cmp(&b.at));
        for level in (0..8).rev() {
            let mut run: Vec<&Event<'_>> = Vec::new();
            let flush = |run: &mut Vec<&Event<'_>>,
                         output: &mut HashMap<usize, Beams>,
                         isolated: &mut usize| {
                if run.is_empty() {
                    return;
                }
                let len = run.len();
                let first = beams(run[0].element)
                    .and_then(|b| b.beams().get(level))
                    .and_then(|b| b.beam_type());
                let last = beams(run[len - 1].element)
                    .and_then(|b| b.beams().get(level))
                    .and_then(|b| b.beam_type());
                if len > 1 && first == Some(BeamType::Start) && last == Some(BeamType::Stop) {
                    run.clear();
                    return;
                }
                for (i, e) in run.iter().enumerate() {
                    let key = e.element as *const StreamElement as usize;
                    let b = output
                        .entry(key)
                        .or_insert_with(|| beams(e.element).unwrap().clone());
                    if level >= b.beams().len() {
                        continue;
                    }
                    if len == 1 {
                        let _ = b.beams_mut().remove(level);
                        *isolated += 1;
                    } else {
                        b.beams_mut()[level].set_beam_type(Some(if i == 0 {
                            BeamType::Start
                        } else if i + 1 == len {
                            BeamType::Stop
                        } else {
                            BeamType::Continue
                        }));
                    }
                }
                run.clear();
            };
            // Preserve complete beams through rests before inferring incomplete runs.
            let mut protected = vec![false; events.len()];
            let mut begin = None;
            for (index, event) in events.iter().enumerate() {
                let kind = beams(event.element)
                    .and_then(|b| b.beams().get(level))
                    .and_then(|b| b.beam_type());
                if index > 0
                    && (events[index - 1].at + events[index - 1].element.quarter_length()
                        - event.at)
                        .abs()
                        > 1e-7
                {
                    begin = None;
                }
                match kind {
                    Some(BeamType::Start) => begin = Some(index),
                    Some(BeamType::Stop) => {
                        if let Some(start) = begin.take() {
                            protected[start..=index].fill(true);
                        }
                    }
                    Some(BeamType::Continue) => {}
                    _ if matches!(event.element, StreamElement::Rest(_)) => {}
                    _ => begin = None,
                }
            }
            for (index, event) in events.iter().enumerate() {
                if protected[index] {
                    flush(&mut run, &mut output, &mut isolated);
                    continue;
                }
                let kind = beams(event.element)
                    .and_then(|b| b.beams().get(level))
                    .and_then(|b| b.beam_type());
                if run.last().is_some_and(|last| {
                    (last.at + last.element.quarter_length() - event.at).abs() > 1e-7
                }) {
                    flush(&mut run, &mut output, &mut isolated);
                }
                match kind {
                    Some(BeamType::Start) => {
                        flush(&mut run, &mut output, &mut isolated);
                        run.push(event);
                    }
                    Some(BeamType::Continue) => run.push(event),
                    Some(BeamType::Stop) => {
                        run.push(event);
                        flush(&mut run, &mut output, &mut isolated);
                    }
                    _ => flush(&mut run, &mut output, &mut isolated),
                }
            }
            flush(&mut run, &mut output, &mut isolated);
        }
    }
    (output, isolated)
}

#[cfg(all(test, feature = "musicxml"))]
mod tests {
    use super::*;
    use crate::notation::BeamType;

    #[test]
    fn repairs_missing_boundaries_per_voice_across_measures() {
        let xml = r#"<score-partwise version="4.0"><part-list><score-part id="P1"><part-name>Piano</part-name></score-part></part-list><part id="P1">
        <measure number="1"><attributes><divisions>2</divisions><time><beats>2</beats><beat-type>4</beat-type></time></attributes>
        <note><pitch><step>C</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">begin</beam></note>
        <note><pitch><step>D</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">continue</beam></note>
        <note><pitch><step>E</step><octave>4</octave></pitch><duration>2</duration><voice>1</voice><type>quarter</type></note>
        </measure><measure number="2">
        <note><pitch><step>F</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">begin</beam></note>
        <note><pitch><step>G</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">end</beam></note>
        <note><pitch><step>A</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">begin</beam></note>
        <note><pitch><step>B</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">continue</beam></note>
        </measure><measure number="3">
        <note><pitch><step>C</step><octave>5</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">end</beam></note>
        </measure></part></score-partwise>"#;
        let score = crate::musicxml::from_musicxml_for_lilypond(xml).unwrap();
        let (repaired, isolated) = repairs(&score);
        assert_eq!(isolated, 0);
        assert_eq!(repaired.len(), 2);
        let b = repaired
            .values()
            .find(|b| b.beams()[0].beam_type() == Some(BeamType::Stop))
            .unwrap();
        assert_eq!(b.beams()[0].beam_type(), Some(BeamType::Stop));
    }
    #[test]
    fn complete_beam_over_rest_is_not_rewritten() {
        let xml = r#"<score-partwise version="4.0"><part-list><score-part id="P1"><part-name>Piano</part-name></score-part></part-list><part id="P1"><measure number="1"><attributes><divisions>2</divisions></attributes>
        <note><pitch><step>C</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">begin</beam></note>
        <note><rest/><duration>1</duration><voice>1</voice><type>eighth</type></note>
        <note><pitch><step>D</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">end</beam></note>
        </measure></part></score-partwise>"#;
        let score = crate::musicxml::from_musicxml_for_lilypond(xml).unwrap();
        let (repaired, isolated) = repairs(&score);
        assert!(repaired.is_empty());
        assert_eq!(isolated, 0);
    }

    #[test]
    fn isolated_beam_is_reported_in_lilypond() {
        let xml = r#"<score-partwise version="4.0"><part-list><score-part id="P1"><part-name>Piano</part-name></score-part></part-list><part id="P1"><measure number="1"><attributes><divisions>2</divisions></attributes>
        <note><pitch><step>C</step><octave>4</octave></pitch><duration>1</duration><voice>1</voice><type>eighth</type><beam number="1">begin</beam></note>
        <note><rest/><duration>1</duration><voice>1</voice><type>eighth</type></note>
        </measure></part></score-partwise>"#;
        let score = crate::musicxml::from_musicxml_for_lilypond(xml).unwrap();
        let lily =
            super::super::to_lilypond(&score, &super::super::LilyOptions::default()).unwrap();
        assert!(lily.contains("omitted 1 isolated beam marks"));
    }
}
