//! Emit the lexicographically least member of each dihedral orbit of simple
//! permutations. The length is read from standard input.
use std::io::{self, BufRead, BufWriter, Write};

const LIMIT: usize = 63;

fn simple(p: &[u8]) -> bool {
    for (start, &first) in p.iter().enumerate() {
        let (mut lo, mut hi) = (first, first);
        for (offset, &value) in p[start + 1..].iter().enumerate() {
            lo = lo.min(value);
            hi = hi.max(value);
            let span = offset + 1;
            if usize::from(hi - lo) == span && span < p.len() - 1 {
                return false;
            }
        }
    }
    true
}

fn representative(p: &[u8], inverse: &mut [u8]) -> bool {
    let n = p.len();
    let complement = |x| n as u8 + 1 - x;
    let first = p[0];
    let last = p[n - 1];
    if first > last || first > complement(first) || first > complement(last) || !simple(p) {
        return false;
    }
    for (i, &value) in p.iter().enumerate() {
        inverse[usize::from(value) - 1] = (i + 1) as u8;
    }
    for order in [p, &*inverse] {
        for reverse in [false, true] {
            for flip in [false, true] {
                for (i, &original) in p.iter().enumerate() {
                    let value = order[if reverse { n - 1 - i } else { i }];
                    let transformed = if flip { complement(value) } else { value };
                    if transformed < original {
                        return false;
                    }
                    if transformed > original {
                        break;
                    }
                }
            }
        }
    }
    true
}

fn next_permutation(p: &mut [u8]) -> bool {
    let Some(pivot) = p.windows(2).rposition(|pair| pair[0] < pair[1]) else {
        return false;
    };
    let (prefix, suffix) = p.split_at_mut(pivot + 1);
    // The suffix is decreasing and starts above the pivot.
    let next = suffix
        .iter_mut()
        .rev()
        .find(|x| **x > prefix[pivot])
        .unwrap();
    std::mem::swap(&mut prefix[pivot], next);
    suffix.reverse();
    true
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut line = String::new();
    let n = loop {
        if input.read_line(&mut line)? == 0 {
            break None;
        }
        if let Some(token) = line.split_ascii_whitespace().next() {
            break token.parse::<usize>().ok();
        }
        line.clear();
    };
    let n = n.filter(|n| (4..=LIMIT).contains(n)).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "Expected a length from 4 to 63",
        )
    })?;
    let mut output = BufWriter::new(io::stdout().lock());
    let mut p: Vec<_> = (1..=n as u8).collect();
    let mut inverse = vec![0; n];
    loop {
        if representative(&p, &mut inverse) {
            for (i, value) in p.iter().enumerate() {
                if i > 0 {
                    write!(output, " ")?;
                }
                write!(output, "{value}")?;
            }
            writeln!(output)?;
        }
        if !next_permutation(&mut p) {
            break;
        }
    }
    output.flush()
}
