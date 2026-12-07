//! Read one permutation of 1..=n per line. Report the original line, the
//! first feasible middle order (or NO), and the number of visited DFS nodes.
use std::io::{self, BufRead, Write};
use std::process::ExitCode;

const LIMIT: usize = 63;
type Predecessors = [u64; LIMIT];

// The set bits in ascending order determine which witness is reported first.
struct Letters(u64);

impl Iterator for Letters {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let letter = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(letter)
    }
}

#[derive(Clone, Copy, Default)]
struct Rule {
    third: u64,
    fourth: u64,
}

struct Search {
    n: usize,
    // Each ordered pair (a, b) has one rule from each exterior order.
    rules: Vec<[Rule; 2]>,
    middle: Vec<usize>,
    nodes: u64,
}

impl Search {
    fn new(target: &[usize]) -> Self {
        let n = target.len();
        let mut search = Self {
            n,
            rules: vec![[Rule::default(); 2]; n * n],
            middle: Vec::with_capacity(n),
            nodes: 0,
        };
        let identity: Vec<_> = (0..n).collect();
        search.prepare(0, &identity);
        search.prepare(1, target);
        search
    }

    fn prepare(&mut self, side: usize, order: &[usize]) {
        let mut below = [0; LIMIT];
        let mut above = [0; LIMIT];
        let mut seen = 0;
        let all = (1u64 << self.n) - 1;
        for &a in order {
            below[a] = seen;
            seen |= 1 << a;
            above[a] = all ^ seen;
        }
        for (i, &lo) in order.iter().enumerate() {
            for &hi in &order[i + 1..] {
                let between = above[lo] & below[hi];
                self.rules[lo * self.n + hi][side] = Rule {
                    third: below[lo],
                    fourth: between,
                };
                self.rules[hi * self.n + lo][side] = Rule {
                    third: above[hi],
                    fourth: between,
                };
            }
        }
    }

    fn visit(&mut self, used: u64, remaining: u64, pred: &Predecessors) -> bool {
        self.nodes += 1;
        if remaining == 0 {
            return true;
        }
        for b in Letters(remaining) {
            if pred[b] & remaining != 0 {
                continue;
            }
            let selected = 1u64 << b;
            let rest = remaining ^ selected;
            let mut next = *pred;
            for a in Letters(used) {
                for rule in &self.rules[a * self.n + b] {
                    let required = rule.fourth & rest;
                    if required != 0 {
                        // Putting a third letter before any such fourth letter
                        // would complete a forbidden 2413 or 3142.
                        for third in Letters(rule.third & rest) {
                            next[third] |= required;
                        }
                    }
                }
            }
            if acyclic(&next, rest) {
                self.middle.push(b);
                if self.visit(used | selected, rest, &next) {
                    return true;
                }
                self.middle.pop();
            }
        }
        false
    }
}

fn acyclic(pred: &Predecessors, mut rest: u64) -> bool {
    while rest != 0 {
        let old = rest;
        for x in Letters(old) {
            if pred[x] & rest == 0 {
                rest ^= 1 << x;
            }
        }
        if rest == old {
            return false;
        }
    }
    true
}

fn parse_target(line: &str) -> io::Result<Vec<usize>> {
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "Invalid input line");
    let mut target = Vec::new();
    let mut seen = 0u64;
    for field in line.split_ascii_whitespace() {
        let value: i32 = field.parse().map_err(|_| invalid())?;
        if !(1..=LIMIT as i32).contains(&value) || seen & (1u64 << (value - 1)) != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Expected a permutation of 1,...,n with n <= 63",
            ));
        }
        let letter = (value - 1) as usize;
        target.push(letter);
        seen |= 1 << letter;
    }
    if target.is_empty() || seen != (1u64 << target.len()) - 1 {
        return Err(invalid());
    }
    Ok(target)
}

fn run() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut buffer = String::new();
    loop {
        buffer.clear();
        if input.read_line(&mut buffer)? == 0 {
            return Ok(());
        }
        let line = buffer.strip_suffix('\n').unwrap_or(&buffer);
        let target = parse_target(line)?;
        let mut search = Search::new(&target);
        let found = search.visit(0, (1u64 << target.len()) - 1, &[0; LIMIT]);
        write!(output, "{line}\t")?;
        if found {
            for (i, &x) in search.middle.iter().enumerate() {
                if i > 0 {
                    write!(output, " ")?;
                }
                write!(output, "{}", x + 1)?;
            }
        } else {
            write!(output, "NO")?;
        }
        writeln!(output, "\t{}", search.nodes)?;
        output.flush()?;
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("{err}");
            ExitCode::FAILURE
        }
    }
}
