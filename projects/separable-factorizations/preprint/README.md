# Counting permutations that need a third separable factor

[Read the manuscript](run-bounds.pdf) or [edit its Typst source](run-bounds.typ). The manuscript and supplement share the DOI [10.5281/zenodo.24955912](https://doi.org/10.5281/zenodo.24955912).

The commands below run from the project directory containing `lakefile.toml`.

## The two boundary theorems

```sh
lake build
```

The project uses Lean 4.36.0 and its standard library. The bundled certificates suffice for the build. The current proof of each count uses only `propext`, `Classical.choice`, and `Quot.sound`. The registry [Challenge](../Challenge.lean) states both classifications and both counts. The dated Zenodo supplement used native evaluation for the negative finite checks.

| Manuscript claim | Formal entry point |
| --- | --- |
| Theorem 1, relative forbidden pattern in each box | `three_eight_index_three` and `four_five_index_three` in [BoundaryPatterns.lean](../lean/BoundaryPatterns.lean) |
| Theorem 1, exactly which ordinary length-$n$ permutations are counted, no repetitions, and the binomial counts | `enumerate_three_eight` and `enumerate_four_five` in [PaperTheorems.lean](../lean/PaperTheorems.lean) |
| Lemma 2, both directions of the rectangular representation | `run_bounds_iff_grid` in [RunBox.lean](../lean/RunBox.lean) |
| Lemma 3, negative checks and positive single deletions, plus the separate 20-letter example | [BoundaryCores.lean](../lean/BoundaryCores.lean) and [projected-clause soundness](../lean/ProjectedClause.lean) |
| Proposition 5, stable gathering of four groups | `four_groups_three_rounds` in [FourRuns.lean](../lean/FourRuns.lean) |
| Two positive rectangles used in Corollary 6 | [RunGrid.lean](../lean/RunGrid.lean) |
| Theorem 7, individual length-12 obstruction, its minimality and its three-round witness | [Obstruction.lean](../lean/Obstruction.lean) and [Deletion.lean](../lean/Deletion.lean) |

For Theorem 1, `HasRunBounds r c (identityWord n) ys` allows a partition of the target into at most $r$ increasing blocks and of the identity into at most $c$ subwords of the target. The second condition is the inverse run bound. `EnumeratesIndexThree` gives a duplicate-free list and proves for every word that membership is equivalent to being a permutation of $1,\ldots,n$ in the box that admits three rounds and fails in two. A round may keep every node in place. The binomial coefficient in the theorem is defined by Pascal's recurrence.

## Replaying the computations

Python 3.10 or later can check all ten individual obstruction files, their stored positive middles, and the small extensions used to check the first nonzero terms of each binomial count.

```sh
for record in data/obstruction-*.json; do python3 code/verify_obstruction.py "$record" || exit 1; done
audit=$(mktemp)
python3 code/check_run_grid.py > "$audit" && diff -u data/run-grid-check.tsv "$audit"
```

To regenerate the three published CNF/LRAT pairs and the additional length-12 certificate, use the CaDiCaL binary supplied with the pinned Lean toolchain. The diff is empty with CaDiCaL 2.1.2.

```sh
proof_dir=$(mktemp -d)
python3 code/paper_refutations.py "$proof_dir"
diff -r lean/certificates "$proof_dir"
python3 code/kernel_refutations.py
```

The translator follows positive LRAT propagation hints to a contradiction, generating separate modules for the projected input clauses and the derived clauses. Every input clause is checked against the round relation in Lean. The proof of the contradiction is a term checked by the kernel. Running the translator reproduces the `lean/Core*Clauses.lean` and `lean/Core*Certificate.lean` sources.

The unrestricted coverage assertion of Theorem 7 uses a separate computation. These commands build both Rust binaries in a fresh target directory, verify every returned positive middle in Python, and compare the tables. The second run also prints the sole failing representative to standard error, the permutation $i\mapsto 5i\bmod 13$.

```sh
census_dir=$(mktemp -d)
cargo build --release --locked --manifest-path code/Cargo.toml --target-dir "$census_dir"
python3 code/census.py "$census_dir/release/knot-two-rounds" 9 > "$census_dir/small.tsv"
python3 code/census.py "$census_dir/release/knot-two-rounds" 12 --min-n 10 --representatives "$census_dir/release/knot-simple-reps" > "$census_dir/simple.tsv"
diff data/census.tsv "$census_dir/small.tsv"
diff data/simple-orbits.tsv "$census_dir/simple.tsv"
```

Section 4 gives the mathematical argument for reducing the census to simple permutation representatives. Its coverage, the sharp-maximum table as a whole, and the fixed-box asymptotic have proofs or computational evidence as described in the manuscript. The main Lean enumeration uses none of the census tables.

## Typesetting

The local review PDF was built with Typst 0.15.1.

```sh
typst compile preprint/run-bounds.typ preprint/run-bounds.pdf
```
