# Recognition proof audit and reproduction

Read the [paper](recognition.pdf) alongside its [Typst source](recognition.typ). All commands below start in `projects/two-factor-recognition/`. The scripts require Python 3.10 or newer. The project-relative symlink in `code/` reuses the Boolean solver, separability predicate and witness checker from the published sibling project. The standalone Zenodo ZIP includes the verifier as a regular file.

The reserved Zenodo DOI for this manuscript and supplement is [10.5281/zenodo.25023175](https://doi.org/10.5281/zenodo.25023175).

## What was audited

| Step | Obligation and resolution | Where to inspect |
| --- | --- | --- |
| Restrict a witness at a cut | A guess may prescribe a subtree absent from a particular witness. Restriction is valid for a witness realizing that cut. Grafting expands the identified token in its two prescribed intervals. | Lemma 1 and `Task.cuts` |
| Agree across components | A component has to own the same absolute slots on both sides. Match letter and slot counts for each pair of owners before separating the letter graph. Each slot's two owners then belong to the same component. The union of component bijections covers every letter and slot exactly once. Cell counts alone do not test separability. | Lemma 2 and `compatible_cells`, `components`, `direct` |
| Cut the unknown certificate | Apply Lipton–Tarjan on the remaining real vertices, add leaf mates, cut incident tree edges, then contract the remaining tree fragments. A hole token charges its detached vertices to the child task. The parent's contribution excludes the token. | §3 and `Task.weight` |
| Search and bound the work | Every true cut has a polynomial-size address, and ancestor-first enumeration reaches a balanced prefix. Each balanced guess makes at most $N$ calls of weight at most $2N/3$. The recurrence counts all guesses, including rejections. | §4 and `SeparatorSearch.decide` |
| Bound storage | Depth-first guesses and sequential component calls keep polynomial-size frames on a path. The geometric sum of the cut budgets bounds the suspended enumeration stack. | §4 and `search` inside `decide` |

The audit found no remaining gap in these steps. On a cut, the two ordinary-letter counts sum to the old count and the new hole counts sum to the old count plus one. Substituting in $2u+h-1$ gives exact weight conservation. The implementation's cut budget is six times the integer square root of $8N$ plus six. When $8N$ is a square it permits six extra cuts beyond the stated sufficient budget. This changes neither balance nor the asymptotic bound. The direct solver also runs when the number of letters is bounded by a fixed constant, or all domains are singletons. Even a small letter set can have many holes, so the token-order test must still be polynomial. On singleton domains there is at most one assignment path. The command-line solver uses a fixed small-input Boolean shortcut through length 22. The tests below exercise the cut code directly. The recursive Python reference is subject to the interpreter's stack limit on large inputs.

## Bounded-arity extension

Section 5 proves the bound for two fixed sets of block permutations of arity at most $d$. The weighted version of the separator theorem applies to the same task weight. The generalized search uses the owner-cell test and checks the specified rules at its constant-weight base cases. It omits the separable-hole pruning in `compatible_cells`. The placement corollary minimizes the sum of the component costs. Both results have written proofs. The executable commands and tables below exercise the separable recognition and supplied-grouping algorithms.

## Formal and computational evidence

```sh
lake build
lake env lean code/check_lean_search.lean
python3 code/separator_search.py --force-cuts 2 4 1 3
python3 code/grouping.py 6 2 4 7 1 5 3 --tree '[1,[2,[[3,4],[[5,6],7]]]]'
```

The [five registry statements](../Challenge.lean) include the executable binary search. `recognize_sound` yields two factor trees for the same middle word. `recognize_two_factors` assumes that each feasible large descendant admits a feasible balanced cut sequence. `root_search_bounds` bounds the full prefix traversal and peak live control frames for the concrete recursion. The original owner-fiber theorem and integer recurrence are also compared.

The Lean variant assigns letters to absolute slots. A task inspects only its free slots. Connected components of tasks sharing a slot therefore have independent assignments. On a witness, shared slots identify the same matched leaves as shared letters. The search tests local candidate letters, enumerates contracted cuts on the two frontiers, and stops at a balanced partition. The proof covers nested cuts, independent hole identities and components with no ordinary leaves. The Python solver uses the letter-owner graph and its cell test. The [Lean cross-check](../code/check_lean_search.lean) exercises the binary variant against whole-word and direct task enumeration.

A feasible descendant may follow guesses that cannot extend to a solution at the root. Its embedding uses only the middle coordinate. On each side the history starts from the ordered slots and contracts contiguous token subwords. It therefore specifies nested or disjoint middle intervals even on an unsuccessful branch. For a retained task, use its witnessing tree in middle order. At each omitted task use any plane binary tree in its prescribed middle token order. Substitute inside the reserved hole intervals from the bottom up, then erase the added vertices and cut edges. This embeds all retained fragments on that side in a half-plane with their ordinary leaves in absolute slot order. Join the two copies of each retained slot across the boundary. No exterior-order condition is needed on the erased auxiliary trees. This gives the written planarity argument for the quantification over descendants in `HasSeparators`.

The remaining geometric step is to construct the residual planar certificate of each feasible large descendant and turn its separator into a sequence of at most $6(\lfloor\sqrt{8N}\rfloor+1)$ enumerated cuts whose components all weigh at most $\lfloor 2N/3\rfloor$. Lean checks the real vertex count, the enumeration of every proper witness edge and conservation of task weight. From a supplied vertex separator it checks the six-cuts-per-vertex bound and the surviving color sizes. It also checks that balanced colors of the cut fragments imply acceptance by the computed component test, including isolated hole-only tasks. Instantiating these lemmas on the embedded witness and realizing all named cuts together remain open in Lean. [Certificate balance](../lean/CertificateBalance.lean) For the bit-cost bound in §4, encode the input letters by consecutive ranks so the enumerated alphabet has size at most the input length plus one. Then each prefix operation and constant-weight base call costs polynomial time in the input length. The bounded-arity extension and placement corollary have written proofs. The grouping example prints `null` because all 64 frontiers of that tree fail.

```sh
audit=$(mktemp -d)
python3 code/check_gluing.py > "$audit/gluing-check.tsv" && diff -u data/gluing-check.tsv "$audit/gluing-check.tsv"
python3 code/check_separators.py > "$audit/separator-check.tsv" && diff -u data/separator-check.tsv "$audit/separator-check.tsv"
python3 code/check_grouping.py > "$audit/grouping-check.tsv" && diff -u data/grouping-check.tsv "$audit/grouping-check.tsv"
```

- [Gluing table](../data/gluing-check.tsv). All 24 targets of length four, with all $29^2$ ordered choices of one proper span per side, plus one five-cut configuration per target. The oracle enumerates whole middle words, tests forbidden patterns independently, and checks the absolute positions of the prescribed blocks. The five-cut case leaves two isolated roots with only hole tokens and a cut inside a detached block.
- [Separator table](../data/separator-check.tsv). The seeded legacy audit compares 210 root and progressively cut states of sizes 3–5 with direct position assignment. It also checks weight conservation. The one rejection after trying a balanced split exercises recursive failure. This audit shares the solver's direct routine. The whole-middle oracle above uses a separate feasibility predicate.
- [Grouping table](../data/grouping-check.tsv). The binary trees and ternary cover through length six are exhausted over all targets. There are 41,760 tree–target pairs at length six. The script also checks 100 seeded larger cases and the recorded length-seven failure.

## Typesetting

Typst 0.15.1 can rebuild the archived PDF with the repository font settings and a fixed creation timestamp.

```sh
typst compile --root ../.. --creation-timestamp 1796601600 preprint/recognition.typ
```
