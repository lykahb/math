# Recognizing a product of two separable permutations in subexponential time

The [working paper](preprint/recognition.pdf) gives the deterministic separator algorithm and a proof audit. Its central question is whether two independently solved components can put different letters in the same middle position. Section 2 proves the exact condition for combining the assignments. The project grew from the read-only knot-theory notes `research/planar-recognition.md`, `research/fixed-grouping.md`, and `tools/separator_search.py`.

| Claim | Written proof | Other evidence or remaining question |
| --- | --- | --- |
| Named cuts can be pasted into two trees with one middle word | §§1–2, cut substitution and component gluing | [Lean](lean/CutTask.lean) checks restriction, grafting, independent components with disjoint free slots and equivalence to a common middle word at the roots. [Forced-cut oracle](code/check_gluing.py) tests the full decision on small prescribed spans. |
| A yes-certificate has a balanced refinement using at most six times the planar separator size in tree-edge cuts | §3, including ordinary leaf pairs and tasks consisting entirely of holes | [Lean](lean/CertificateBalance.lean) checks the real vertex count, the six-cuts bound from a supplied vertex separator, and balance of the surviving colors. Realizing that partition by a sequence of legal cuts on the embedded witness remains a formal obligation. |
| Deterministic recognition in subexponential time and polynomial space | §4, worst-case recurrence with failed guesses and suspended depth-first frames | The [Lean search](lean/SeparatorSearch.lean) proves soundness and proves completeness assuming balanced refinements. [Structural bounds](lean/SearchBounds.lean) give the subexponential prefix count, polynomial frame count and polynomial list of alternatives. Primitive operation costs have a written proof. [Reference search](code/separator_search.py) returns a Boolean. Witness recovery is described in §4. |
| Two fixed sets of bounded-arity block rules admit the same recognition bound | §5, inverse rules on the target side and weighted planar separation | Written proof. The Python separator solver and its differential checks cover the binary separable rules. |
| Allowed middle positions and minimum additive placement cost | §5, summing component optima and minimizing over guesses | Written corollary. Costs may have polynomial bit length. |
| Polynomial recognition with a supplied binary or ternary grouping | §6, endpoint join criterion and backtracking | [Implementation](code/grouping.py) returns a middle word. [Differential checks](data/grouping-check.tsv) compare with explicit frontiers. |
| Length seven is the first failure for some fixed binary grouping | Explicit length-seven grouping and exhaustion below it in the reproduction guide | Finite computational result. |
| Polynomial-time recognition with both groupings unrestricted, or a matching lower bound | Open here | The upper bound leaves the optimal running time unresolved. |

The wider notes also propose a treewidth-table algorithm, grammar-intersection and incidence-treewidth consequences, and a smaller exponential cover by ternary groupings. The audited unrestricted proof uses the cut recursion directly. Those auxiliary arguments are outside this draft's proof audit.

[Editable Typst source](preprint/recognition.typ) · [Reproduction and scope of formalization](preprint/README.md)

[Registry statements](Challenge.lean) · [Scope and provenance](formalization.yaml)
