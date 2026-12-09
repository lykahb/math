# Shared unknot diagrams can require quadratically many crossings

A shared preparation fixes one diagram of the unknot, including every overpass. Each target gets one switch starting from that diagram. The [working paper](preprint/shared-unknot.pdf) develops the question from the [four-crossing example](preprint/figures/four-crossings.svg) to a quadratic worst-case bound. The starting note was `research/shared-unknot.md` in the read-only knot-theory checkout.

| Claim | Written proof | Computational checks or open work |
| --- | --- | --- |
| One trefoil handedness and the figure-eight have shared cost four | §1, numerator closures and the figure-eight crossing lower bound | [Figure check](data/figure-check.tsv) verifies both individual flips and the Fox colorings of each panel. Mirroring gives the other trefoil. |
| Every knot in the mirror-reduced pool has singleton cost exactly its crossing number | §2, minimal alternating diagrams and McCoy's theorem | Uses published results with their conventions recorded in the [guide](preprint/README.md). |
| Most uniform $n$-subsets of the specified pool require order $n^2$ crossings, and every family with $n$ singleton preparations of size $n$ costs at most $n^2$ | §2, counting lemma and connected sums | Lean proves the sharp limiting estimate at rational thresholds and constructs a shared preparation with exactly $n^2$ crossings in the [Morse diagram model](lean/MorseDiagram.lean). The chosen local moves, knot interpretation and three published inputs remain explicit in the [theorem](Challenge.lean). |
| For $1\le k\le e^{\beta n}$, with fixed $0\le\beta<\log(2)/2$, the worst and typical orders in the pool are $kn$ | §3, the same counting inequality | Written asymptotic proof. |
| A concrete family given by a simple parameter rule with a proved quadratic lower bound | Open | The counting proof does not specify such a family. |

[Editable Typst source](preprint/shared-unknot.typ) · [Sources and reproduction](preprint/README.md)

[Registry statements](Challenge.lean) · [Proofs](Solution.lean) · [Scope and provenance](formalization.yaml)
