# Shared unknot diagrams

The [paper](shared-unknot.pdf) and [vector figure](figures/four-crossings.svg) use the following conventions.

| Source | What it counts or proves | Use in the manuscript |
| --- | --- | --- |
| [Stoimenow, §§1.1–2 and Corollary 2.1](https://arxiv.org/pdf/math/0210174#page=7) | Rational unknotting-number-one knots of minimal crossing number **exactly** $n$. A chiral pair contributes one, and the $n$th root of the count tends to √2. A positive Conway presentation gives a minimal alternating diagram. | Choose one member from each mirror class, with one copy of each achiral knot. The full root limit gives exponential growth along the entire sequence of crossing numbers. |
| [McCoy, Theorem 1](https://arxiv.org/pdf/1312.1278#page=2) | Every alternating diagram of an alternating knot of unknotting number one has an unknotting crossing. | Apply it to a reduced alternating diagram with $n$ crossings. Reversing the switch gives the singleton witness, and switching preserves the size of the diagram. |
| [Coward and Lackenby, definition on p. 1 and Corollary 6.6 on p. 22](https://people.maths.ox.ac.uk/lackenby/rei09n11.pdf#page=22) | At most $48^{D+1}$ connected oriented link diagrams with **at most** $D$ crossings, up to ambient isotopy of the plane preserving the decorated diagram. | Orienting an unknot diagram puts it among the counted diagrams. Forgetting orientation covers all candidates. Each diagram gives at most $D$ target types, also after taking mirror classes. |
| [Kauffman and Lambropoulou, Theorems 1–2 and Fig. 14](https://homepages.math.uic.edu/~kauffman/IntellUnKnot.pdf) and [Knot Atlas, figure-eight](https://katlas.org/wiki/4_1) | Rational tangles and their numerator closures. The numerator closure of $3/2$ is a trefoil of one handedness, and the alternating Conway diagram 22 gives the figure-eight. | We fix the twist sign by the drawing. Mirroring changes all overpasses simultaneously. A single preparation serves the depicted trefoil and the figure-eight. |

## Reproduce the figure

Run these commands from `projects/shared-unknot/` with Python 3.10 or newer and Typst 0.15.1.

```sh
audit=$(mktemp -d)
python3 code/shared_figure.py > "$audit/four-crossings.svg" && diff -u preprint/figures/four-crossings.svg "$audit/four-crossings.svg"
python3 code/shared_figure.py --check > "$audit/figure-check.tsv" && diff -u data/figure-check.tsv "$audit/figure-check.tsv"
typst compile --root ../.. --creation-timestamp 1796601600 preprint/shared-unknot.typ
```

The [generator](../code/shared_figure.py) uses the same four closure arcs and two fixed horizontal twists in each panel. It changes one member of the vertical pair relative to the central panel. The check propagates all pairs of initial colors through both boxes, imposes the closure equations and counts Fox colorings modulo 3 and 5. The tangle classification and four-crossing lower bound are written proofs. The asymptotic theorem uses the cited enumeration and diagram bound. Run `lake build` here to check the [finite counting theorem and quadratic transfer](../Challenge.lean). Lean proves the bound on covered families by enumerating subsequences. It then shows that a pool of at least $n2^{\lfloor n/8\rfloor}$ targets contains an $n$-element family missed by all preparations of cost at most $\lfloor n/8\rfloor^2$ for $n\ge24$. Given individual preparations and a cost-subadditive join preserving the outcomes of each summand, it also constructs a preparation costing at most $n^2$. Outcomes may repeat and need no prescribed enumeration order. The diagram interpretation of the hypotheses, the high-probability statement with the paper’s constant, and the explicit-family question are recorded in the [proof scope](../formalization.yaml).
