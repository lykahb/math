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

The [generator](../code/shared_figure.py) uses the same four closure arcs and two fixed horizontal twists in each panel. It changes one member of the vertical pair relative to the central panel. The check propagates all pairs of initial colors through both boxes, imposes the closure equations and counts Fox colorings modulo 3 and 5. The tangle classification and four-crossing lower bound are written proofs. The asymptotic theorem uses the cited enumeration and diagram bound. Run `lake build` here to check the [five registry statements](../Challenge.lean). The finite quadratic bound applies for $n\ge24$ and threshold $\lfloor n/8\rfloor^2$. The sharp estimate is also checked. Whenever $48^{2a}<2^b$ with $b>0$, for each $t$ the proportion covered below $\lfloor an^2/b\rfloor$ is eventually at most $2^{-t}$. The formal proof uses integers throughout. The pool-growth hypothesis says that for each $u<2^v$, eventually $u^n\le N_n^{2v}$.

A [Morse diagram](../lean/MorseDiagram.lean) is a sequence of cups, caps and crossings on a strip with compatible boundary counts. Lean enumerates each crossing once, reverses each switch, and proves that the outcomes of stacked unknot preparations are the concatenation of the individual outcome lists. For the knot application, take the move relation to be tangle isotopy relative to the boundary. Closing the ends gives a total projection to unoriented link types, including presentations containing closed components. A preparation isotopic to a straight strand closes to a single knot, as does each of its switches. Cutting an arc on the boundary of the unbounded face gives a Morse representative with the same crossing sites. Closing after any switch recovers the same target independently of the chosen cut. Thus one planar representative per census entry covers the outcomes of every associated preparation. Closure identifies the long unknot with the straight strand. [Eisermann, §1.2](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/chartriv.pdf#page=5) Additional cups and caps can give many descriptions of the same plane diagram. The theorem allows a projection from based diagram classes to the target convention. Identifying those classes with knots, selecting the mirror-reduced rational pool, and instantiating the three source results above remain outside the checked declarations. A rule specifying an explicit hard family remains open.
