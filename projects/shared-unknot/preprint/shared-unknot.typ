#import "../../../shared/preprint.typ": draft
#show: draft.with("One unknot diagram for many crossing changes", "8 December 2026")

A single crossing change can turn an unknot diagram into a trefoil. A different crossing of the *same* diagram can give the figure-eight knot. How large must a diagram be to offer every knot in a prescribed family? For all sufficiently large $n$, there are $n$ rational knots, each individually attainable with exactly $n$ crossings, for which every shared diagram has $Omega(n^2)$ crossings. A connected sum of the individual preparations always uses at most $n^2$.

= Two switches on four crossings

For a nonempty finite set $F$ of nontrivial unoriented knots of unknotting number one, let $s(F)$ be the least crossing count of a plane diagram of the unknot from which each $K in F$ is obtainable by switching exactly one crossing. Each switch starts from the same over/under assignment. Ambient isotopy can simplify the resulting knot. Write $s(K)$ for a singleton and $c(K)$ for its minimal crossing number. We distinguish mirror images except where we explicitly choose a representative of a mirror pair.

#figure(image("figures/four-crossings.svg", width: 100%),
  caption: [Read outwards from the center. The gap at a crossing marks the strand passing under. Only the overpass at A changes in the left panel. Only the overpass at B changes in the right panel. The numbers are rational tangle fractions before numerator closure.])

The two horizontal twists contribute 2. In the vertical box use coefficient $b$, counting the two half-twists with signs, so the fraction is $[2,b]=2+1/b$. In each box a positive half-twist takes the northwest strand over to the southeast, with the page held as drawn. In the center A and B have opposite signs. They cancel by a Reidemeister II move, leaving fraction $1/0$. Its numerator closure is an unknot. Both crossings must remain visible in the preparation.

Flipping A gives $b=-2$ and fraction $3/2$. The denominator $2$ is congruent to $-1$ modulo 3, so Schubert's numerator-closure classification identifies this with the closure of an integer tangle of three twists of one handedness. Flipping B instead gives $b=2$ and the standard alternating Conway diagram $22$ of the figure-eight. Mirroring the entire figure gives the other trefoil handedness and the same figure-eight. Every preparation uses at least four crossings, since switching to the figure-eight preserves the crossing count of the displayed projection. Hence $s({3_1,4_1})=4$ for either choice of trefoil. The two separate minima sum to seven. [1, 2]

#pagebreak()
= Counting families served by one diagram

*Preparation bound.* Given individual diagrams for a family of $k$ knots, take their planar connected sum along arcs away from the designated crossings, adding no crossings. This represents a sum of unknots. Switching in one summand gives its target summed with unknots. Thus $s(F)<=sum_(K in F) s(K)$.

*The pool of targets.* Let $N_n$ count rational knots of unknotting number one with minimal crossing number *exactly* $n$, counting each chiral pair once. Stoimenow's Corollary 2.1 gives $lim_(n -> infinity) N_n^(1/n)=sqrt(2)$. Choose one representative of each pair and include each achiral knot once. Every member has a reduced alternating diagram with $n$ crossings. By McCoy's Theorem 1 an alternating diagram of an unknotting-number-one alternating knot has an unknotting crossing. Switching there gives an unknot diagram with $n$ visible crossings, reversible by one switch. Every preparation for $K$ has at least $c(K)$ crossings. Thus $s(K)=c(K)=n$ throughout this pool. Mirroring a chosen diagram gives the same singleton bound for either representative. [3, 4]

*Counting lemma.* For any pool of $N$ distinct knot types and a uniform $k$-subset $F$, the probability that $s(F)<=D$ is at most
$ 48^(D+1) binom(D,k) / binom(N,k). $
Indeed, Coward and Lackenby's Corollary 6.6 counts connected *oriented link diagrams* with *at most* $D$ crossings, up to ambient isotopy of the decorated planar graph in the plane. Every one-component diagram here admits an orientation. Forgetting it gives a surjection onto the candidate unoriented diagrams from the corresponding oriented candidates, so the bound applies without an orientation multiplier. Each fixed diagram supplies at most $D$ different outcomes, one per crossing. It can serve at most $binom(D,k)$ families (zero if $D<k$). Summing over diagrams gives the inequality even if many crossings give the same knot or several diagrams serve one family. If targets are taken modulo mirror, projecting each outcome to its mirror class still leaves at most $D$ outcomes. [5]

*Theorem.* Fix $0<alpha<log(2)/(2 log(48))$. For a uniform $n$-subset of the pool above, $Pr(s(F)>alpha n^2)$ tends to one. In particular for all sufficiently large $n$ the worst shared cost is $Theta(n^2)$.

*Proof.* Write $a=log(2)/2$, so $log N_n=(a+o(1))n$. Take $D=floor(alpha n^2)$ and $k=n$. The diagram factor contributes $alpha log(48)n^2+O(1)$ to the log of the bound, and $log binom(D,n)<=n log(e D/n)=O(n log n)$. The denominator satisfies $binom(N_n,n)>=(N_n/n)^n$, by comparing corresponding factors in the product. The log probability is at most $(alpha log(48)-a+o(1))n^2$. Its leading coefficient is negative. The connected-sum construction supplies the matching upper bound. #h(1fr) $square$

*Passage to long diagrams.* The Lean proof uses one-input, one-output tangle diagrams. Interpret its local moves by tangle isotopy fixing the boundary and close the two ends along the outside. Take unoriented link types as the target of this projection. A preparation isotopic to the straight strand has one component after closure, and switching a crossing preserves that component. Conversely, cut a regular arc beside the unbounded face of a plane knot diagram and present it by horizontal strips. Cutting and closing introduce no crossings. The closure correspondence identifies the long form of an unknot with the straight strand [6]. After switching, closure recovers the switched plane diagram regardless of the chosen arc. Thus each oriented plane diagram in the census supplies one list covering the outcomes of all its long presentations. No choice of cut arc contributes a factor to the count.

#pagebreak()
= Other family sizes and the explicit-family question

More generally, take $1<=k=k(n)<=exp(beta n)$ with $0<=beta<a$. Substitute $D=floor(alpha k n)$ in the same inequality. The terms from the numerator are at most $alpha log(48) k n + O(1)$ and $O(k log n)$. The denominator contributes at least $k(log N_n-log k)>=(a-beta+o(1))k n$. Thus for every fixed $0<alpha<(a-beta)/log(48)$ a uniform $k$-subset has $s(F)>alpha k n$ with probability tending to one, while every such subset costs at most $k n$.

The proof selects families by counting. It leaves open the construction of $n$ explicitly specified knots, for example by a rule on their rational tangle parameters, together with a proof that every shared diagram for them requires $Omega(n^2)$ crossings. Merely exhibiting $n$ distinct determinants forces at least $n$ available switches. A quadratic lower bound by this route would need information about which outcomes can coexist in one diagram.

The four-crossing figure also has a finite check on its crossing assignments. Color the arcs modulo $p$ and impose the Fox relation $v+w=2u$ at each underpass, where $u$ colors the overstrand. For $p=3$ the trefoil, unknot and figure-eight panels have 9, 3 and 3 colorings, respectively. For $p=5$ the counts are 5, 5 and 25. The rational tangle calculation in §1 establishes the knot types. The coloring counts check the depicted switches and do not enter the asymptotic bound.

The Lean supplement proves the probability estimate for every rational $alpha=a/b$ with $48^(2a)<2^b$. For every $t$, eventually at most a $2^(-t)$ fraction of the $n$-subsets have cost at most $floor(a n^2/b)$. Rational thresholds suffice by monotonicity. The formal diagrams are sequences of cups, caps and crossings. Lean proves that a switch is reversible and that stacking preparations adds their crossing counts and preserves their switch outcomes. The theorem takes the local moves, the interpretation as knot types, the growth of the pool, the unknotting crossings and the diagram census as inputs.

*AI contribution.* OpenAI Codex assisted with the counting argument, source checks, figure, Lean formalization and drafting.

= Sources

[1] L. H. Kauffman and S. Lambropoulou. #link("https://homepages.math.uic.edu/~kauffman/IntellUnKnot.pdf")[Hard Unknots and Collapsing Tangles], §§2–3, Theorems 1–2 and Figure 14.

[2] Knot Atlas. #link("https://katlas.org/wiki/4_1")[Knot presentations for the figure-eight], Conway notation $22$.

[3] A. Stoimenow. #link("https://arxiv.org/pdf/math/0210174#page=7")[Generating functions, Fibonacci numbers and rational knots], §§1.1–2, Corollary 2.1.

[4] D. McCoy. #link("https://arxiv.org/pdf/1312.1278#page=2")[Alternating knots with unknotting number one], Theorem 1.

[5] A. Coward and M. Lackenby. #link("https://people.maths.ox.ac.uk/lackenby/rei09n11.pdf#page=22")[An upper bound on Reidemeister moves], introduction and Corollary 6.6.

[6] M. Eisermann. #link("https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/chartriv.pdf#page=5")[Homological characterization of the unknot], §1.2.
