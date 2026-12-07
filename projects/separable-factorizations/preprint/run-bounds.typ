#set document(
  title: "Counting permutations that need a third separable factor",
  author: "Borys Lykakh",
)
#set page(paper: "us-letter", margin: (x: 1.05in, y: 0.85in), numbering: "1")
#set text(font: "STIX Two Text", size: 11pt)
#show math.equation: set text(font: "STIX Two Math")
#set par(justify: true, leading: 0.68em)
#set heading(numbering: "1.")
#let claim(name, body) = block(inset: (left: 9pt), stroke: (left: 0.8pt + gray))[#strong(name) #body]
#let refurl(u,t) = link(u)[#t]

#align(center)[
  #text(size: 19pt, weight: "semibold")[Counting permutations that need\
  a third separable factor] \
  #v(3pt)
  #text(size: 12pt)[Borys Lykakh] \
  #text(size: 10pt)[Research draft · 7 December 2026 · #link("https://doi.org/10.5281/zenodo.24955912")[10.5281/zenodo.24955912]]
]

*Abstract.* A separable factor rearranges a word by choosing a binary grouping and interchanging children at any set of its nodes. We count the permutations for which a third factor is necessary when both descents and inverse descents are bounded. Among length-$n$ permutations with at most three increasing runs and eight inverse runs, the number is $binom(n+1,23)$. With bounds four and five it is $binom(n+1,19)$. Each class has a single minimal obstruction to two factors. The obstructions are multiplication by 3 modulo 23 and by 4 modulo 19, respectively. A construction that gathers four prescribed subsequences in three rounds gives a sharp upper bound throughout these classes. The counting proofs use two finite minimality certificates and are independent of a separate census of unrestricted permutations through length 12.

= Two factors and two run bounds

A *round* takes a word of distinct letters, chooses a full binary tree with that word as its frontier, and swaps the two children at any chosen nodes. The resulting relative permutation is separable. Conversely, the recursive definition by direct and skew sums gives a tree for every separable permutation. Rounds are reversible. Write $s(pi)$ for the minimum number of rounds from the identity to $pi$, with $s("id")=0$. The class $C = "Sep" compose "Sep"$ consists of permutations of index at most two. Karpilovskij studied products of permutation classes [1]. Bonnet, Bourneuf, Geniet and Thomassé introduced the separable index and asked about computing a shortest factorization [2].

An *increasing run* is a maximal consecutive increasing block. Its count is one plus the number of descents of a nonempty permutation. Write $B(r,c)$ for the permutations with at most $r$ runs and whose inverses have at most $c$ runs. Unless indicated otherwise, the first bound concerns the permutation itself. A pattern is obtained by selecting entries and replacing their values by their ranks.

#claim[Theorem 1.][Within each box below, a permutation has index three exactly when it contains the displayed pattern. All other permutations in the box have index at most two. The last column counts distinct permutations of length $n>=1$.]

#align(center)[#table(
  columns: (auto, auto, auto), align: center, inset: (x: 13pt, y: 4pt), stroke: none,
  table.hline(), [*Run bounds*], [*Forbidden pattern for two factors*], [*Number of index three*], table.hline(stroke: 0.5pt),
  [$B(3,8)$], [$i arrow.r.bar 3i mod 23$, $1<=i<=22$], [$binom(n+1,23)$],
  [$B(4,5)$], [$i arrow.r.bar 4i mod 19$, $1<=i<=18$], [$binom(n+1,19)$], table.hline())]

The binomial coefficient is zero below its natural range. Thus the first three nonzero counts in $B(3,8)$ are 1, 24 and 300. In $B(4,5)$ they are 1, 20 and 210. Inversion gives the statements with the two bounds exchanged.

At length 19, for example, the 20 exceptional permutations in $B(4,5)$ have a short description. Start with the 18-letter obstruction. One can put a new minimum first, put a new maximum last, or expand any one of the 18 letters into a pair of consecutive increasing values, shifting the larger values up by one. These choices give distinct permutations and exhaust the exceptions at this length.

#pagebreak()
= From a rectangle to one forbidden pattern

Number the cells of an $r times c$ rectangle down successive columns, starting at one. Read the cells across successive rows. Denote the resulting permutation by $T(r,c)$. More generally put a nonnegative weight in each cell, omit empty cells, and replace each occupied cell by an increasing interval whose length is its weight. This produces an ordinary permutation after standardization.

*Lemma 2.* These weighted rectangles represent exactly $B(r,c)$.

*Proof.* For a target in the box, use its increasing runs as rows and its inverse runs as columns. A column is an interval of values which occur in increasing position order. Within a row the columns occur from left to right, and within a column values occur by row. Their intersection is therefore consecutive in both orders and increasing. Its cardinality is the cell weight. Pad by empty rows or columns when needed. Conversely each row in the construction is increasing, and each column is increasing in the inverse order. This gives the two bounds. Run matrices and two-sided descent statistics also occur in Petersen's treatment of contingency tables [3]. #h(1fr) $square$

Deleting letters from a round and pruning unary nodes preserves the induced round on a nonempty subword. Replacing a letter with an increasing block preserves the round by grafting an unchanged subtree at its leaf. The same argument applies to any number of rounds. Adding an initial minimum or a final maximum also preserves membership in $C$. A pair of words on the same letters admits two rounds exactly when some middle order can be reached in one round from each word.

Put $k=r c$. The first and last cells of $T(r,c)$ are its minimum and maximum. Remove those two cells and standardize. At interior position $i=c u+v$ in zero-based rectangle coordinates, the standardized value is $r v+u$, congruent to $r i$ modulo $r c-1$. For $1<=i<=k-2$ the values lie between 1 and $k-2$ and are distinct. Thus the interior pattern is $P(i)=r i mod (k-1)$.

*Finite lemma 3.* For $(r,c)=(3,8)$ and $(4,5)$, $P$ has no two-round witness and each one-letter deletion of $P$ has one. The certificate method is given in §5.

If an interior cell is empty, that core letter can first be deleted. The remaining weighted rectangle is obtained by further deletions, increasing inflations and optional endpoint blocks. Lemma 3 puts the result in $C$. If every interior cell is occupied, selecting one entry from each realizes $P$, hence the result lies outside $C$. This proves the relative avoidance assertion and shows that $P$ is the unique minimal obstruction in its box.

*Counting.* There are $k-2$ required positive weights and two optional endpoint weights. A failing permutation recovers these weights uniquely. Read off its initial consecutive string beginning at 1 and its terminal consecutive string ending at $n$, each possibly empty. The core begins above its minimum and ends below its maximum. In the remaining word, the maximal strings of consecutive entries increasing by one recover the interior blocks in core order. Successive entries of $P$ never differ by $+1$, so two adjacent blocks cannot merge. Distributing the remaining $n-(k-2)$ entries among $k$ cells gives $binom(n+1,k-1)$. The upper bound of three follows in §3. #h(1fr) $square$

#pagebreak()
= The sharp number of rounds

*Lemma 4.* A single round on any nonempty word places the letters of a prescribed subset at the front in their original order and the others at the back in reverse order.

*Proof.* Peel off the first letter, recurse on the remaining word, and attach the peeled letter at the front or back according to its subset. Each attachment is one node in the same binary tree. This is the split used in the two-shuffle construction of Bonnet et al. [2, Lemma 2.2]. #h(1fr) $square$

*Proposition 5.* Any four prescribed groups $A,B,C,D$ can be gathered stably, in that order, in three rounds. First split $A union B$ from $C union D$ by Lemma 4. Apply the lemma again inside both blocks in parallel, selecting $A$ in the first and $C$ in the second. The four blocks are now $A, B^("rev"), C^("rev"), D$, where the superscript reverses original order. Reverse the two middle blocks in the final round. Empty groups are allowed. Applying this to the values in the four increasing runs of a target, starting from the identity, proves the bound. Reversibility gives it also when the inverse has at most four runs.

*Corollary 6.* For positive bounds with $a=min(r,c)<=4$ and $b=max(r,c)$, the maximum index over all lengths is as follows.

#align(center)[#table(columns: (auto, auto, auto), align: center, inset: (x: 14pt,y: 3pt), stroke: none,
  table.hline(), [*Smaller bound*], [*Larger bound*], [*Maximum index*],table.hline(stroke: 0.5pt),
  [1],[any],[0], [2],[2],[1], [2],[$b>=3$],[2], [3],[$3<=b<=7$],[2], [3],[$b>=8$],[3], [4],[4],[2], [4],[$b>=5$],[3],table.hline())]

*Proof.* For $a=2$, take the letters of the two increasing runs as groups. Splitting from either exterior order as in Lemma 4 produces the same middle word. The explicit middle orders in §5 put $T(3,7)$ and $T(4,4)$ in $C$. Selecting rows and columns, then applying Lemma 2, proves the upper bounds in all smaller boxes. $T(2,2)=1324$ has index one. By Lemma 2, its patterns and increasing inflations cover the entire $2 times 2$ box. Positions 2 through 5 of $T(2,3)=135246$ realize the nonseparable pattern 2413. The two negative cores in Lemma 3 give the bounds of three by containment. For $a>=5$, containment of $B(4,5)$ also precludes a two-round guarantee. #h(1fr) $square$

The unique-obstruction assertion already changes on passing from $B(3,8)$ to $B(3,9)$. A second deletion-minimal obstruction there is
$ 4,9,14,19,2,5,7,10,12,15,17,20,1,3,6,8,11,13,16,18. $
It has three runs, nine inverse runs, and length 20, so it cannot contain the 22-letter core. Every proper pattern of the latter admits two rounds. The two obstructions are therefore incomparable.

#pagebreak()
= Larger boxes and the unrestricted census

For fixed $r,c>=2$, $T(r,c)$ has the largest index in its box by Lemma 2. A uniformly chosen length-$n$ permutation in the box attains this maximum with probability $1-O_(r,c)(1/n)$. To see this, contract all maximal strings of adjacent entries increasing by one. The resulting permutation is unique. Its length is at most $r c$, since each occupied cell is one such string or part of one. Restriction and increasing inflation give equality of indices. The inverse run count and the ordinary run count are both unchanged. If $b_(j,t)$ counts reduced words of length $j$ of index $t$ in the box, the exact number for $n>=1$ is
$ sum_(j=1)^(r c) b_(j,t) binom(n-1,j-1). $
At length $r c$ all cells must be occupied, and only $T(r,c)$ occurs. It has no adjacent increase by one. Its expansions contribute order $n^(r c-1)$, while smaller reduced words contribute $O_(r,c)(n^(r c-2))$. The use of increasing inflations here is a special case of methods for enumerating polynomial permutation classes [4].

*Computational theorem 7.* Among unrestricted permutations, the shortest elements outside $C$ have length 12. They are $i arrow.r.bar 5i mod 13$ and its reverse. Both have index three. There exist deletion-minimal obstructions at each length from 16 through 22.

*Reduction and coverage.* The class $C$ is closed under inflation by its own elements: graft the local witness at the corresponding leaf in each of two outer rounds. This is also an instance of [2, Lemma 2.1]. By the basis criterion of Albert and Atkinson [5, Proposition 3.1], a minimal obstruction must therefore be simple. Indeed, a proper block of consecutive positions with consecutive values and length greater than one could be contracted to one letter. Both block and quotient would belong to $C$ by minimality, giving a construction by inflation. Reversing, complementing or inverting the permutation preserves membership. For reversal of an exterior order, mirror the corresponding one-round tree and toggle the required choices so its middle frontier is retained. Inversion exchanges the exterior orders up to relabeling.

The computation checks all 409,113 permutations at lengths 1 through 9. For each subsequent length it enumerates permutations in lexicographic order, keeping simple permutations which are least in their orbit under the eight square symmetries. A separate splitter verifies each positive middle. The representative counts are 37,550 at length 10, 432,361 at length 11 and 5,414,094 at length 12. The only rejection is the displayed representative at length 12. Its inverse and its reversal are both its complement since $5^2 equiv -1 mod 13$, giving an orbit of size two. Induction using the interval reduction covers all omitted nonsimple permutations. Every single deletion of each claimed larger obstruction has a stored positive witness and the whole order is checked independently. In particular, any uniform upper bound on the size of a smallest forbidden subpattern must be at least 22. Whether such a bound exists remains open here.

#pagebreak()
= Certificates and reproducibility

A clause variable records which of two distinct letters occurs first in the middle. For each triple, forbid both directed cycles. From each exterior order forbid chains of four letters whose pattern is 2413 or 3142 in the middle. The clauses are necessary because a round, restricted to four letters, cannot produce either pattern. For the three negative instances used in §§2–3, CaDiCaL supplies an LRAT refutation on a subset of these clauses.

Lean also verifies necessity directly. For each clause project the two exterior words onto the letters mentioned in its literals. Filtering preserves a round and preserves the relative order of either letter pair. An insertion search with a proved completeness direction enumerates a superset of possible projected middles. Every retained middle satisfies the clause. A global middle would therefore satisfy all clauses, contradicting the sound LRAT checker in the Lean standard library. This argument lets the clause generator and SAT solver remain outside the proof assumptions. The closed Boolean calculation uses Lean's native evaluator and trusts its compiler. Positive witnesses are checked by reconstructing two swap-labelled trees and verifying their frontiers in the kernel.

#align(center)[#table(columns: (auto, auto, auto, auto), align: center, inset: (x: 10pt, y: 4pt), stroke: none,
  table.hline(), [*Negative instance*],[*Pair variables*],[*Retained clauses*],[*Positive deletions*],table.hline(stroke: 0.5pt),
  [Modulo 19],[153],[848],[18], [Modulo 23],[231],[822],[22], [Three runs, nine inverse runs],[190],[585],[20],table.hline())]

The review supplement includes the clause sets, refutations, positive middles, and a Lean project pinned to version 4.36.0. From its root, run #raw("lake build"). Lean proves both directions of Lemma 2 and Theorem 1 for ordinary permutations. For each positive length, the formalization constructs a list without repetitions, identifies its members exactly by the run bounds and index three, and proves its binomial length. The unrestricted coverage assertion in Theorem 7 uses the Rust census and Python witness verification. The supplement includes the code and data for this separate census and gives commands for both checks.

The positive rectangle witnesses have respective middle words
$ T(3,7): quad 1,2,5,8,7,10,13,19,16,15,18,17,14,11,12,9,6,20,3,4,21; $
$ T(4,4): quad 1,2,3,6,14,10,9,13,12,11,7,8,15,4,5,16. $
The constructor checks both exterior orders against these middles. As an independent check on the first values of the binomial formulas, all distinct extensions of each core by zero, one or two entries were generated and filtered by the two run bounds.

#pagebreak()
#heading(numbering: none)[AI declaration]

I posed the motivating question: how does changing to an equivalent presentation affect what can be reached by a local edit? I directed the investigation toward analogous problems, asked for stronger results, and requested formal proofs and reproducible computations.

OpenAI's Codex contributed to the mathematical research and writing. Codex helped formulate the permutation problem, prove upper bounds on the number of separable factors, and derive exact counts by length of the permutations that require three factors under the stated run bounds. It searched the literature, implemented and ran the computational checks, wrote the Lean formalization, and drafted the manuscript. I have reviewed the final manuscript and take responsibility for its claims.

#heading(numbering: none)[References]
#set par(justify: false)
[1] M. Karpilovskij. #refurl("https://www.combinatorics.org/ojs/index.php/eljc/article/view/v26i1p41", [Composability of permutation classes.]) _Electronic Journal of Combinatorics_ 26 (2019), P1.41.

[2] É. Bonnet, R. Bourneuf, C. Geniet and S. Thomassé. #refurl("https://arxiv.org/abs/2308.02981", [Factoring pattern-free permutations into separable ones.]) SODA 2024.

[3] T. K. Petersen. #refurl("https://dmtcs.episciences.org/articles/6353/download", [A two-sided analogue of the Coxeter complex.]) FPSAC 2016, 991–1002.

[4] C. Homberger and V. Vatter. #refurl("https://arxiv.org/abs/1308.4946", [On the effective and automatic enumeration of polynomial permutation classes.]) _Journal of Symbolic Computation_ 76 (2016), 84–96.

[5] R. Brignall. #refurl("https://oro.open.ac.uk/23475/1/simples-survey.pdf", [A survey of simple permutations.]) Survey manuscript, 2008.
