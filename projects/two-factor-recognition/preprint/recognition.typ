#import "../../../shared/preprint.typ": draft
#show: draft.with(
  "Recognizing a product of two separable permutations in subexponential time",
  "8 December 2026",
  doi: "10.5281/zenodo.25023175",
)

*Abstract.* We decide whether a length-$n$ permutation is a product of two separable permutations in deterministic $2^(O(sqrt(n) log n))$ time and polynomial space. Direct enumeration tries $2^(Theta(n))$ possible first factors in the worst case. Matching the leaves of two factor trees in their common middle order yields a planar graph. We guess balanced cuts by their subtree intervals. Tracking each component’s letters and middle positions lets us assemble independent solutions into one middle order. The bound extends to two fixed sets of bounded-arity block rules.

= What must a recursive solution return?

In one round, swaps at selected nodes of a full binary tree rearrange its leaf word. A *common middle order* is a word reachable from each exterior order in one round. Reversibility gives the factorization problem when the first exterior order is the identity.

*Theorem.* Given two orders on the same $n >= 1$ letters, we can decide deterministically whether they admit a common middle order in $2^(O(sqrt(n) log n))$ time and polynomial space.

Fix absolute positions $0, dots, n-1$ in the unknown middle word. A subtree has a *span* consisting of an interval in its own outer order and a middle interval of the same size. A cut names the span at the child end of a tree edge. Removing several edges gives tasks. Each task stores its root span and its maximal detached spans, called holes. A hole has its own identity even when several holes have equal lengths. Holes are disjoint in each coordinate and their orders can differ.

A task $t$ owns the letters $L_t$ in its outer interval outside its holes, and the slots $P_t$ in its middle interval outside its holes. A filling is a bijection $L_t -> P_t$. In each order contract each hole to one token. The resulting token orders, with ordinary letters placed by the filling, must be the two frontiers of a single round. The parent's tree stops at each hole token. Across opposite sides, the two owners of each ordinary letter must assign it the same slot.

*Lemma 1 (cut and substitution).* Suppose a proper candidate span is disjoint from or encloses each existing hole, enclosing the same holes in both coordinates, and differs from every existing hole. A solution realizing this span as a subtree restricts to solutions of the detached task and its parent with the new hole. Conversely, any such two fillings paste to a solution realizing the cut.

*Proof.* In a witnessing tree replace the cut subtree by a leaf. This preserves both contracted frontiers. In reverse, graft the detached token tree at that leaf. Its outer frontier expands at the prescribed outer interval, and its middle frontier expands at the prescribed middle interval. Both internal orders of the detached task therefore fit. Old holes inside the cut remain indivisible until their own fillings are grafted. Disjointness gives a bijection on the union of the two free sets. Repeated substitution from inner to outer holes handles arbitrary nesting. The forward implication assumes a witness realizing the guess. A feasible input can have infeasible guesses.

= Combining components into one middle order

Start with both copies of every letter and both copies of every middle slot. On each side the free sets of the tasks partition the active letters and slots. Splitting a task preserves each partition. Use a bipartite graph on tasks, with an edge for every letter between its two owners.

For tasks $i,j$ on opposite sides write $L_(i j)=L_i inter L_j$ and $P_(i j)=P_i inter P_j$. A common assignment must restrict to a bijection between each such pair of cells. Reject a guess with unequal cell sizes.

*Lemma 2 (component gluing).* After this test, the refined tasks have a simultaneous solution if and only if every component of the letter graph has a solution using absolute slots and satisfying all its token-order tests.

*Proof.* Each letter has one owner on each side. Its edge assigns it to a unique component. Each slot also has one owner on each side. Its cell is nonempty, so the same owner pair shares some letter by the test. The slot thus belongs to one component, with the same component on both sides. This partitions the active letters and the active slots, including at subsequent recursive calls. A component solution uses the same value for both copies of each letter. On either side its tasks are bijective onto disjoint free sets, whose union is the entire component slot set. Thus the component map is a bijection. Taking the union of these bijections gives one value per letter, uses every active position once, and leaves all token orders valid. Conversely restrict any simultaneous solution to obtain the component solutions. A task with only holes forms an isolated component with an empty assignment, but must still pass its token-order test. #h(1fr) $square$

For example, take exterior words 1234 and 3412. On both sides cut the block of letters 12 and assign it the last two middle slots. The detached tasks may use the word 21, and the complementary tasks may put 34 before the hole. The merged middle is 3421. The parent records the location of the hole but never has to guess which of 1 and 2 appears first.

At the top, reading letters in order of their assigned slots now gives one middle word. Lemma 1 grafts the detached trees on each side into two witnesses for that same word. Equal cell sizes alone certify only the possibility of matching letters to slots. For instance, with both exterior orders 12, a left cut placing letter 1 at slot 0 and a right cut placing it at slot 1 yield individually feasible cuts and incompatible simultaneous assignments.

= A balanced set of named cuts

For a yes-instance fix witness trees and give each its embedding with the middle frontier in order. Draw the trees on opposite sides of a strip and join the two copies of each letter across it. This planar graph has $4n-2$ vertices, maximum degree three, and one matching edge per letter. In a recursive component of this certificate, remove previously cut tree edges and omit symbolic hole leaves. The graph stays planar. Its vertex count is known from the task data. If a task has $u$ ordinary leaves and $h$ holes, its token tree has $u+h-1$ internal vertices. Its weight is therefore $2u+h-1$. Every valid task owns at least one vertex. If $u=0$, proper disjoint holes covering the span require $h>=2$. Cutting preserves total weight.

Let $N$ be the component weight. Lipton and Tarjan give a vertex set $S$ of size at most $sqrt(8N)$ whose removal leaves components of size at most $2N/3$ [1]. Add the mate of each ordinary leaf in $S$, and cut all remaining tree edges incident to this enlarged set. At most $6 abs(S)$ tree edges are cut. Each vertex in the enlarged set is isolated or in an isolated leaf pair. Outside it the components lie in components of the graph with $S$ deleted. For $N>=3$ even a leaf pair has weight at most $2N/3$. Contracting each surviving tree fragment to its task preserves connectivity and sums the weights exactly. In particular the balance test counts an isolated internal vertex even when its task owns no letters.

#pagebreak()
= Searching the cuts

Search all sequences of at most $6 ceil(sqrt(8N))$ legal cuts in order of side, outer start, decreasing length, then middle start. An ancestor precedes each descendant. Disjoint cuts can occur in either order, so every separator in a witness appears in this search. Early stopping when *any* balanced refinement is reached is valid along a witness prefix, since restricting that same witness solves all the children. Test components by their weights. Accept a guess precisely when every component accepts, and accept a call when some balanced guess succeeds. For $N<=6$ try all feasible injections of the ordinary letters and test the contracted orders. Each task has equally many free slots and letters, so an injection respecting both domains covers each task's slots. Lemmas 1 and 2 prove soundness. Restricting a true witness and using the separator at each step proves completeness by induction on $N$.

== Time and space

Keep $n$ fixed at the original input length and use $T(N)$ for the worst cost at weight *at most* $N$. A name consists of a side, two starts and one length, giving $O(n^3)$ choices. The algorithm can try every current task for each name, a further factor of at most $N$ per cut. Even scanning all tasks and addresses takes polynomial work per prefix. Computing cells, components, weights and the separability test on the ordered hole tokens also takes polynomial time. The latter pruning is sound because restriction to a subsequence preserves a round, by deleting leaves and suppressing unary nodes. Testing separability of a word can recursively take any prefix separated in rank from its suffix. If the word is separable both subwords are separable by restriction, and any such pair can be joined. There is at most one recursive split per visited node.

With $b=max(2,n)$ and an absolute constant $C$, the number of tested prefixes and the work per prefix are absorbed by $b^(C sqrt(N))$. Each balanced guess has at most $N$ children of positive weight. On yes- and no-instances alike,
$ T(N) <= b^(C sqrt(N)) (1 + N T(floor(2N/3))). $
The factor $N<=4n$ can be absorbed by increasing $C$. Along a path the sum of square roots is at most $sqrt(4n-2)/(1-sqrt(2/3))$. Taking logarithms gives $O(sqrt(n) log b)$ for the whole search, including failed guesses. The weight base case costs polynomial time in the original coordinates.

Stream candidate cuts and visit children one at a time. At a given weight, at most $O(sqrt(N))$ cut-enumeration frames are suspended on one path. Summing down the recursion gives $O(sqrt(n))$ such frames plus $O(log n)$ component calls. Each needs at most polynomial storage for interval endpoints, owner maps, components and loop state. Base-case assignments and the polynomial separability test also fit. A table of previously solved subproblems is unnecessary. The code returns a decision. To recover the word, keep the component assignments of the current successful guess and discard them on backtracking. Their disjoint domains total at most $n$ per guess.

Lean assigns a letter to each absolute slot. Each task inspects only its free slots, so components joined by shared slots can combine their assignments. On a witness, matching by slot is matching by letter. Lean checks restriction, grafting, gluing, the small solver and soundness of the recursive search. It bounds prefix visits and live search frames. Completeness assumes the balanced refinement proved in §3. The costs of individual operations have written proofs. Polynomial-time recognition remains open here.

= Factors with bounded-arity block rules

Fix $d>=2$. A rule $sigma$ of arity $r$, with $2<=r<=d$, takes consecutive nonempty blocks $B_1, dots, B_r$ and outputs them in the order $B_(sigma(1)), dots, B_(sigma(r))$. A round over a rule set is a tree with single letters at its leaves and an allowed rule at each internal node. The two factors may have different rule sets. For example, the first factor can use the binary rules $12,21$, while the second also permits $2413$, sending $A B C D$ to $B D A C$.

*Theorem (bounded arity).* For any two fixed such rule sets, membership in their product on $n$ letters is decidable deterministically in $2^(O(sqrt(n) log n))$ time and polynomial space. The hidden constant may depend on $d$.

*Proof.* Search from both exterior orders toward the middle, using the inverse of each second-factor rule on the target side. For example, the inverse of $2413$ is $3142$. Every subtree still occupies one interval in each frontier. Replacing a subtree with a hole preserves every rule at a retained node, and grafting it back preserves the node's child order. Thus Lemma 1 applies. Lemma 2 uses only the letter and slot partitions. On a true branch the two trees can still be drawn on opposite sides of their common middle frontier.

Give an ordinary leaf weight 1 and an internal node of arity $r$ weight $r-1$. For a task with $u$ ordinary letters and $h$ holes, its token tree has $u+h$ leaves. Counting child edges gives $sum_v (r_v-1)=u+h-1$ over its internal nodes. Omitting the symbolic leaves therefore gives task weight $2u+h-1$, computable from the spans. Initially the two trees have total weight $4n-2$. In a component of weight $N$, every vertex has positive integer weight, so there are at most $N$ vertices. The weighted separator theorem [1, Theorem 4] gives at most $sqrt(8N)$ vertices whose deletion leaves components of weight at most $(2N)/3$.

Add the leaf mates and cut incident tree edges as in §3. Each of these vertices has degree at most $d+1$. Hence $2(d+1) ceil(sqrt(8N))$ cuts suffice. An isolated internal vertex weighs at most $d-1$ and a matched leaf pair weighs two. Both satisfy the balance bound for $N>2d$. For $N<=2d$, enumerate position assignments and the finitely many allowed trees on each task's tokens. There are at most $N+1$ tokens per task. This also checks tasks consisting entirely of holes.

Keep the owner-cell test. Omit the separability test on the order of the holes, since four hole tokens at one node may exhibit an allowed $2413$ rule. The exact rule tests at the base cases and grafting enforce feasibility. The cut names, balance ratio and depth-first search of §4 now give the stated bounds. #h(1fr) $square$

*Corollary (constraints on the middle order).* Each letter may have a list of allowed absolute slots and an integer cost for each allowed placement. For costs of polynomial bit length the same bounds suffice to minimize total cost or report infeasibility. Enforce the lists in the base assignments and charge each letter once. At a balanced guess, component optima add by Lemma 2. Take the least sum over feasible guesses. A globally optimal witness has a balanced refinement, so the recursion attains its cost.

= A supplied first grouping

If the first tree is supplied, its clades (sets of descendant letters) give a different algorithm. Permit arbitrary orders of the children at binary and ternary nodes. All six orders at a ternary node have binary refinements. A word on any subset extends to a frontier of the tree iff the intersection with each clade is consecutive. Necessity follows from a tree frontier. For sufficiency, arrange the nonempty child blocks in their observed order, insert missing children arbitrarily, and recurse.

For each target interval store the attainable ordered pairs of endpoints of its middle words, requiring the restricted first grouping and a separable round from the target subword. At an adjacent split into sets $A,B$, a clade meeting both has contiguous pieces on both sides already. In the concatenation its pieces meet iff both join endpoints belong to that clade. Thus it suffices to filter join endpoints by the intersection of *all* crossing clades. For each exposed endpoint retain one qualifying partner. Any two retained partners can be joined, since the clade test only asks membership in that single intersection. Store the two exposed endpoints and a backpointer. Also store their reverse, using the two reversed child words. Singletons initialize the table and every nonsingleton second-round tree has such a root split, in one of the two orders. This proves both directions by interval length.

The clades are intervals in the first order. Target prefix counts for each clade identify which meet both children, so their intersection takes $O(n)$ time per split. Filtering pairs and taking the product of exposed endpoints costs $O(n^2)$ per split. The $O(n^3)$ splits give $O(n^5)$ time, and at most $O(n^4)$ endpoint records with constant-size backpointers suffice. Reading the pointers recovers a witness. These bounds assume a supplied grouping. Unrestricted recognition above enumerates separators of two unknown trees.

*Comparison with prior work.* Choosing the first factor determines the second, whose separability can be tested in polynomial time. There are $S_(n-1)$ choices for the first factor, where $S_k$ is the large Schröder number [2], with exponential growth constant $3+2 sqrt(2)$. Bonnet et al. [3] give a linear-time factorization for permutations avoiding a fixed pattern. Their factor bound depends on that pattern. Here the input is arbitrary and the question is whether two factors suffice.

*Finite checks.* For each of the 24 targets of length four, the whole-middle oracle enumerates all middle permutations, discarding either forbidden relative pattern 2413 or 3142 on either side. It tests whether each prescribed outer interval lands exactly on its prescribed middle span. For laminar guesses these tests suffice. Restricting a separable word inside a block gives a separable word, and keeping one representative per block gives a separable quotient. Grafting realizes every prescribed block. Across all 29 possible proper cuts per side, the oracle agrees with the search on 10,980 feasible and 9,204 infeasible guesses. A five-cut configuration with nesting and two hole-only roots agrees on four feasible and twenty infeasible targets. The reproduction guide includes a separate seeded recursion audit and checks for the supplied-grouping algorithm.

*AI contribution.* OpenAI Codex assisted with the proofs, formalization, implementations, computational checks and drafting.

*References.*

[1] R. J. Lipton and R. E. Tarjan, “A separator theorem for planar graphs,” SIAM Journal on Applied Mathematics 36 (1979), 177–189. #link("https://doi.org/10.1137/0136016")[doi:10.1137/0136016].

[2] J. West, #link("https://www.sciencedirect.com/science/article/pii/0012365X94000671")[Generating trees and the Catalan and Schröder numbers], Discrete Mathematics 146 (1995), 247–262.

[3] É. Bonnet, R. Bourneuf, C. Geniet and S. Thomassé, #link("https://arxiv.org/abs/2308.02981")[Factoring pattern-free permutations into separable ones], arXiv:2308.02981.
