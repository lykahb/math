module

public import Std

@[expose] public section

namespace Recognition

/-- A component returns inverse assignments on its own letters and absolute slots. -/
structure Matching (Letter Slot : Type) where
  place : Letter → Slot
  read : Slot → Letter
  read_place : ∀ x, read (place x) = x
  place_read : ∀ m, place (read m) = m

/-- Fix the owner components after a set of cuts. Each retained task constrains
the absolute positions of its letters jointly, in its fixed exterior order.
A global feasible middle order exists exactly when every component is feasible.
Lists can overlap between tasks, and the task predicates can encode both trees. -/
theorem component_feasibility {Letter Slot Component Task : Type}
    (owner : Letter → Component) (region : Slot → Component) (part : Task → Component)
    (letters : (t : Task) → List {x // owner x = part t})
    (accepts : Task → List Slot → Prop) :
    (∃ M : Matching Letter Slot,
      (∀ x, region (M.place x) = owner x) ∧
      ∀ t, accepts t ((letters t).map fun x => M.place x.val)) ↔
    (∀ c, ∃ M : Matching {x // owner x = c} {s // region s = c},
      ∀ t (h : part t = c), accepts t ((letters t).map fun x =>
        (M.place ⟨x.val, x.property.trans h⟩).val)) := by
  sorry

/-- The separator search recurrence, including the cost of a rejected guess and
up to N sequential child calls. For N ≤ 4^h the exponent is O(2^h), so taking
the smallest such h gives O(√N). The base b exceeds the initial weight. -/
theorem separator_time_bound (b C A : Nat) (hb : 2 ≤ b) (T : Nat → Nat)
    (positive : ∀ N, 0 < T N) (base : T 0 ≤ b^A)
    (step : ∀ N, 0 < N → N < b →
      T N ≤ b^(C*(N.sqrt+1)) * (1 + N*T (2*N/3)))
    (h N : Nat) (limit : N < b) (weight : N ≤ 4^h) :
    T N ≤ b^(A + (C+1)*(16*2^h)) := by
  sorry

/-- A leaf is a token. The Boolean at a join records whether its children exchange
places in the output order. Hole tokens may themselves stand for factor trees. -/
inductive FactorTree (α : Type) where
  | leaf (x : α)
  | join (swap : Bool) (left right : FactorTree α)
  deriving DecidableEq, Repr

namespace FactorTree

def outer : FactorTree α → List α
  | .leaf x => [x]
  | .join _ l r => l.outer ++ r.outer

def middle : FactorTree α → List α
  | .leaf x => [x]
  | .join false l r => l.middle ++ r.middle
  | .join true l r => r.middle ++ l.middle

end FactorTree

/-- Visit binary factor frontiers one at a time. A successful continuation ends
the search. Fuel bounds tree height, including the leaf level. -/
def visitFrontiers {α : Type} : Nat → List α → (List α → Bool) → Bool
  | 0, _, _ => false
  | k+1, xs, test =>
    let leaf := match xs with
      | [x] => test [x]
      | _ => false
    leaf || (List.range xs.length).any fun i =>
      visitFrontiers k (xs.take i) fun a =>
        visitFrontiers k (xs.drop i) fun b => test (a ++ b) || test (b ++ a)

/-- An atom denotes a letter on the outside or an absolute slot on the
inside. Hole numbers are local to a task and remain fixed by assignments. -/
inductive Token (α : Type) where
  | atom (x : α)
  | hole (i : Nat)
  deriving DecidableEq, Repr

namespace Token

def relabel (f : α → β) : Token α → Token β
  | .atom x => .atom (f x)
  | .hole i => .hole i

/-- Reserve number zero for the newly cut subtree. -/
def liftHole : Token α → Token α
  | .atom x => .atom x
  | .hole i => .hole (i+1)

end Token

structure CutTask (α : Type) where
  outside : List (Token α)
  inside : List (Token Nat)
  deriving Repr

namespace CutTask

def Realizes (t : CutTask α) (assign : Nat → α) : Prop :=
  ∃ tree : FactorTree (Token α), tree.outer = t.outside ∧
    tree.middle = t.inside.map (Token.relabel assign)

def slotIds (word : List (Token Nat)) : List Nat :=
  word.filterMap fun s => match s with | .atom i => some i | .hole _ => none

def slots (t : CutTask α) := slotIds t.inside

def root (word : List α) : CutTask α :=
  ⟨word.map Token.atom, (List.range word.length).map Token.atom⟩

/-- Two tasks reserve a fresh hole at possibly different frontier offsets.
Prefix, cut and suffix carry contracted tokens, including earlier holes. -/
def parent (a b : List (Token α)) (c d : List (Token Nat)) : CutTask α :=
  ⟨a.map Token.liftHole ++ .hole 0 :: b.map Token.liftHole,
   c.map Token.liftHole ++ .hole 0 :: d.map Token.liftHole⟩

/-- Global feasibility asks for one letter at each absolute position. No
assignment is requested for a symbolic hole. -/
def Feasible (tasks : List (CutTask α)) : Prop := ∃ f : Nat → α, ∀ t ∈ tasks, t.Realizes f

def weight (t : CutTask α) : Nat := t.slots.length + t.inside.length - 1

def totalWeight (tasks : List (CutTask α)) : Nat := (tasks.map weight).sum

/-- The list at a single level has polynomial length. The caller explores
nested cuts depth first. Positions and sizes refer to contracted token words. -/
def cuts (t : CutTask α) : List (CutTask α × CutTask α) :=
  (List.range t.outside.length).flatMap fun i =>
  (List.range t.inside.length).flatMap fun j =>
  (List.range (min (t.outside.length-i) (t.inside.length-j))).filterMap fun k =>
    let len := k+1
    let child := mk ((t.outside.drop i).take len) ((t.inside.drop j).take len)
    if len < t.outside.length && 0 < weight child then
      some (parent (t.outside.take i) ((t.outside.drop i).drop len)
        (t.inside.take j) ((t.inside.drop j).drop len), child)
    else none

def refinements : List (CutTask α) → List (List (CutTask α))
  | [] => []
  | t :: ts => (cuts t).map (fun (p,q) => p :: q :: ts) ++ (refinements ts).map (t :: ·)

def touches (t : CutTask α) (p : List (CutTask α)) : Bool :=
  p.any fun u => t.slots.any fun i => decide (i ∈ u.slots)

/-- Merge all old parts meeting the new task, retaining isolated hole-only tasks. -/
def components : List (CutTask α) → List (List (CutTask α))
  | [] => []
  | t :: ts =>
    let ps := components ts
    (t :: (ps.filter (touches t)).flatten) :: ps.filter (fun p => !touches t p)

/-- Assign only slots occurring in this call. Repeated occurrences are
harmless because each full assignment is tested against all retained tasks. -/
def visitSlots (alphabet : List α) : List Nat → (Nat → α) → ((Nat → α) → Bool) → Bool
  | [], f, test => test f
  | i :: is, f, test => alphabet.any fun x =>
    visitSlots alphabet is (fun j => if j = i then x else f j) test

def checkAt [DecidableEq α] (t : CutTask α) (f : Nat → α) : Bool :=
  visitFrontiers t.outside.length t.outside fun word => decide (word = t.inside.map (Token.relabel f))

def direct (tasks : List (CutTask (Fin (n+1)))) : Bool :=
  visitSlots (List.finRange (n+1)) (tasks.flatMap slots) (fun _ => 0)
    (fun f => tasks.all (checkAt · f))

inductive Within : Nat → List (CutTask α) → List (CutTask α) → Prop where
  | stop : Within k ts ts
  | step : mid ∈ refinements ts → Within k mid final → Within (k+1) ts final

/-- Whether an absolute slot has some candidate letter shared by all the
tasks using it. This inexpensive necessary condition detects conflicting
singleton cuts before descending further. -/
def possible (ts : List (CutTask (Fin (n+1)))) : Bool :=
  (ts.flatMap slots).all fun i => (List.finRange (n+1)).any fun x =>
    ts.all fun t => decide (i ∉ t.slots ∨ Token.atom x ∈ t.outside)

/-- A terminal prefix returns its decision immediately. Only undecided
prefixes generate another list of single-cut alternatives. -/
def scan (check : List (CutTask α) → Option Bool) : Nat → List (CutTask α) → Bool
  | 0, ts => (check ts).getD false
  | k+1, ts => match check ts with
    | some ans => ans
    | none => (refinements ts).any (scan check k)

def cutBudget (N : Nat) := 6*((8*N).sqrt+1)

def balanced (N : Nat) (parts : List (List (CutTask α))) : Bool :=
  parts.all fun p => decide (totalWeight p ≤ 2*N/3)

def search : Nat → List (CutTask (Fin (n+1))) → Bool
  | 0, _ => false
  | fuel+1, ts =>
    let N := totalWeight ts
    if N ≤ 6 then direct ts else
    scan (fun rs =>
      if possible rs then
        let parts := components rs
        if balanced N parts then some (parts.all (search fuel)) else none
      else some false) (cutBudget N) ts

/-- Subproblems reached after an enumerated balanced refinement of these
specific roots. This excludes arbitrary forests with unbounded slot multiplicity. -/
inductive Descendant (roots : List (CutTask α)) : List (CutTask α) → Prop where
  | root : Descendant roots roots
  | child : Descendant roots ts → Within (cutBudget (totalWeight ts)) ts rs →
      balanced (totalWeight ts) (components rs) = true → p ∈ components rs → Descendant roots p

/-- The geometric obligation: a feasible large descendant admits a sequence
of named cuts within the numerical budget, still feasible and balanced. -/
def HasSeparators (roots : List (CutTask α)) : Prop :=
  ∀ ts, Descendant roots ts → 6 < totalWeight ts → Feasible ts →
    ∃ rs, Within (cutBudget (totalWeight ts)) ts rs ∧
      balanced (totalWeight ts) (components rs) = true ∧ Feasible rs

def recognize (xs ys : List (Fin (n+1))) : Bool :=
  let roots := [root xs, root ys]
  search (totalWeight roots+1) roots

theorem recognize_sound (xs ys : List (Fin (n+1))) (len : xs.length = ys.length)
    (yes : recognize xs ys = true) : ∃ l r : FactorTree (Fin (n+1)),
      l.outer = xs ∧ r.outer = ys ∧ l.middle = r.middle := by
  sorry

/-- Membership in the product of two separable factors, in composition order.
The output of the first factor is the input of the second factor. -/
theorem recognize_two_factors (xs ys : List (Fin (n+1))) (len : xs.length = ys.length)
    (sep : HasSeparators [root xs, root ys]) :
    recognize xs ys = true ↔ ∃ l r : FactorTree (Fin (n+1)),
      l.outer = xs ∧ l.middle = r.outer ∧ r.middle = ys := by
  sorry

/-- Exhaustive cost of visiting the bounded cut prefixes. A rejected guess
is charged as well as an accepted one. Short-circuiting may skip a suffix. -/
def prefixWork (atPrefix : List (CutTask α) → Nat) : Nat → List (CutTask α) → Nat
  | 0, ts => atPrefix ts
  | k+1, ts => atPrefix ts + ((refinements ts).map (prefixWork atPrefix k)).sum

/-- Counts every prefix test and every call to the small solver in a traversal
which explores even the siblings skipped by Boolean short-circuiting. -/
def searchWork : Nat → List (CutTask α) → Nat
  | 0, _ => 1
  | fuel+1, ts =>
    let N := totalWeight ts
    if N ≤ 6 then 1 else
    prefixWork (fun rs =>
      let parts := components rs
      1 + if balanced N parts then (parts.map (searchWork fuel)).sum else 0) (cutBudget N) ts

def peak (xs : List α) (f : α → Nat) : Nat := xs.foldr (fun x acc => max (f x) acc) 0

/-- Count simultaneous control frames. A prefix has one suspended iterator.
Sequential siblings contribute their maximum stack height. -/
def prefixFrames (atPrefix : List (CutTask α) → Nat) : Nat → List (CutTask α) → Nat
  | 0, ts => 1 + atPrefix ts
  | k+1, ts => 1 + max (atPrefix ts) (peak (refinements ts) (prefixFrames atPrefix k))

def searchFrames : Nat → List (CutTask α) → Nat
  | 0, _ => 1
  | fuel+1, ts =>
    let N := totalWeight ts
    if N ≤ 6 then 1 else
    1 + prefixFrames (fun rs => let parts := components rs
      if balanced N parts then peak parts (searchFrames fuel) else 0) (cutBudget N) ts

/-- Top-level parameters with no recurrence hypothesis. Counts prefixes
and base-case invocations, and bounds the live cut and component frames. -/
theorem root_search_bounds (xs ys : List (Fin (n+1))) (lengths : xs.length = ys.length)
    (nonempty : 0 < xs.length) :
    let N := 4*xs.length-2
    let roots := [root xs, root ys]
    searchWork (N+1) roots ≤ (N+2)^(3872*(N.sqrt+1)) ∧
      searchFrames (N+1) roots ≤ (N+2)*(24*(N.sqrt+1)+2) := by
  sorry

end CutTask
end Recognition
