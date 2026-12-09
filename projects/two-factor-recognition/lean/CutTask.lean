module

public import FrontierSearch

@[expose] public section
namespace Recognition
open FactorTree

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

@[simp] theorem relabel_lift (v : Token α) (f : α → β) :
    relabel f v.liftHole = (relabel f v).liftHole := by cases v <;> rfl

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

theorem realizes_congr (t : CutTask α) {f g : Nat → α} (agree : ∀ i ∈ t.slots, f i = g i) :
    t.Realizes f ↔ t.Realizes g := by
  have same : t.inside.map (Token.relabel f) = t.inside.map (Token.relabel g) := by
    apply List.map_congr_left
    intro v hv
    cases v with
    | hole => rfl
    | atom i => exact congrArg Token.atom (agree i (List.mem_filterMap.mpr ⟨.atom i, hv, rfl⟩))
  simp only [Realizes, same]

def root (word : List α) : CutTask α :=
  ⟨word.map Token.atom, (List.range word.length).map Token.atom⟩

/-- Two tasks reserve a fresh hole at possibly different frontier offsets.
Prefix, cut and suffix carry contracted tokens, including earlier holes. -/
def parent (a b : List (Token α)) (c d : List (Token Nat)) : CutTask α :=
  ⟨a.map Token.liftHole ++ .hole 0 :: b.map Token.liftHole,
   c.map Token.liftHole ++ .hole 0 :: d.map Token.liftHole⟩

private def expand (piece : FactorTree (Token α)) : Token α → FactorTree (Token α)
  | .hole 0 => piece
  | .hole (i+1) => .leaf (.hole i)
  | .atom x => .leaf (.atom x)

private theorem undo_lift (piece : FactorTree (Token α)) (xs : List (Token α)) :
    (xs.map Token.liftHole).flatMap (fun x => (expand piece x).outer) = xs ∧
    (xs.map Token.liftHole).flatMap (fun x => (expand piece x).middle) = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, ih.1, ih.2]
    cases x <;> exact ⟨rfl, rfl⟩

private theorem map_lift (xs : List (Token Nat)) (f : Nat → α) :
    (xs.map Token.liftHole).map (Token.relabel f) = (xs.map (Token.relabel f)).map Token.liftHole := by
  simp [List.map_map, Function.comp_def]

/-- Substituting a detached solution recovers the two prescribed intervals,
even when either part contains older holes. -/
theorem paste {a b x : List (Token α)} {c d y : List (Token Nat)} {f : Nat → α}
    (around : (parent a b c d).Realizes f) (within : (CutTask.mk x y).Realizes f) :
    (CutTask.mk (a ++ x ++ b) (c ++ y ++ d)).Realizes f := by
  obtain ⟨s, so, sm⟩ := around
  obtain ⟨t, to', tm⟩ := within
  refine ⟨s.graft (expand t), ?_, ?_⟩
  · simp only [outer_graft, so, parent, List.flatMap_append, List.flatMap_cons,
      (undo_lift t _).1, List.append_assoc]
    change a ++ (t.outer ++ b) = a ++ (x ++ b)
    rw [to']
  · simp only [middle_graft, sm, parent, List.map_append, List.map_cons, map_lift,
      List.flatMap_append, List.flatMap_cons, (undo_lift t _).2, List.append_assoc]
    change _ ++ (t.middle ++ _) = _
    rw [tm]

/-- A named cut needs a witness which actually contains it. The outer
interval determines the cut address in the exterior word, and the corresponding
middle interval consists of the absolute slots at the same positions in the
middle frontier. The returned parent stops at a single fresh hole. -/
theorem restrict_cut {t : CutTask α} {f : Nat → α} {w u : FactorTree (Token α)} {ctx path}
    (outside : w.outer = t.outside) (inside : w.middle = t.inside.map (Token.relabel f))
    (atCut : cut w path = some (u, ctx)) :
    ∃ a x b c y d,
      t.outside = a ++ x ++ b ∧ t.inside = c ++ y ++ d ∧
      x = u.outer ∧ y.map (Token.relabel f) = u.middle ∧ x.length = y.length ∧
      (parent a b c d).Realizes f ∧ (CutTask.mk x y).Realizes f := by
  let lo := surrounds false ctx
  let mid := surrounds true ctx
  let c := t.inside.take mid.1.length
  let rest := t.inside.drop mid.1.length
  let y := rest.take u.middle.length
  let d := rest.drop u.middle.length
  obtain ⟨ho, hm⟩ := frontiers_plug ctx u
  rw [cut_plug atCut, outside] at ho
  rw [cut_plug atCut, inside] at hm
  change t.inside.map _ = mid.1 ++ u.middle ++ mid.2 at hm
  have first : c.map (Token.relabel f) = mid.1 := by
    simp only [c, List.map_take, hm, List.append_assoc, List.take_left]
  have tailEq : rest.map (Token.relabel f) = u.middle ++ mid.2 := by
    simp only [rest, List.map_drop, hm, List.append_assoc, List.drop_left]
  have coreEq : y.map (Token.relabel f) = u.middle := by
    simp only [y, List.map_take, tailEq, List.take_left]
  have last : d.map (Token.relabel f) = mid.2 := by simp only [d, List.map_drop, tailEq, List.drop_left]
  refine ⟨lo.1, u.outer, lo.2, c, y, d, ho, ?_, rfl, coreEq, ?_, ?_, u, rfl, coreEq.symm⟩
  · rw [List.append_assoc, show y ++ d = rest from List.take_append_drop ..]; exact (List.take_append_drop ..).symm
  · simpa using (u.middle_perm.length_eq.trans (congrArg List.length coreEq.symm))
  · let frames := ctx.map (Frame.mapLeaves Token.liftHole)
    let hole := FactorTree.leaf (Token.hole (α := α) 0)
    obtain ⟨hout, hmid⟩ := frontiers_plug frames hole
    refine ⟨plug frames hole, ?_, ?_⟩
    · simpa [frames, surrounds_map, hole, outer, parent, lo, List.append_assoc] using hout
    · rw [hmid]
      simp only [frames, surrounds_map, hole, middle, parent, List.map_append, List.map_cons,
        map_lift, Token.relabel, first, last, List.append_assoc, List.cons_append, List.nil_append]
      rfl

/-- Global feasibility asks for one letter at each absolute position. No
assignment is requested for a symbolic hole. -/
def Feasible (tasks : List (CutTask α)) : Prop := ∃ f : Nat → α, ∀ t ∈ tasks, t.Realizes f

/-- A partition by free *slots* suffices for gluing: a fixed task can inspect
only the values of those variables. Each task, including one with no free
slots, is still checked. -/
theorem independent_parts [Inhabited α] (parts : List (List (CutTask α)))
    (disjoint : ∀ p ∈ parts, ∀ q ∈ parts, ∀ t ∈ p, ∀ u ∈ q,
      ∀ i ∈ t.slots, i ∈ u.slots → p = q) :
    Feasible parts.flatten ↔ ∀ p ∈ parts, Feasible p := by
  classical
  constructor
  · rintro ⟨f, hf⟩ p hp
    exact ⟨f, fun t ht => hf t (List.mem_flatten.mpr ⟨p, hp, ht⟩)⟩
  · intro feasible
    let uses := fun (p : List (CutTask α)) (i : Nat) => ∃ t ∈ p, i ∈ t.slots
    let owner := fun i => ∃ p ∈ parts, uses p i
    let f := fun i => if h : owner i then
      (feasible h.choose h.choose_spec.1).choose i else default
    refine ⟨f, fun t ht => ?_⟩
    obtain ⟨p, hp, ht⟩ := List.mem_flatten.mp ht
    apply (realizes_congr t (f := (feasible p hp).choose) (g := f) _).mp
    · exact (feasible p hp).choose_spec t ht
    · intro i hi
      have h : owner i := ⟨p, hp, t, ht, hi⟩
      obtain ⟨u, hu, hslot⟩ := h.choose_spec.2
      have same := disjoint _ h.choose_spec.1 _ hp _ hu _ ht _ hslot hi
      simp only [f, dite_eq_left h]
      cases same
      rfl

/-- At the root the slot formulation asks exactly for a common middle word. -/
theorem root_correct [Inhabited α] [DecidableEq α] (xs ys : List α) (lengths : xs.length = ys.length) :
    Feasible [root xs, root ys] ↔ commonMiddle xs ys = true := by
  rw [commonMiddle_correct]
  let strip : Token α → α := fun v => match v with | .atom x => x | .hole _ => default
  constructor
  · rintro ⟨f, valid⟩
    obtain ⟨l, hl, ml⟩ := valid (root xs) (by simp)
    obtain ⟨r, hr, mr⟩ := valid (root ys) (by simp)
    refine ⟨l.mapLeaves strip, r.mapLeaves strip, ?_, ?_, ?_⟩
    · simp [hl, root, strip, List.map_map, Function.comp_def]
    · simp [hr, root, strip, List.map_map, Function.comp_def]
    · simp [ml, mr, root, lengths]
  · rintro ⟨l, r, hl, hr, same⟩
    let w := l.middle
    let f := fun i => if h : i < w.length then w[i] else default
    have read : (List.range w.length).map f = w := by
      apply List.ext_getElem (by simp)
      intro i _ bound
      simp [f, bound]
    have leftLen : xs.length = w.length := hl ▸ l.middle_perm.length_eq
    have rightLen : ys.length = w.length := lengths ▸ leftLen
    have witness (t : FactorTree α) (word : List α) (ho : t.outer = word)
        (hm : t.middle = w) (hlen : word.length = w.length) : (root word).Realizes f := by
      refine ⟨t.mapLeaves Token.atom, by simp [ho, root], ?_⟩
      simp only [middle_mapLeaves, hm, root, hlen, List.map_map]
      change w.map Token.atom = (List.range w.length).map (Token.atom ∘ f)
      rw [← List.map_map, read]
    exact ⟨f, by
      intro t member
      rcases List.mem_cons.mp member with rfl | member
      · exact witness l _ hl rfl leftLen
      · obtain rfl := List.mem_singleton.mp member
        exact witness r _ hr same.symm rightLen⟩

end CutTask
end Recognition
