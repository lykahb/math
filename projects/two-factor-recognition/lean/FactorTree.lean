module

public import Std

@[expose] public section
namespace Recognition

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

theorem middle_perm (t : FactorTree α) : t.outer.Perm t.middle := by
  induction t with
  | leaf => exact .refl _
  | join s l r hl hr =>
    cases s
    · exact hl.append hr
    · exact (hl.append hr).trans List.perm_append_comm

/-- Reverse a round: a swapped join now reads its right subtree first. -/
def inverse : FactorTree α → FactorTree α
  | .leaf x => .leaf x
  | .join false l r => .join false l.inverse r.inverse
  | .join true l r => .join true r.inverse l.inverse

theorem inverse_frontiers (t : FactorTree α) : t.inverse.outer = t.middle ∧ t.inverse.middle = t.outer := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | join s l r hl hr => cases s <;> simp [inverse, outer, middle, hl, hr]

/-- Substitute in both frontiers using the very same tree at each token. -/
def graft (t : FactorTree α) (pieces : α → FactorTree β) : FactorTree β :=
  match t with
  | .leaf x => pieces x
  | .join s l r => .join s (l.graft pieces) (r.graft pieces)

theorem outer_graft (t : FactorTree α) (f : α → FactorTree β) :
    (t.graft f).outer = t.outer.flatMap (fun a => (f a).outer) := by
  induction t <;> simp_all [graft, outer]

theorem middle_graft (t : FactorTree α) (f : α → FactorTree β) :
    (t.graft f).middle = t.middle.flatMap (fun a => (f a).middle) := by
  induction t with
  | leaf => simp [graft, middle]
  | join s l r hl hr => cases s <;> simp [graft, middle, hl, hr]

/-- A cut is addressed in the input tree. Each frame stores the intact sibling
and the original swap bit, so it also identifies the hole in the output. -/
inductive Frame (α : Type) where
  | left (swap : Bool) (right : FactorTree α)
  | right (swap : Bool) (left : FactorTree α)
  deriving Repr

def Frame.fill (f : Frame α) (t : FactorTree α) : FactorTree α := match f with
  | .left s r => .join s t r
  | .right s l => .join s l t

def plug (frames : List (Frame α)) (t : FactorTree α) : FactorTree α :=
  frames.foldl (fun cur frame => frame.fill cur) t

/-- The first coordinate chooses a child in input order, independent of swaps. -/
def cut : FactorTree α → List Bool → Option (FactorTree α × List (Frame α))
  | t, [] => some (t, [])
  | .leaf _, _ :: _ => none
  | .join s l r, false :: path => (cut l path).map (fun (u, ctx) => (u, ctx ++ [.left s r]))
  | .join s l r, true :: path => (cut r path).map (fun (u, ctx) => (u, ctx ++ [.right s l]))

theorem cut_plug {t u : FactorTree α} {path ctx} (h : cut t path = some (u, ctx)) :
    plug ctx u = t := by
  induction t generalizing path u ctx with
  | leaf x =>
    cases path with
    | nil => cases h; rfl
    | cons => contradiction
  | join s l r hl hr =>
    cases path with
    | nil => cases h; rfl
    | cons d ds =>
      cases d <;> simp only [cut, Option.map_eq_some_iff] at h
      · obtain ⟨⟨v, rest⟩, eq, h⟩ := h
        cases h
        simpa [plug, List.foldl_append, Frame.fill] using congrArg (fun z => join s z r) (hl eq)
      · obtain ⟨⟨v, rest⟩, eq, h⟩ := h
        cases h
        simpa [plug, List.foldl_append, Frame.fill] using congrArg (fun z => join s l z) (hr eq)

/-- Reading either frontier of a cut context gives a prefix and suffix. In
particular the two positions of the hole depend only on the context. -/
def surrounds (readMiddle : Bool) : List (Frame α) → List α × List α
  | [] => ([], [])
  | f :: fs =>
    let (pre, post) := surrounds readMiddle fs
    let (swap, isRight, sibling) := match f with
      | .left s t => (s, false, t)
      | .right s t => (s, true, t)
    let word := if readMiddle then sibling.middle else sibling.outer
    if isRight ^^ (readMiddle && swap) then (pre ++ word, post) else (pre, word ++ post)

theorem frontiers_plug (ctx : List (Frame α)) (u : FactorTree α) :
    (plug ctx u).outer = (surrounds false ctx).1 ++ u.outer ++ (surrounds false ctx).2 ∧
    (plug ctx u).middle = (surrounds true ctx).1 ++ u.middle ++ (surrounds true ctx).2 := by
  induction ctx generalizing u with
  | nil => simp [plug, surrounds]
  | cons f fs ih =>
    change (plug fs (f.fill u)).outer = _ ∧ (plug fs (f.fill u)).middle = _
    rw [(ih (f.fill u)).1, (ih (f.fill u)).2]
    cases f with
    | left s t | right s t => cases s <;> simp [surrounds, Frame.fill, outer, middle, List.append_assoc]

theorem cut_length_le {t u : FactorTree α} {path ctx} (h : cut t path = some (u, ctx)) :
    u.outer.length ≤ t.outer.length := by
  have eq := (frontiers_plug ctx u).1
  rw [cut_plug h] at eq
  rw [eq]; simp; omega

/-- Replacing the detached witness changes exactly its two frontier intervals. -/
theorem substitute_at_cut {t u : FactorTree α} {path ctx} (h : cut t path = some (u, ctx))
    (v : FactorTree α) :
    ∃ a b c d : List α,
      t.outer = a ++ u.outer ++ b ∧ t.middle = c ++ u.middle ++ d ∧
      (plug ctx v).outer = a ++ v.outer ++ b ∧ (plug ctx v).middle = c ++ v.middle ++ d := by
  obtain ⟨ho, hm⟩ := frontiers_plug ctx u
  rw [cut_plug h] at ho hm
  exact ⟨_, _, _, _, ho, hm, frontiers_plug ctx v⟩

def mapLeaves (f : α → β) (t : FactorTree α) := t.graft (fun x => .leaf (f x))

@[simp] theorem outer_mapLeaves (f : α → β) (t : FactorTree α) :
    (t.mapLeaves f).outer = t.outer.map f := by
  simp only [mapLeaves, outer_graft, outer]
  induction t.outer with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp] theorem middle_mapLeaves (f : α → β) (t : FactorTree α) :
    (t.mapLeaves f).middle = t.middle.map f := by
  simp only [mapLeaves, middle_graft, middle]
  induction t.middle with
  | nil => rfl
  | cons x xs ih => simp [ih]

def Frame.mapLeaves (f : α → β) : Frame α → Frame β
  | .left s r => .left s (r.mapLeaves f)
  | .right s l => .right s (l.mapLeaves f)

theorem surrounds_map (f : α → β) (ctx : List (Frame α)) (which : Bool) :
    surrounds which (ctx.map (Frame.mapLeaves f)) =
      ((surrounds which ctx).1.map f, (surrounds which ctx).2.map f) := by
  induction ctx with
  | nil => rfl
  | cons frame ctx ih =>
    cases frame with
    | left s t | right s t => cases which <;> cases s <;> simp [surrounds, Frame.mapLeaves, ih]

end FactorTree
end Recognition
