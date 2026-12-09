module

public import BoundaryCores
public import RunGrid

@[expose] public section

namespace LocalFlips

/-- Include the empty permutation when deleting whole cells. -/
def WeakTwo (xs ys : List α) : Prop := ∃ m, Restricted xs m ∧ Restricted m ys

private theorem unchanged (xs : List α) : Restricted xs xs := by
  induction xs with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons x xs ih => exact (restricted_join (Or.inr (.leaf x)) ih).1

private theorem replace_blocks {xs ys : List α} (h : Restricted xs ys) (f : α → List β) :
    Restricted (xs.flatMap f) (ys.flatMap f) := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, rfl⟩
  induction h with
  | leaf x => simpa using unchanged (f x)
  | keep _ _ l r => simpa using (restricted_join l r).1
  | swap _ _ l r => simpa using (restricted_join l r).2

theorem WeakTwo.replace {xs ys : List α} (h : WeakTwo xs ys) (f : α → List β) :
    WeakTwo (xs.flatMap f) (ys.flatMap f) := by
  obtain ⟨m, l, r⟩ := h
  exact ⟨_, replace_blocks l f, replace_blocks r f⟩

private theorem weak_of_two {xs ys : List α} (h : TwoRound xs ys) : WeakTwo xs ys := by
  obtain ⟨m, l, r⟩ := h
  exact ⟨m, Or.inr l, Or.inr r⟩

theorem weak_iff_two {xs ys : List α} (hne : xs ≠ []) : WeakTwo xs ys ↔ TwoRound xs ys := by
  refine ⟨?_, weak_of_two⟩
  rintro ⟨m, l, r⟩
  rcases l with ⟨he, _⟩ | l
  · exact False.elim (hne he)
  rcases r with ⟨he, _⟩ | r
  · have := l.symm.positive
    simp [he] at this
  exact ⟨_, l, r⟩

private theorem WeakTwo.frame {xs ys : List α} (h : WeakTwo xs ys) (a b : List α) :
    WeakTwo (a ++ xs ++ b) (a ++ ys ++ b) := by
  obtain ⟨m, l, r⟩ := h
  exact ⟨a ++ m ++ b, (restricted_join ((restricted_join (unchanged a) l).1) (unchanged b)).1,
    (restricted_join ((restricted_join (unchanged a) r).1) (unchanged b)).1⟩

inductive Cell where
  | first | inner (label : Nat) | last
  deriving DecidableEq, Repr, Inhabited

/-- Occurrences are distinct letters even when they come from the same cell. -/
def copies (weight : Cell → Nat) (cell : Cell) : List (Cell × Nat) :=
  match weight cell with
  | 0 => []
  | n + 1 => (cell, 0) :: (List.range n).map (fun j => (cell, j+1))

def filled (weight : Cell → Nat) (word : List Nat) : List (Cell × Nat) :=
  copies weight .first ++ word.flatMap (fun x => copies weight (.inner x)) ++ copies weight .last

private theorem omit_empty (x : Nat) (f : Nat → List α) (zero : f x = []) (w : List Nat) :
    (w.filter (· != x)).flatMap f = w.flatMap f := by
  induction w with
  | nil => rfl
  | cons a w ih => by_cases ha : a = x <;> simp [ha, zero, ih]

def representative : Cell × Nat → List Nat
  | (.inner x, 0) => [x]
  | _ => []

private theorem project_copies (wt : Cell → Nat) (cell : Cell) :
    (copies wt cell).flatMap representative =
      if wt cell = 0 then [] else representative (cell, 0) := by
  cases h : wt cell with
  | zero => simp [copies, h]
  | succ n =>
    have tail : ∀ js : List Nat, (js.map fun j => (cell, j+1)).flatMap representative = [] := by
      intro js
      induction js with
      | nil => rfl
      | cons j js ih => cases cell <;> simp [representative, ih]
    simp [copies, h, tail]

private theorem project_filled (wt : Cell → Nat) (w : List Nat)
    (positive : ∀ x ∈ w, wt (.inner x) ≠ 0) : (filled wt w).flatMap representative = w := by
  have inner : (w.flatMap (fun x => copies wt (.inner x))).flatMap representative = w := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      have hx := positive x (.head _)
      have ht := ih (fun y hy => positive y (.tail _ hy))
      simp [project_copies, hx, representative, ht]
  simp [filled, project_copies, inner, representative]

/-- Uniform support criterion for a minimal core with two optional endpoint cells. -/
theorem filled_excluded_iff {xs ys : List Nat} (hne : xs ≠ []) (perm : xs.Perm ys)
    (excluded : ¬ TwoRound xs ys) (deletions : AllDeletions xs ys) (wt : Cell → Nat) :
    (¬ WeakTwo (filled wt xs) (filled wt ys)) ↔ ∀ x ∈ xs, wt (.inner x) ≠ 0 := by
  constructor
  · intro hn x hx hz
    let f := fun y => copies wt (.inner y)
    have ez : f x = [] := by simp [f, copies, hz]
    have h := (weak_of_two (deletions x hx)).replace f
    rw [omit_empty x f ez xs, omit_empty x f ez ys] at h
    exact hn (h.frame _ _)
  · intro pos h
    have ht := h.replace representative
    rw [project_filled wt xs pos, project_filled wt ys (fun x hx => pos x (perm.mem_iff.mpr hx))] at ht
    exact excluded ((weak_iff_two hne).mp ht)

theorem boundary_three_eight (wt : Cell → Nat) :
    (¬ WeakTwo (filled wt (identityWord 22)) (filled wt core22)) ↔
      ∀ x ∈ identityWord 22, wt (.inner x) ≠ 0 :=
  filled_excluded_iff (by decide) (by decide +kernel) core22_excluded core22_deletions wt

theorem boundary_four_five (wt : Cell → Nat) :
    (¬ WeakTwo (filled wt (identityWord 18)) (filled wt core18)) ↔
      ∀ x ∈ identityWord 18, wt (.inner x) ≠ 0 :=
  filled_excluded_iff (by decide) (by decide +kernel) core18_excluded core18_deletions wt

def ThreeRound (xs ys : List α) : Prop :=
  ∃ a b, OneRound xs a ∧ OneRound a b ∧ OneRound b ys

private theorem filled_leg {xs ys : List Nat} (h : OneRound xs ys) (wt : Cell → Nat) :
    Restricted (filled wt xs) (filled wt ys) :=
  (restricted_join ((restricted_join (unchanged _) (replace_blocks (Or.inr h) _)).1)
    (unchanged _)).1

private theorem actual_leg {xs ys : List α} (h : Restricted xs ys) (hne : xs ≠ []) :
    OneRound xs ys ∧ ys ≠ [] := by
  rcases h with ⟨he, _⟩ | h
  · exact False.elim (hne he)
  · refine ⟨h, fun he => ?_⟩
    have := h.symm.positive
    simp [he] at this

theorem ThreeRound.filled {xs ys : List Nat} (h : ThreeRound xs ys) (wt : Cell → Nat)
    (hne : filled wt xs ≠ []) : ThreeRound (filled wt xs) (filled wt ys) := by
  obtain ⟨a,b,l,m,r⟩ := h
  obtain ⟨hl,ha⟩ := actual_leg (filled_leg l wt) hne
  obtain ⟨hm,hb⟩ := actual_leg (filled_leg m wt) ha
  exact ⟨_,_,hl,hm,(actual_leg (filled_leg r wt) hb).1⟩

theorem boundary_three_eight_exact (wt : Cell → Nat) (hne : filled wt (identityWord 22) ≠ []) :
    (ThreeRound (filled wt (identityWord 22)) (filled wt core22) ∧
      ¬ TwoRound (filled wt (identityWord 22)) (filled wt core22)) ↔
        ∀ x ∈ identityWord 22, wt (.inner x) ≠ 0 := by
  rw [← boundary_three_eight, weak_iff_two hne]
  exact ⟨And.right, fun h => ⟨ThreeRound.filled core22_three wt hne, h⟩⟩

theorem boundary_four_five_exact (wt : Cell → Nat) (hne : filled wt (identityWord 18) ≠ []) :
    (ThreeRound (filled wt (identityWord 18)) (filled wt core18) ∧
      ¬ TwoRound (filled wt (identityWord 18)) (filled wt core18)) ↔
        ∀ x ∈ identityWord 18, wt (.inner x) ≠ 0 := by
  rw [← boundary_four_five, weak_iff_two hne]
  exact ⟨And.right, fun h => ⟨ThreeRound.filled core18_three wt hne, h⟩⟩

/-- Translate the inner labels back into the rectangle's one-based numerical ranks. -/
def framedRanks (n : Nat) (w : List Nat) := [1] ++ w.map (· + 1) ++ [n + 2]

theorem boundary_rectangle_ranks :
    framedRanks 22 core22 = rectangle 3 8 ∧ framedRanks 18 core18 = rectangle 4 5 ∧
    framedRanks 22 (identityWord 22) = identityWord 24 ∧
    framedRanks 18 (identityWord 18) = identityWord 20 := by decide +kernel

#print axioms boundary_three_eight
#print axioms boundary_four_five

end LocalFlips
