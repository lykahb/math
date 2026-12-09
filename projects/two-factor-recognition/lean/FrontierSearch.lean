module

public import FactorTree

@[expose] public section
namespace Recognition
open FactorTree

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

private theorem leaf_test {xs : List α} {p : List α → Bool} :
    (match xs with | [x] => p [x] | _ => false) = true ↔
      ∃ x, xs = [x] ∧ p [x] = true := by
  cases xs with
  | nil => simp
  | cons x xs => cases xs <;> simp

theorem visit_sound (k : Nat) (xs : List α) (p : List α → Bool)
    (h : visitFrontiers k xs p = true) :
    ∃ t : FactorTree α, t.outer = xs ∧ p t.middle = true := by
  induction k generalizing xs p with
  | zero => contradiction
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨x, rfl, hit⟩ := leaf_test.mp h
      exact ⟨.leaf x, rfl, hit⟩
    · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
      obtain ⟨l, hl, hr⟩ := ih _ _ hi
      obtain ⟨r, hr, hit⟩ := ih _ _ hr
      have ho : l.outer ++ r.outer = xs := by rw [hl, hr, List.take_append_drop]
      rcases Bool.or_eq_true_iff.mp hit with hit | hit
      · exact ⟨.join false l r, ho, hit⟩
      · exact ⟨.join true l r, ho, hit⟩

theorem outer_length_pos (t : FactorTree α) : 0 < t.outer.length := by
  induction t with
  | leaf => simp [outer]
  | join _ l r hl hr => simp [outer]; omega

theorem visit_complete (t : FactorTree α) (k : Nat) (enough : t.outer.length ≤ k)
    (p : List α → Bool) (hit : p t.middle = true) : visitFrontiers k t.outer p = true := by
  induction t generalizing k p with
  | leaf x =>
    cases k with
    | zero => simp [outer] at enough
    | succ k => exact Bool.or_eq_true_iff.mpr (.inl hit)
  | join s l r il ir =>
    have lp := outer_length_pos l
    have rp := outer_length_pos r
    simp only [outer, List.length_append] at enough ⊢
    cases k with
    | zero => omega
    | succ k =>
      apply Bool.or_eq_true_iff.mpr ∘ Or.inr
      apply List.any_eq_true.mpr
      refine ⟨l.outer.length, List.mem_range.mpr (by simp; omega), ?_⟩
      simp only [List.take_left, List.drop_left]
      apply il k (by omega)
      apply ir k (by omega)
      cases s
      · exact Bool.or_eq_true_iff.mpr (.inl hit)
      · exact Bool.or_eq_true_iff.mpr (.inr hit)

/-- Direct decision procedure, also suitable for the constant-weight base
cases of the separator algorithm. The empty word has no binary factor tree. -/
def commonMiddle [DecidableEq α] (xs ys : List α) : Bool :=
  visitFrontiers xs.length xs fun a => visitFrontiers ys.length ys fun b => decide (a = b)

theorem commonMiddle_correct [DecidableEq α] (xs ys : List α) :
    commonMiddle xs ys = true ↔ ∃ l r : FactorTree α,
      l.outer = xs ∧ r.outer = ys ∧ l.middle = r.middle := by
  constructor
  · intro h
    obtain ⟨l, hl, hr⟩ := visit_sound _ _ _ h
    obtain ⟨r, hr, eq⟩ := visit_sound _ _ _ hr
    exact ⟨l, r, hl, hr, of_decide_eq_true eq⟩
  · rintro ⟨l, r, rfl, rfl, eq⟩
    apply visit_complete l _ (Nat.le_refl _)
    exact visit_complete r _ (Nat.le_refl _) _ (decide_eq_true eq)

end Recognition
