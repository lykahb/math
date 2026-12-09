module

public import Round

@[expose] public section

namespace LocalFlips

/-- Send selected letters to the front in order and the others to the back in reverse. -/
def gather (p : α → Bool) (xs : List α) : List α :=
  xs.filter p ++ (xs.filter (fun x => !(p x))).reverse

private theorem gather_round {α : Type} (p : α → Bool) (xs : List α) :
    Restricted xs (gather p xs) := by
  induction xs with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    have s := restricted_join (Or.inr (.leaf x) : Restricted [x] [x]) ih
    cases hx : p x with
    | true => simpa [gather, hx] using s.1
    | false => simpa [gather, hx, List.append_assoc] using s.2

private theorem keep_or_reverse (xs : List α) : Restricted xs xs ∧ Restricted xs xs.reverse := by
  induction xs with
  | nil => exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    have leaf : Restricted [x] [x] := Or.inr (.leaf x)
    exact ⟨(restricted_join leaf ih.1).1, by simpa using (restricted_join leaf ih.2).2⟩

private theorem from_nonempty {xs ys : List α} (h : Restricted xs ys) (hne : xs ≠ []) :
    OneRound xs ys ∧ ys ≠ [] := by
  rcases h with ⟨h, _⟩ | h
  · exact False.elim (hne h)
  refine ⟨h, ?_⟩
  intro he
  exact hne (List.length_eq_zero_iff.mp (by simpa only [he, List.length_nil] using h.perm.length_eq))

/-- In three rounds any nonempty word can be gathered stably into four ordered
groups. The two Boolean keys specify the group of each letter. Empty groups are allowed. -/
theorem four_groups_three_rounds {α : Type} (xs : List α) (hx : xs ≠ []) (p q : α → Bool) :
    let l := xs.filter p
    let r := xs.filter (fun x => !(p x))
    let target := (l.filter q ++ l.filter (fun x => !(q x))) ++
      (r.filter q ++ r.filter (fun x => !(q x)))
    ∃ first second, OneRound xs first ∧ OneRound first second ∧ OneRound second target := by
  let l := xs.filter p
  let r := xs.filter (fun x => !(p x))
  let a := l.filter q
  let b := l.filter (fun x => !(q x))
  let c := r.filter q
  let d := r.filter (fun x => !(q x))
  have s₁ : Restricted xs (l ++ r.reverse) := gather_round p xs
  have s₂ : Restricted (l ++ r.reverse) ((a ++ b.reverse) ++ (c.reverse ++ d)) := by
    simpa [a, b, c, d, gather, List.filter_reverse] using
      (restricted_join (gather_round q l) (gather_round q r.reverse)).1
  have s₃ : Restricted ((a ++ b.reverse) ++ (c.reverse ++ d)) ((a ++ b) ++ (c ++ d)) := by
    simpa using (restricted_join ((restricted_join (keep_or_reverse a).1 (keep_or_reverse b.reverse).2).1)
      ((restricted_join (keep_or_reverse c.reverse).2 (keep_or_reverse d).1).1)).1
  obtain ⟨h₁, hfirst⟩ := from_nonempty s₁ hx
  obtain ⟨h₂, hsecond⟩ := from_nonempty s₂ hfirst
  exact ⟨_, _, h₁, h₂, (from_nonempty s₃ hsecond).1⟩

#print axioms four_groups_three_rounds

end LocalFlips
