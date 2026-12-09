module

public import Std

@[expose] public section

namespace LocalFlips

/-- One binary grouping of a nonempty word, with an optional swap at each join. -/
inductive OneRound {α : Type} : List α → List α → Prop where
  | leaf (x : α) : OneRound [x] [x]
  | keep : OneRound a b → OneRound c d → OneRound (a ++ c) (b ++ d)
  | swap : OneRound a b → OneRound c d → OneRound (a ++ c) (d ++ b)

theorem OneRound.perm (h : OneRound xs ys) : xs.Perm ys := by
  induction h with
  | leaf => exact .refl _
  | keep _ _ hl hr => exact hl.append hr
  | swap _ _ hl hr => exact (hl.append hr).trans List.perm_append_comm

theorem OneRound.symm (h : OneRound xs ys) : OneRound ys xs := by
  induction h with
  | leaf => exact .leaf _
  | keep _ _ hl hr => exact .keep hl hr
  | swap _ _ hl hr => exact .swap hr hl

theorem OneRound.positive (h : OneRound xs ys) : 0 < xs.length := by
  induction h <;> simp_all <;> omega

/-- A round on a possibly empty subword. The empty word can only produce itself. -/
def Restricted {α : Type} (xs ys : List α) : Prop :=
  (xs = [] ∧ ys = []) ∨ OneRound xs ys

theorem restricted_join {α : Type} {a b c d : List α} (l : Restricted a b)
    (r : Restricted c d) : Restricted (a ++ c) (b ++ d) ∧ Restricted (a ++ c) (d ++ b) := by
  rcases l with ⟨rfl, rfl⟩ | l
  · simpa using And.intro r r
  rcases r with ⟨rfl, rfl⟩ | r
  · simp only [List.append_nil, List.nil_append]
    exact ⟨Or.inr l, Or.inr l⟩
  exact ⟨Or.inr (.keep l r), Or.inr (.swap l r)⟩

def TwoRound {α : Type} (xs ys : List α) : Prop :=
  ∃ mid, OneRound xs mid ∧ OneRound mid ys

inductive Tree where
  | leaf (x : Nat)
  | join (swapped : Bool) (left right : Tree)

def Tree.source : Tree → List Nat
  | .leaf x => [x]
  | .join _ l r => l.source ++ r.source

def Tree.target : Tree → List Nat
  | .leaf x => [x]
  | .join false l r => l.target ++ r.target
  | .join true l r => r.target ++ l.target

theorem Tree.realizes (t : Tree) : OneRound t.source t.target := by
  induction t with
  | leaf x => exact .leaf x
  | join swapped l r hl hr =>
    cases swapped
    · exact .keep hl hr
    · exact .swap hl hr

def identityWord (n : Nat) : List Nat := (List.range n).map (· + 1)

end LocalFlips
