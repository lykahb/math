module

public import Std

@[expose] public section

namespace LocalFlips

/-- One binary grouping of a nonempty word, with an optional swap at each join. -/
inductive OneRound {α : Type} : List α → List α → Prop where
  | leaf (x : α) : OneRound [x] [x]
  | keep : OneRound a b → OneRound c d → OneRound (a ++ c) (b ++ d)
  | swap : OneRound a b → OneRound c d → OneRound (a ++ c) (d ++ b)

/-- Two successive separable factors. -/
def TwoRound {α : Type} (xs ys : List α) : Prop :=
  ∃ mid, OneRound xs mid ∧ OneRound mid ys

/-- Three successive separable factors. -/
def ThreeRound (xs ys : List α) : Prop :=
  ∃ a b, OneRound xs a ∧ OneRound a b ∧ OneRound b ys

/-- The word of labels from one through n in increasing order. -/
def identityWord (n : Nat) : List Nat := (List.range n).map (· + 1)

/-- A partition of the target into at most r increasing runs and of its inverse into at most c. -/
def HasRunBounds (r c : Nat) (xs ys : List Nat) : Prop :=
  ∃ rows : Fin r → List Nat, ∃ cols : Fin c → List Nat,
    xs = (List.finRange c).flatMap cols ∧ ys = (List.finRange r).flatMap rows ∧
    (∀ i, (rows i).Sublist xs) ∧ ∀ j, (cols j).Sublist ys

/-- Number of k-subsets of an n-set, by Pascal's recurrence. -/
def boxBinomial (n k : Nat) : Nat :=
  Nat.rec (fun j => Nat.rec 1 (fun _ _ => 0) j)
    (fun _ prev j => Nat.rec 1 (fun i _ => prev (i+1) + prev i) j) n k

/-- Exactly count the permutations of length n in a run box with factorization index three. -/
def boxCount (r c n count : Nat) : Prop :=
  ∃ words : List (List Nat), words.Nodup ∧ words.length = count ∧
    ∀ ys, ys ∈ words ↔ (identityWord n).Perm ys ∧ HasRunBounds r c (identityWord n) ys ∧
      ThreeRound (identityWord n) ys ∧ ¬ TwoRound (identityWord n) ys

/-- In the 3-by-8 and 4-by-5 boxes, the first nonzero counts occur at
lengths 22 and 18. The formulas hold at every positive length. -/
theorem run_box_counts (n : Nat) (hn : 0 < n) :
    boxCount 3 8 n (boxBinomial (n+1) 23) ∧ boxCount 4 5 n (boxBinomial (n+1) 19) := by
  sorry

/-- Delete the same labels in both words and rename the surviving labels consistently. -/
def Exhibits (xs ys a b : List Nat) : Prop :=
  ∃ pick : Nat → Option Nat, xs.filterMap pick = a ∧ ys.filterMap pick = b

/-- Multiply each label modulo n+1, in identity order. -/
def modularCore (n multiplier : Nat) := (identityWord n).map fun i => (multiplier * i) % (n + 1)

/-- Relative forbidden pattern in the 4-by-5 box. -/
def core18 : List Nat := modularCore 18 4

/-- Relative forbidden pattern in the 3-by-8 box. -/
def core22 : List Nat := modularCore 22 3

theorem three_eight_classification {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (ne : xs ≠ []) (box : HasRunBounds 3 8 xs ys) :
    ThreeRound xs ys ∧ (¬ TwoRound xs ys ↔ Exhibits xs ys (identityWord 22) core22) := by
  sorry

theorem four_five_classification {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (ne : xs ≠ []) (box : HasRunBounds 4 5 xs ys) :
    ThreeRound xs ys ∧ (¬ TwoRound xs ys ↔ Exhibits xs ys (identityWord 18) core18) := by
  sorry

end LocalFlips
