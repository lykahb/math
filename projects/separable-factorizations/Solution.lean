module

public import PaperTheorems

@[expose] public section

namespace LocalFlips

/-- Number of k-subsets of an n-set, by Pascal's recurrence. -/
def boxBinomial (n k : Nat) : Nat :=
  Nat.rec (fun j => Nat.rec 1 (fun _ _ => 0) j)
    (fun _ prev j => Nat.rec 1 (fun i _ => prev (i+1) + prev i) j) n k

/-- Exactly count the permutations of length n in a run box with factorization index three. -/
def boxCount (r c n count : Nat) : Prop :=
  ∃ words : List (List Nat), words.Nodup ∧ words.length = count ∧
    ∀ ys, ys ∈ words ↔ (identityWord n).Perm ys ∧ HasRunBounds r c (identityWord n) ys ∧
      ThreeRound (identityWord n) ys ∧ ¬ TwoRound (identityWord n) ys

private theorem boxBinomial_eq (n k : Nat) : boxBinomial n k = binomial n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change boxBinomial n (k+1) + boxBinomial n k = binomial n (k+1) + binomial n k
      rw [ih, ih]

/-- In the 3-by-8 and 4-by-5 boxes, the first nonzero counts occur at
lengths 22 and 18. The formulas hold at every positive length. -/
theorem run_box_counts (n : Nat) (hn : 0 < n) :
    boxCount 3 8 n (boxBinomial (n+1) 23) ∧ boxCount 4 5 n (boxBinomial (n+1) 19) := by
  simp only [boxBinomial_eq]
  exact ⟨⟨_, enumerate_three_eight n hn⟩, ⟨_, enumerate_four_five n hn⟩⟩

#print axioms run_box_counts

end LocalFlips
