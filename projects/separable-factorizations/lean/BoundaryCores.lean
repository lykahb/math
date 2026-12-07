import LocalClauses
import Deletion

/-! Finite inputs for the relative-basis and counting theorems. -/
namespace LocalFlips

private def checkDeletions (xs ys : List Nat) (middles : List (List Nat)) : Bool :=
  xs.all fun x =>
    let m := middles[x - 1]?.getD []
    checkLeg (xs.filter (· != x)) m && checkLeg m (ys.filter (· != x))

def AllDeletions (xs ys : List Nat) : Prop :=
  ∀ x ∈ xs, TwoRound (xs.filter (· != x)) (ys.filter (· != x))

theorem checkDeletions_sound {xs ys : List Nat} {middles : List (List Nat)}
    (checked : checkDeletions xs ys middles = true) : AllDeletions xs ys := by
  intro x hx
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked x hx)
  exact ⟨_, checkLeg_sound hl, checkLeg_sound hr⟩

def modularCore (n multiplier : Nat) := (identityWord n).map fun i => (multiplier * i) % (n + 1)

def core18 : List Nat := modularCore 18 4
private def middles18 : List (List Nat) := [
  [2, 3, 18, 6, 14, 10, 11, 7, 8, 9, 13, 12, 5, 16, 17, 15, 4],
  [1, 3, 5, 18, 6, 10, 9, 17, 13, 14, 12, 16, 15, 11, 7, 8, 4],
  [1, 2, 5, 9, 17, 13, 12, 16, 15, 14, 10, 11, 18, 7, 6, 8, 4],
  [1, 3, 7, 5, 6, 2, 10, 9, 13, 17, 18, 14, 16, 15, 11, 12, 8],
  [1, 2, 9, 17, 13, 12, 16, 15, 14, 10, 11, 18, 3, 7, 6, 4, 8],
  [1, 5, 4, 8, 16, 12, 13, 9, 10, 11, 15, 14, 7, 3, 18, 17, 2],
  [1, 5, 4, 8, 16, 12, 11, 15, 14, 13, 9, 10, 6, 17, 2, 3, 18],
  [1, 2, 6, 5, 9, 17, 13, 12, 16, 15, 14, 10, 11, 7, 18, 3, 4],
  [1, 5, 4, 8, 16, 12, 11, 15, 13, 14, 10, 6, 7, 3, 18, 17, 2],
  [1, 2, 17, 18, 3, 14, 6, 5, 13, 9, 11, 7, 8, 12, 4, 16, 15],
  [1, 2, 6, 5, 17, 9, 13, 10, 12, 8, 16, 14, 15, 7, 18, 3, 4],
  [1, 4, 16, 8, 7, 15, 11, 10, 14, 13, 9, 5, 6, 17, 2, 3, 18],
  [1, 2, 5, 17, 9, 8, 16, 12, 11, 15, 14, 10, 6, 7, 18, 3, 4],
  [1, 5, 4, 8, 12, 16, 15, 13, 9, 11, 10, 6, 7, 3, 18, 17, 2],
  [1, 5, 4, 8, 16, 12, 11, 13, 9, 10, 14, 6, 7, 3, 18, 17, 2],
  [1, 2, 6, 5, 17, 13, 9, 8, 12, 10, 11, 7, 15, 14, 18, 3, 4],
  [1, 5, 9, 8, 16, 12, 11, 15, 13, 14, 10, 6, 7, 18, 3, 2, 4],
  [1, 2, 17, 13, 14, 3, 10, 11, 7, 6, 5, 9, 8, 4, 12, 16, 15]]
private def formula18 := include_str "certificates/core18.cnf"
private def trace18 := include_str "certificates/core18.lrat"
theorem core18_excluded : ¬ TwoRound (identityWord 18) core18 := by
  apply checkRefutation_sound (dimacs := formula18) (trace := trace18) (by decide)
  native_decide

theorem core18_deletions : AllDeletions (identityWord 18) core18 := by
  apply checkDeletions_sound (middles := middles18)
  decide +kernel

theorem core18_three : ∃ a b, OneRound (identityWord 18) a ∧ OneRound a b ∧ OneRound b core18 := by
  refine ⟨[1, 2, 17, 18, 13, 14, 3, 10, 11, 7, 6, 5, 9, 8, 4, 12, 16, 15], [4, 8, 12, 16, 1, 5, 9, 13, 17, 18, 2, 6, 10, 14, 3, 7, 11, 15], ?_, ?_, ?_⟩ <;> apply checkLeg_sound <;> decide +kernel

#print axioms core18_excluded
#print axioms core18_deletions

def core22 : List Nat := modularCore 22 3
private def middles22 : List (List Nat) := [
  [2, 22, 5, 4, 7, 10, 13, 12, 15, 21, 18, 19, 16, 17, 20, 14, 11, 8, 9, 6, 3],
  [1, 4, 7, 10, 9, 12, 15, 21, 18, 17, 20, 19, 16, 13, 14, 11, 8, 22, 5, 6, 3],
  [6, 7, 1, 4, 2, 5, 8, 11, 10, 13, 16, 22, 19, 18, 21, 20, 17, 14, 15, 12, 9],
  [1, 7, 10, 9, 12, 15, 21, 18, 17, 20, 19, 16, 13, 14, 11, 8, 22, 2, 5, 3, 6],
  [3, 6, 4, 7, 1, 2, 8, 11, 10, 13, 16, 22, 19, 18, 21, 20, 17, 14, 15, 12, 9],
  [1, 4, 7, 10, 9, 12, 15, 21, 18, 17, 20, 19, 16, 13, 14, 11, 8, 5, 22, 2, 3],
  [3, 4, 1, 2, 5, 8, 11, 10, 13, 16, 22, 19, 18, 21, 20, 17, 14, 15, 12, 9, 6],
  [1, 4, 7, 10, 9, 6, 12, 15, 21, 18, 17, 20, 19, 16, 13, 14, 11, 5, 22, 2, 3],
  [3, 4, 1, 2, 5, 8, 11, 10, 7, 13, 16, 22, 19, 18, 21, 20, 17, 14, 15, 12, 6],
  [1, 4, 7, 6, 9, 12, 15, 21, 18, 17, 20, 19, 16, 13, 14, 11, 8, 5, 22, 2, 3],
  [3, 4, 1, 2, 5, 8, 7, 10, 13, 16, 22, 19, 18, 21, 20, 17, 14, 15, 12, 9, 6],
  [1, 4, 7, 6, 9, 15, 21, 18, 17, 20, 19, 16, 10, 13, 11, 14, 8, 5, 22, 2, 3],
  [3, 4, 1, 2, 5, 8, 7, 10, 16, 22, 19, 18, 21, 20, 17, 11, 14, 12, 15, 9, 6],
  [1, 4, 7, 6, 9, 12, 15, 21, 18, 17, 20, 19, 16, 13, 10, 11, 8, 5, 22, 2, 3],
  [3, 4, 1, 2, 5, 8, 7, 10, 13, 16, 22, 19, 18, 21, 20, 17, 14, 11, 12, 9, 6],
  [1, 4, 7, 6, 9, 12, 21, 15, 18, 17, 14, 20, 19, 13, 10, 11, 8, 5, 22, 2, 3],
  [3, 4, 1, 2, 5, 8, 7, 10, 13, 22, 16, 19, 18, 15, 21, 20, 14, 11, 12, 9, 6],
  [1, 4, 7, 6, 9, 12, 21, 15, 14, 17, 20, 19, 16, 13, 10, 11, 8, 5, 22, 2, 3],
  [3, 4, 1, 2, 5, 8, 7, 10, 13, 22, 16, 15, 18, 21, 20, 17, 14, 11, 12, 9, 6],
  [1, 4, 7, 6, 9, 12, 21, 18, 15, 14, 17, 16, 13, 19, 10, 11, 8, 5, 22, 2, 3],
  [3, 4, 1, 2, 5, 8, 7, 10, 13, 22, 19, 16, 15, 18, 17, 14, 20, 11, 12, 9, 6],
  [1, 21, 4, 7, 6, 9, 12, 18, 15, 14, 17, 16, 13, 10, 11, 8, 5, 19, 2, 3, 20]]
private def formula22 := include_str "certificates/core22.cnf"
private def trace22 := include_str "certificates/core22.lrat"
theorem core22_excluded : ¬ TwoRound (identityWord 22) core22 := by
  apply checkRefutation_sound (dimacs := formula22) (trace := trace22) (by decide)
  native_decide

theorem core22_deletions : AllDeletions (identityWord 22) core22 := by
  apply checkDeletions_sound (middles := middles22)
  decide +kernel

theorem core22_three : ∃ a b, OneRound (identityWord 22) a ∧ OneRound a b ∧ OneRound b core22 := by
  refine ⟨[1, 21, 22, 4, 7, 6, 9, 12, 18, 15, 14, 17, 16, 13, 10, 11, 8, 5, 19, 2, 3, 20], [3, 6, 9, 12, 15, 18, 21, 22, 1, 4, 7, 10, 13, 16, 19, 2, 5, 8, 11, 14, 17, 20], ?_, ?_, ?_⟩ <;> apply checkLeg_sound <;> decide +kernel

#print axioms core22_excluded
#print axioms core22_deletions

def core20 : List Nat := [4, 9, 14, 19, 2, 5, 7, 10, 12, 15, 17, 20, 1, 3, 6, 8, 11, 13, 16, 18]
private def middles20 : List (List Nat) := [
  [2, 5, 7, 9, 14, 19, 16, 18, 17, 15, 10, 12, 11, 13, 8, 6, 20, 3, 4],
  [1, 3, 6, 5, 7, 10, 12, 14, 19, 20, 15, 17, 16, 18, 13, 11, 8, 9, 4],
  [1, 6, 8, 11, 10, 12, 20, 15, 17, 16, 18, 13, 14, 19, 9, 7, 2, 5, 4],
  [1, 3, 6, 5, 2, 7, 10, 12, 14, 19, 20, 15, 17, 16, 18, 13, 11, 8, 9],
  [4, 3, 6, 1, 2, 7, 10, 12, 14, 19, 20, 15, 17, 16, 18, 13, 11, 8, 9],
  [1, 3, 2, 5, 7, 10, 12, 14, 19, 20, 15, 17, 16, 18, 13, 11, 8, 9, 4],
  [1, 3, 2, 5, 10, 12, 14, 19, 20, 15, 17, 16, 18, 13, 11, 6, 8, 9, 4],
  [1, 3, 6, 11, 10, 12, 7, 9, 4, 5, 2, 14, 19, 20, 15, 17, 16, 18, 13],
  [1, 2, 5, 7, 10, 12, 14, 19, 20, 15, 17, 16, 18, 13, 11, 8, 6, 3, 4],
  [1, 3, 2, 5, 19, 20, 17, 15, 12, 7, 6, 8, 11, 9, 14, 13, 16, 18, 4],
  [1, 2, 5, 7, 10, 12, 9, 14, 19, 20, 15, 17, 16, 18, 13, 8, 6, 3, 4],
  [1, 2, 5, 7, 10, 9, 14, 19, 20, 15, 17, 16, 18, 11, 13, 8, 6, 3, 4],
  [1, 20, 2, 5, 7, 10, 9, 19, 14, 12, 15, 17, 16, 11, 18, 8, 6, 3, 4],
  [1, 2, 5, 7, 9, 19, 20, 10, 12, 15, 17, 16, 13, 11, 18, 8, 6, 3, 4],
  [1, 20, 3, 6, 8, 7, 5, 10, 17, 12, 11, 13, 16, 14, 9, 4, 2, 19, 18],
  [1, 20, 2, 5, 7, 9, 19, 14, 15, 17, 10, 12, 11, 13, 18, 8, 6, 3, 4],
  [1, 20, 2, 5, 7, 9, 19, 14, 15, 10, 12, 11, 13, 16, 18, 8, 6, 3, 4],
  [1, 17, 20, 19, 2, 5, 7, 9, 14, 15, 10, 12, 11, 13, 8, 6, 3, 4, 16],
  [1, 20, 17, 2, 5, 7, 9, 14, 15, 10, 12, 11, 13, 8, 6, 3, 4, 16, 18],
  [4, 9, 8, 11, 13, 16, 14, 15, 12, 10, 5, 7, 6, 3, 17, 1, 2, 19, 18]]
private def formula20 := include_str "certificates/core20.cnf"
private def trace20 := include_str "certificates/core20.lrat"
theorem core20_excluded : ¬ TwoRound (identityWord 20) core20 := by
  apply checkRefutation_sound (dimacs := formula20) (trace := trace20) (by decide)
  native_decide

theorem core20_deletions : AllDeletions (identityWord 20) core20 := by
  apply checkDeletions_sound (middles := middles20)
  decide +kernel

theorem core20_three : ∃ a b, OneRound (identityWord 20) a ∧ OneRound a b ∧ OneRound b core20 := by
  refine ⟨[4, 9, 8, 11, 13, 16, 14, 15, 12, 10, 5, 7, 6, 3, 17, 1, 2, 19, 20, 18], [4, 9, 14, 19, 20, 2, 5, 7, 10, 12, 15, 17, 1, 3, 6, 8, 11, 13, 16, 18], ?_, ?_, ?_⟩ <;> apply checkLeg_sound <;> decide +kernel

#print axioms core20_excluded
#print axioms core20_deletions

end LocalFlips
