module

public import Obstruction

@[expose] public section

/-! The twelve deletion witnesses for multiplication by five modulo thirteen. -/
namespace LocalFlips

/-- Reconstruct a proposed tree from two orders. Soundness only needs the
two endpoints of the returned tree to match the input. -/
def propose : Nat → List Nat → List Nat → Option Tree
  | 0, _, _ => none
  | fuel + 1, xs, ys =>
    match xs with
    | [] => none
    | [x] => if ys == [x] then some (.leaf x) else none
    | _ =>
      (List.range (xs.length - 1)).findSome? fun i =>
        let k := i + 1
        let left := xs.take k
        let right := xs.drop k
        [false, true].findSome? fun swapped => do
          let j := if swapped then right.length else k
          let front := ys.take j
          let back := ys.drop j
          let (a, b) := if swapped then (back, front) else (front, back)
          guard (left.all (fun z => a.contains z))
          return .join swapped (← propose fuel left a) (← propose fuel right b)
termination_by structural fuel _ _ => fuel

def checkLeg (xs ys : List Nat) : Bool :=
  match propose xs.length xs ys with
  | none => false
  | some t => t.source == xs && t.target == ys

theorem checkLeg_sound {xs ys : List Nat} (h : checkLeg xs ys = true) : OneRound xs ys := by
  unfold checkLeg at h
  split at h
  · contradiction
  · rename_i t _
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    rw [← beq_iff_eq.mp hs, ← beq_iff_eq.mp ht]
    exact t.realizes

-- The JSON lists deletions by position and standardizes the remaining labels.
-- These words are indexed by the removed value and use the original labels.
def deletionMiddles : List (List Nat) := [
  [2, 3, 4, 12, 6, 11, 9, 7, 8, 10, 5],
  [1, 3, 6, 11, 8, 7, 10, 9, 12, 4, 5],
  [1, 2, 4, 7, 12, 9, 10, 8, 11, 6, 5],
  [1, 2, 7, 9, 12, 10, 11, 8, 3, 6, 5],
  [1, 2, 4, 7, 12, 9, 10, 8, 11, 6, 3],
  [1, 2, 4, 12, 7, 5, 10, 9, 8, 11, 3],
  [1, 2, 4, 9, 12, 10, 11, 6, 5, 8, 3],
  [1, 2, 4, 7, 12, 9, 10, 11, 6, 5, 3],
  [1, 2, 4, 12, 7, 6, 5, 10, 8, 11, 3],
  [1, 2, 4, 12, 9, 7, 5, 6, 8, 11, 3],
  [1, 2, 10, 9, 12, 4, 7, 5, 6, 3, 8],
  [1, 2, 10, 4, 9, 7, 5, 6, 8, 3, 11]]

def witnessWorks (x : Nat) : Bool :=
  let mid := deletionMiddles[x - 1]?.getD []
  checkLeg ((identityWord 12).filter (· != x)) mid &&
    checkLeg mid (modThirteen.filter (· != x))

private theorem all_witnesses : (identityWord 12).all witnessWorks = true := by
  decide +kernel

theorem modThirteen_delete {x : Nat} (hx : x ∈ identityWord 12) :
    TwoRound ((identityWord 12).filter (· != x)) (modThirteen.filter (· != x)) := by
  have h := List.all_eq_true.mp all_witnesses _ hx
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨_, checkLeg_sound hl, checkLeg_sound hr⟩

theorem filter_after_deleting (p : Nat → Bool) (hx : p x = false) (w : List Nat) :
    (w.filter (· != x)).filter p = w.filter p := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases ha : a = x <;> simp [ha, hx]

/-- Every proper nonempty selection of the twelve labels is achievable. -/
theorem modThirteen_minimal :
    (¬ TwoRound (identityWord 12) modThirteen) ∧
    ∀ p : Nat → Bool, (identityWord 12).filter p ≠ [] →
      (∃ x ∈ identityWord 12, p x = false) →
      TwoRound ((identityWord 12).filter p) (modThirteen.filter p) := by
  refine ⟨modThirteen_excluded, ?_⟩
  intro p nonempty ⟨x, hx, hpx⟩
  have hdel := modThirteen_delete hx
  have h := hdel.filter_of_nonempty p (by simpa only [filter_after_deleting p hpx] using nonempty)
  simpa only [filter_after_deleting p hpx] using h

/-- Carry 12 immediately after 11 for two rounds, then move it to its final position. -/
theorem modThirteen_three_rounds :
    ∃ m, TwoRound (identityWord 12) m ∧ OneRound m modThirteen := by
  let first := [1, 2, 10, 4, 9, 7, 5, 6, 8, 3, 11, 12]
  let second := [5, 10, 2, 7, 4, 9, 1, 6, 11, 12, 3, 8]
  refine ⟨second, ⟨first, ?_, ?_⟩, ?_⟩ <;> apply checkLeg_sound <;> decide +kernel

#print axioms modThirteen_delete
#print axioms modThirteen_minimal
#print axioms modThirteen_three_rounds

end LocalFlips
