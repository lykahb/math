module

public import ComponentGluing

@[expose] public section

namespace Recognition

/-- The separator search recurrence, including the cost of a rejected guess and
up to N sequential child calls. For N ≤ 4^h the exponent is O(2^h), so taking
the smallest such h gives O(√N). The base b exceeds the initial weight. -/
theorem separator_time_bound (b C A : Nat) (hb : 2 ≤ b) (T : Nat → Nat)
    (positive : ∀ N, 0 < T N) (base : T 0 ≤ b^A)
    (step : ∀ N, 0 < N → N < b →
      T N ≤ b^(C*(N.sqrt+1)) * (1 + N*T (2*N/3)))
    (h N : Nat) (limit : N < b) (weight : N ≤ 4^h) :
    T N ≤ b^(A + (C+1)*(16*2^h)) := by
  let shrink := fun n : Nat => 2*n/3
  have one (n r : Nat) (small : n < b) (sq : n ≤ r*r) :
      T n ≤ b^((C+1)*(r+1)) * T (shrink n) := by
    have root : n.sqrt ≤ r := by
      apply Classical.byContradiction
      intro bad
      have := Nat.mul_self_lt_mul_self (show r < n.sqrt by omega)
      have := Nat.sqrt_le n
      omega
    cases n with
    | zero =>
      change T 0 ≤ _ * T 0
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    | succ n =>
      have p := positive (shrink (n+1))
      have child : 1 + (n+1)*T (shrink (n+1)) ≤ b*T (shrink (n+1)) := calc
        _ ≤ (n+2)*T (shrink (n+1)) := by rw [Nat.succ_mul (n+1)]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      have e : C*((n+1).sqrt+1)+1 ≤ (C+1)*(r+1) := by
        have hmul : C*((n+1).sqrt+1) ≤ C*(r+1) := Nat.mul_le_mul_left C (Nat.succ_le_succ root)
        rw [Nat.succ_mul]; omega
      calc
        _ ≤ _ := step (n+1) (by omega) small
        _ ≤ b^(C*((n+1).sqrt+1)) * (b*T (shrink (n+1))) := Nat.mul_le_mul_left _ child
        _ = b^(C*((n+1).sqrt+1)+1) * T (shrink (n+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) e)
  let descend : Nat → Nat → Nat := Nat.rec id (fun _ next n => next (shrink n))
  have repeatStep (k r n : Nat) (small : n < b) (sq : n ≤ r*r) :
      T n ≤ b^(k*((C+1)*(r+1))) * T (descend k n) := by
    induction k generalizing n with
    | zero => simp only [Nat.zero_mul, Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
    | succ k ih =>
      have sub : shrink n ≤ n := by dsimp [shrink]; omega
      calc
        T n ≤ _ := one n r small sq
        _ ≤ _ := Nat.mul_le_mul_left _ (ih _ (by omega) (by omega))
        _ = _ := by simp [descend, Nat.succ_mul, Nat.pow_add, Nat.mul_assoc,
                          Nat.mul_comm]
  induction h generalizing N with
  | zero =>
    have hn : N = 0 ∨ N = 1 := by simp at weight; omega
    have smallTime : T N ≤ b^((C+1)*2) * T 0 := by
      rcases hn with rfl | rfl
      · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      · exact one 1 1 limit (by decide)
    calc
      _ ≤ _ := smallTime
      _ ≤ _ := Nat.mul_le_mul_left _ base
      _ = b^((C+1)*2+A) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by simp; omega)
  | succ h ih =>
    let r := 2^h
    have rr : r*r = 4^h := by
      rw [← Nat.mul_pow]
    have sq : N ≤ (2*r)*(2*r) := by
      have eq : (2*r)*(2*r) = 4*(r*r) := by
        rw [Nat.mul_mul_mul_comm]
      rw [eq, rr]; simpa [Nat.pow_succ, Nat.mul_comm] using weight
    have small : descend 4 N ≤ 4^h := by
      change 2*(2*(2*(2*N/3)/3)/3)/3 ≤ 4^h
      rw [Nat.pow_succ] at weight
      omega
    have less : descend 4 N < b := by
      change 2*(2*(2*(2*N/3)/3)/3)/3 < b
      omega
    have rpos : 0 < r := Nat.two_pow_pos _
    have exponent : 4*((C+1)*(2*r+1)) + (A + (C+1)*(16*r)) ≤
        A + (C+1)*(16*(r*2)) := by
      have budget : 4*(2*r+1)+16*r ≤ 16*(r*2) := by omega
      have v := Nat.mul_le_mul_left (C+1) budget
      rw [Nat.mul_add, Nat.mul_left_comm (C+1) 4] at v
      omega
    calc
      _ ≤ _ := repeatStep 4 (2*r) N limit sq
      _ ≤ _ := Nat.mul_le_mul_left _ (ih _ less small)
      _ = _ := (Nat.pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by simpa [r, Nat.pow_succ] using exponent)

end Recognition
