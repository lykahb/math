module

public import Std

@[expose] public section

namespace SharedUnknot

/-- Pascal's binomial coefficient, including zero above the diagonal. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k+1) + choose n k

private def selections {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x :: xs => selections (k+1) xs ++ (selections k xs).map (x :: ·)

private theorem selections_length {α : Type} (xs : List α) (k : Nat) :
    (selections k xs).length = choose xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k <;> simp [selections, choose, ih]

private theorem selected {α : Type} {f xs : List α} (h : f.Sublist xs) :
    f ∈ selections f.length xs := by
  induction h with
  | slnil => simp [selections]
  | @cons f xs x _ ih =>
    cases f with
    | nil => simp [selections]
    | cons y ys => exact List.mem_append_left _ ih
  | cons_cons x _ ih =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

private theorem choose_mono (k : Nat) {a b : Nat} (h : a ≤ b) : choose a k ≤ choose b k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    apply Nat.le_trans ih
    cases k with
    | zero => simp [choose]
    | succ k => exact Nat.le_add_right _ _

private theorem total_capacity {α : Type} (ds : List (List α)) (k D : Nat)
    (budget : ∀ xs ∈ ds, xs.length ≤ D) :
    (ds.flatMap (selections k)).length ≤ ds.length * choose D k := by
  induction ds with
  | nil => simp
  | cons xs ds ih =>
    simpa [selections_length, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (choose_mono k (budget xs (.head _)))
        (ih (fun ys hy => budget ys (.tail _ hy)))

/-- With a fixed ordering of target types, a family served by a diagram
is a sublist of its ordered list of outcomes. If each diagram has at most
D outcomes, this bounds the number of distinct covered k-families. -/
theorem coverage_bound {α : Type} (diagrams families : List (List α)) (k D : Nat)
    (distinct : families.Nodup) (size : ∀ f ∈ families, f.length = k)
    (served : ∀ f ∈ families, ∃ outcomes ∈ diagrams, f.Sublist outcomes)
    (budget : ∀ outcomes ∈ diagrams, outcomes.length ≤ D)
    (diagramCount : diagrams.length ≤ 48^(D+1)) :
    families.length ≤ 48^(D+1) * choose D k := by
  have subset : families ⊆ diagrams.flatMap (selections k) := by
    intro f hf
    obtain ⟨outcomes, hd, sub⟩ := served f hf
    exact List.mem_flatMap.mpr ⟨outcomes, hd, size f hf ▸ selected sub⟩
  exact Nat.le_trans (distinct.length_le_of_subset subset)
    (Nat.le_trans (total_capacity diagrams k D budget) (Nat.mul_le_mul_right _ diagramCount))

private theorem selected_spec {α : Type} (xs : List α) (k : Nat) {f : List α}
    (h : f ∈ selections k xs) : f.Sublist xs ∧ f.length = k := by
  induction xs generalizing k f with
  | nil =>
    cases k with
    | zero => have := List.mem_singleton.mp h; subst f; exact ⟨.slnil, rfl⟩
    | succ => contradiction
  | cons x xs ih =>
    cases k with
    | zero =>
      have := List.mem_singleton.mp h
      subst f
      exact ⟨List.nil_sublist _, rfl⟩
    | succ k =>
      rcases List.mem_append.mp h with skip | take
      · obtain ⟨sub, len⟩ := ih _ skip
        exact ⟨sub.cons _, len⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp take
        obtain ⟨sub, len⟩ := ih _ hg
        exact ⟨sub.cons_cons _, by simp [len]⟩

private theorem selections_distinct {α : Type} {xs : List α} (nd : xs.Nodup) (k : Nat) :
    (selections k xs).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selections]
  | cons x xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simp [selections]
    | succ k =>
      refine List.nodup_append.mpr ⟨ih tail _, List.pairwise_map.mpr ?_, ?_⟩
      · exact (ih tail k).imp (fun different eq => different (List.cons.inj eq).2)
      · intro f hf g hg eq
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
        subst f
        exact absent ((selected_spec xs _ hf).1.subset (.head _))

private theorem choose_block (m t k : Nat) : t * choose m k ≤ choose (m+t) (k+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (choose_mono k (Nat.le_add_right m t))

private theorem choose_pool (q k : Nat) : q^k ≤ choose (k*q) k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (q^k), Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left q ih) (choose_block (k*q) q k)

private theorem choose_power (n k : Nat) : choose n k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose]; exact Nat.two_pow_pos _
    | succ k =>
      simpa [choose, Nat.pow_succ, Nat.mul_two] using Nat.add_le_add (ih (k+1)) (ih k)

/-- A quadratic obstruction for finite shared-preparation systems. Order all
outcomes by a common order on target types. From an exponentially large pool one
can select n targets that no diagram in the stated quadratic budget serves. -/
theorem quadratic_obstruction {α : Type} (n : Nat) (hn : 24 ≤ n)
    (pool : List α) (distinct : pool.Nodup) (abundant : n * 2^(n/8) ≤ pool.length)
    (diagrams : List (List α))
    (budget : ∀ xs ∈ diagrams, xs.length ≤ (n/8)^2)
    (diagramCount : diagrams.length ≤ 48^((n/8)^2+1)) :
    ∃ family : List α, family.Sublist pool ∧ family.length = n ∧
      ∀ xs ∈ diagrams, ¬ family.Sublist xs := by
  classical
  let s := n / 8
  let D := s^2
  have hs : 3 ≤ s := by dsimp [s]; omega
  have hsquare : 9 ≤ D := by simpa [D, Nat.pow_succ] using Nat.mul_le_mul hs hs
  have hpow : 7*D + 6 < s*n := by
    have h := Nat.mul_le_mul_left s (show 8*s ≤ n by dsimp [s]; omega)
    have eq : s*(8*s) = 8*D := by simp [D, Nat.pow_succ, Nat.mul_left_comm]
    omega
  have capacity : 48^(D+1) * choose D n < choose pool.length n := calc
    48^(D+1) * choose D n ≤ (2^6)^(D+1) * 2^D :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (choose_power D n)
    _ = 2^(7*D+6) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    _ < 2^(s*n) := Nat.pow_lt_pow_right (by decide) hpow
    _ = (2^s)^n := Nat.pow_mul _ _ _
    _ ≤ choose (n*2^s) n := choose_pool _ _
    _ ≤ choose pool.length n := choose_mono n abundant
  apply Classical.byContradiction
  intro missing
  have covered : ∀ f ∈ selections n pool, ∃ xs ∈ diagrams, f.Sublist xs := by
    intro f hf
    obtain ⟨sub, len⟩ := selected_spec pool n hf
    apply Classical.byContradiction
    intro h
    exact missing ⟨f, sub, len, fun xs hx hsub => h ⟨xs, hx, hsub⟩⟩
  have bound := coverage_bound diagrams (selections n pool) n D (selections_distinct distinct n)
    (fun f hf => (selected_spec pool n hf).2) covered budget diagramCount
  rw [selections_length] at bound
  exact Nat.not_lt_of_ge bound capacity

/-- A preparation serves a family if one of its switches reaches each target. -/
def serves {Target : Type} (outcomes family : List Target) : Prop := family ⊆ outcomes

/-- Quadratic shared cost in an abstract crossing-change model. The catalog counts
small preparations, and joining two preparations preserves their individual switches.
Repeated outcomes and arbitrary orderings of crossings are allowed. -/
theorem quadratic_shared_cost {Target Diagram : Type}
    (crossings : Diagram → Nat) (outcomes : Diagram → List Target)
    (onePerCrossing : ∀ d, (outcomes d).length ≤ crossings d)
    (empty : Diagram) (zero : crossings empty = 0) (join : Diagram → Diagram → Diagram)
    (joinCost : ∀ d e, crossings (join d e) ≤ crossings d + crossings e)
    (keepLeft : ∀ d e, serves (outcomes (join d e)) (outcomes d))
    (keepRight : ∀ d e, serves (outcomes (join d e)) (outcomes e))
    (n : Nat) (hn : 24 ≤ n) (pool : List Target) (distinct : pool.Nodup)
    (abundant : n * 2^(n/8) ≤ pool.length)
    (single : ∀ x ∈ pool, ∃ d, crossings d = n ∧ x ∈ outcomes d)
    (catalog : List Diagram) (small : ∀ d ∈ catalog, crossings d ≤ (n/8)^2)
    (complete : ∀ d, crossings d ≤ (n/8)^2 → d ∈ catalog)
    (count : catalog.length ≤ 48^((n/8)^2+1)) :
    ∃ f : List Target, f.Nodup ∧ f.length = n ∧ f ⊆ pool ∧
      (∀ x ∈ f, ∃ d, crossings d = n ∧ x ∈ outcomes d) ∧
      (∀ d, serves (outcomes d) f → (n/8)^2 < crossings d) ∧
      ∃ d, serves (outcomes d) f ∧ crossings d ≤ n*n := by
  classical
  let ordered := fun d => pool.filter (fun x => decide (x ∈ outcomes d))
  have size (d : Diagram) : (ordered d).length ≤ crossings d := by
    have sub : ordered d ⊆ outcomes d := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    exact Nat.le_trans (List.Nodup.length_le_of_subset (distinct.filter _) sub) (onePerCrossing d)
  obtain ⟨f, sub, len, missed⟩ := quadratic_obstruction n hn pool distinct abundant
    (catalog.map ordered)
    (by intro xs hx; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact Nat.le_trans (size d) (small d hd))
    (by simpa using count)
  have hard (d : Diagram) (servesAll : serves (outcomes d) f) : (n/8)^2 < crossings d := by
    apply Nat.lt_of_not_ge
    intro cheap
    have same : f.filter (fun x => decide (x ∈ outcomes d)) = f :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (servesAll hx))
    have sorted := sub.filter (fun x => decide (x ∈ outcomes d))
    rw [same] at sorted
    exact missed _ (List.mem_map.mpr ⟨d, complete d cheap, rfl⟩) sorted
  have assemble (xs : List Target) (inside : xs ⊆ pool) :
      ∃ d, serves (outcomes d) xs ∧ crossings d ≤ xs.length*n := by
    induction xs with
    | nil => exact ⟨empty, List.nil_subset _, by simp [zero]⟩
    | cons x xs ih =>
      obtain ⟨d, cost, hit⟩ := single x (inside (.head _))
      obtain ⟨e, servesTail, bound⟩ := ih (fun _ hx => inside (.tail _ hx))
      refine ⟨join d e, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact keepLeft d e hit
        · exact keepRight d e (servesTail hy)
      · simpa [Nat.succ_mul, cost, Nat.add_comm] using
          Nat.le_trans (joinCost d e) (Nat.add_le_add_left bound (crossings d))
  obtain ⟨d, witnesses, price⟩ := assemble f sub.subset
  exact ⟨f, sub.nodup distinct, len, sub.subset, fun x hx => single x (sub.subset hx),
    hard, d, witnesses, len ▸ price⟩

end SharedUnknot
