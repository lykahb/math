module

public import MorseDiagram

@[expose] public section

namespace SharedUnknot

/-- Pascal's binomial coefficient, including zero above the diagonal. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k+1) + choose n k

def selections {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x :: xs => selections (k+1) xs ++ (selections k xs).map (x :: ·)

theorem selections_length {α : Type} (xs : List α) (k : Nat) :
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

private theorem choose_degree (m k : Nat) : choose m k ≤ m^k := by
  induction m generalizing k with
  | zero => cases k <;> simp [choose]
  | succ m ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      calc
        _ ≤ m^(k+1) + m^k := Nat.add_le_add (ih _) (ih _)
        _ = m^k * (m+1) := by rw [Nat.pow_succ, Nat.mul_succ]
        _ ≤ (m+1)^k * (m+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := (Nat.pow_succ ..).symm

/-- Integer version of exponential domination. The extra binomial block pays
for the coefficient as well as the loss from rounding the block sizes. -/
private theorem absorb_polynomial (C k a : Nat) (ha : 0 < a) :
    ∃ n₀, ∀ n ≥ n₀, C*n^k*a^n ≤ (a+1)^n := by
  have linear (j : Nat) : (a+j)*a^j ≤ a*(a+1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (a+(j+1))*a^(j+1) = ((a+j)*a+a)*a^j := by
          rw [← Nat.add_assoc, ← Nat.succ_mul, Nat.pow_succ]
          ac_rfl
        _ ≤ ((a+j)*a+(a+j))*a^j := Nat.mul_le_mul_right _ (by omega)
        _ = ((a+j)*a^j)*(a+1) := by rw [← Nat.mul_succ]; simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ _ := by simpa [Nat.pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (a+1) ih
  have double : 2*a^a ≤ (a+1)^a := by
    apply Nat.le_of_mul_le_mul_right (c := a) _ ha
    simpa [Nat.mul_add, Nat.add_mul, Nat.mul_two, Nat.two_mul, Nat.mul_comm] using linear a
  let m := (k+1)*a
  have hm : 0 < m := Nat.mul_pos (by omega) ha
  let q₀ := C*(2*m)^k + 1
  refine ⟨q₀*m, fun n large => ?_⟩
  let q := n/m
  have hq : q₀ ≤ q := (Nat.le_div_iff_mul_le hm).mpr large
  have positive : 0 < q := by dsimp [q₀] at hq; omega
  have nx : n ≤ (2*m)*q := calc
    n ≤ m*(q+1) := Nat.le_of_lt (Nat.lt_mul_div_succ n hm)
    _ ≤ m*(2*q) := Nat.mul_le_mul_left m (by omega)
    _ = _ := by ac_rfl
  have poly : C*n^k ≤ q^(k+1) := calc
    _ ≤ C*((2*m)*q)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nx _)
    _ = (C*(2*m)^k)*q^k := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ q*q^k := Nat.mul_le_mul_right _ (by dsimp [q₀] at hq; omega)
    _ = _ := by rw [Nat.pow_succ, Nat.mul_comm]
  let j := (k+1)*q
  have blocks : j*a ≤ n := by
    simpa [q, m, j, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.div_mul_le_self n m
  have doubled : 2^j*a^(j*a) ≤ (a+1)^(j*a) := by
    simpa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm] using Nat.pow_le_pow_left double j
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le blocks
  calc
    C*n^k*a^n ≤ (2^j)*a^n := Nat.mul_le_mul_right _
      (Nat.le_trans poly (Nat.le_trans (choose_pool q (k+1)) (choose_power j (k+1))))
    _ = (2^j*a^(j*a))*a^d := by simp only [hd, Nat.pow_add, Nat.mul_assoc]
    _ ≤ (a+1)^(j*a)*(a+1)^d := Nat.mul_le_mul doubled (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [hd, Nat.pow_add]

/-- Integer lower-rate formulation of growth at least √2. The inequalities
are strict at the rate boundary, so a subexponential prefactor is permitted. -/
def SqrtTwoLowerGrowth (N : Nat → Nat) : Prop :=
  ∀ u v : Nat, u < 2^v → ∃ n₀, ∀ n ≥ n₀, u^n ≤ (N n)^(2*v)

private theorem block_growth (N : Nat → Nat) (g e C k : Nat) (hg : 0 < g) (he : 0 < e)
    (growth : ∃ n₀, ∀ n ≥ n₀, (g+1)^n ≤ (N n)^e) :
    ∃ n₀, ∀ n ≥ n₀, C*n^k*g^n ≤ (N n/n)^e := by
  obtain ⟨n₁, pool⟩ := growth
  obtain ⟨n₂, dom⟩ := absorb_polynomial (C*2^e) (k+e) g hg
  obtain ⟨n₃, linear⟩ := absorb_polynomial 1 e 1 (by decide)
  refine ⟨max 1 (max n₁ (max n₂ n₃)), fun n large => ?_⟩
  have hn : 0 < n := by omega
  have enough : n ≤ N n := by
    apply (Nat.pow_le_pow_iff_left (by omega : e ≠ 0)).mp
    calc
      n^e ≤ 2^n := by simpa using linear n (by omega)
      _ ≤ (g+1)^n := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := pool _ (by omega)
  let q := N n/n
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hn).mpr (by simpa using enough)
  have size : N n ≤ (2*n)*q := calc
    N n ≤ n*(q+1) := Nat.le_of_lt (Nat.lt_mul_div_succ (N n) hn)
    _ ≤ n*(2*q) := Nat.mul_le_mul_left n (by omega)
    _ = _ := by ac_rfl
  apply Nat.le_of_mul_le_mul_right (c := (2*n)^e) _ (Nat.pow_pos (by omega))
  calc
    C*n^k*g^n*(2*n)^e = (C*2^e)*n^(k+e)*g^n := by rw [Nat.mul_pow, Nat.pow_add]; ac_rfl
    _ ≤ (g+1)^n := dom _ (by omega)
    _ ≤ (N n)^e := pool _ (by omega)
    _ ≤ ((2*n)*q)^e := Nat.pow_le_pow_left size _
    _ = q^e*(2*n)^e := by rw [Nat.mul_pow, Nat.mul_comm]

private theorem square_gap {u v : Nat} (hu : 0 < u) (lt : u < v) : u^2+1 < v^2 := calc
  u^2+1 < (u+1)^2 := by simp [Nat.pow_two, Nat.succ_mul, Nat.mul_succ]; omega
  _ ≤ v^2 := Nat.pow_le_pow_left lt _

/-- For every rational threshold a/b below log(2)/(2 log(48)), the uniform
fraction of families covered by the counting bound tends to zero. A requested
precision t bounds that fraction by 2^(-t), eventually in n. -/
theorem sharp_counting_rate (N : Nat → Nat) (growth : SqrtTwoLowerGrowth N)
    (a b : Nat) (hb : 0 < b) (rate : 48^(2*a) < 2^b) (t : Nat) :
    ∃ n₀, ∀ n ≥ n₀, let D := a*n^2/b
      2^t * (48^(D+1) * choose D n) ≤ choose (N n) n := by
  let e := 2*(2*b)
  let g := 48^(2*(2*a))
  have he : 0 < e := by dsimp [e]; omega
  have hg : 0 < g := Nat.pow_pos (by decide)
  have slack : g+1 < 2^(2*b) := by
    have h := square_gap (Nat.pow_pos (by decide : 0 < 48) : 0 < 48^(2*a)) rate
    simpa [g, ← Nat.pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  let c := 2^t*48
  obtain ⟨n₁, blocks⟩ := block_growth N g e ((c*(a+1))^e) (2*e) hg he
    (growth _ _ slack)
  refine ⟨max 1 n₁, fun n large => ?_⟩
  have hn : 0 < n := by omega
  let D := a*n^2/b
  let q := N n/n
  have db : D*b ≤ a*n^2 := Nat.div_mul_le_self _ _
  have degree : D ≤ (a+1)*n^2 := Nat.le_trans (Nat.div_le_self ..)
    (Nat.mul_le_mul_right _ (by omega))
  have coeff : (c*D)^e * g^n ≤ q^e := calc
    _ ≤ (c*((a+1)*n^2))^e*g^n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ degree) _)
    _ = ((c*(a+1))^e)*n^(2*e)*g^n := by rw [← Nat.mul_assoc, Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ _ := blocks n (by omega)
  have powerBudget : D*e ≤ (2*(2*a))*(n*n) := by
    have h := Nat.mul_le_mul_left 4 db
    simpa [e, Nat.pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have bounded : ((c*D)^n * 48^D)^e ≤ (q^n)^e := calc
    _ = ((c*D)^e)^n * 48^(D*e) := by simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n e]
    _ ≤ ((c*D)^e)^n * 48^((2*(2*a))*(n*n)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) powerBudget)
    _ = ((c*D)^e*g^n)^n := by rw [Nat.mul_pow ((c*D)^e) (g^n) n]; simp only [g, ← Nat.pow_mul, Nat.mul_assoc]
    _ ≤ (q^e)^n := Nat.pow_le_pow_left coeff _
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e n]
  change 2^t * (48^(D+1) * choose D n) ≤ choose (N n) n
  calc
    _ ≤ 2^t * (48^(D+1) * D^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_degree _ _))
    _ = (c*D^n)*48^D := by dsimp [c]; rw [Nat.pow_succ]; ac_rfl
    _ ≤ (c^n*D^n)*48^D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simpa using Nat.pow_le_pow_right (n := c) (Nat.mul_pos (Nat.two_pow_pos t) (by decide)) hn))
    _ = (c*D)^n*48^D := by rw [Nat.mul_pow c D n]
    _ ≤ q^n := (Nat.pow_le_pow_iff_left (by omega : e ≠ 0)).mp bounded
    _ ≤ choose (n*q) n := choose_pool _ _
    _ ≤ _ := choose_mono n (Nat.mul_div_le ..)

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
theorem quadratic_shared_cost_of_cover {Target Diagram : Type}
    (crossings : Diagram → Nat) (outcomes : Diagram → List Target)
    (empty : Diagram) (zero : crossings empty = 0) (join : Diagram → Diagram → Diagram)
    (joinCost : ∀ d e, crossings (join d e) ≤ crossings d + crossings e)
    (keepLeft : ∀ d e, serves (outcomes (join d e)) (outcomes d))
    (keepRight : ∀ d e, serves (outcomes (join d e)) (outcomes e))
    (n : Nat) (hn : 24 ≤ n) (pool : List Target) (distinct : pool.Nodup)
    (abundant : n * 2^(n/8) ≤ pool.length)
    (single : ∀ x ∈ pool, ∃ d, crossings d = n ∧ x ∈ outcomes d)
    (catalog : List (List Target)) (small : ∀ xs ∈ catalog, xs.length ≤ (n/8)^2)
    (complete : ∀ d, crossings d ≤ (n/8)^2 → ∃ xs ∈ catalog, outcomes d ⊆ xs)
    (count : catalog.length ≤ 48^((n/8)^2+1)) :
    ∃ f : List Target, f.Nodup ∧ f.length = n ∧ f ⊆ pool ∧
      (∀ x ∈ f, ∃ d, crossings d = n ∧ x ∈ outcomes d) ∧
      (∀ d, serves (outcomes d) f → (n/8)^2 < crossings d) ∧
      ∃ d, serves (outcomes d) f ∧ crossings d ≤ n*n := by
  classical
  let ordered := fun (xs : List Target) => pool.filter (fun x => decide (x ∈ xs))
  have size (xs : List Target) : (ordered xs).length ≤ xs.length := by
    have sub : ordered xs ⊆ xs := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    exact List.Nodup.length_le_of_subset (distinct.filter _) sub
  obtain ⟨f, sub, len, missed⟩ := quadratic_obstruction n hn pool distinct abundant
    (catalog.map ordered)
    (by intro xs hx; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact Nat.le_trans (size d) (small d hd))
    (by simpa using count)
  have hard (d : Diagram) (servesAll : serves (outcomes d) f) : (n/8)^2 < crossings d := by
    apply Nat.lt_of_not_ge
    intro cheap
    obtain ⟨xs, member, includes⟩ := complete d cheap
    have same : f.filter (fun x => decide (x ∈ xs)) = f :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (includes (servesAll hx)))
    have sorted := sub.filter (fun x => decide (x ∈ xs))
    rw [same] at sorted
    exact missed _ (List.mem_map.mpr ⟨xs, member, rfl⟩) sorted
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
  apply quadratic_shared_cost_of_cover crossings outcomes empty zero join joinCost keepLeft keepRight
    n hn pool distinct abundant single (catalog.map outcomes)
  · intro xs hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact Nat.le_trans (onePerCrossing d) (small d hd)
  · intro d cheap
    exact ⟨outcomes d, List.mem_map.mpr ⟨d, complete d cheap, rfl⟩, fun _ hx => hx⟩
  · simpa using count

/-- Quadratic shared crossing cost for Morse diagrams, relative to the external
knot-pool and planar-diagram counts and the chosen local moves. No axioms
about the effect or cost of composing preparations are needed. -/
theorem quadratic_movie_cost (Move : {a b : Nat} → Movie a b → Movie a b → Prop)
    (n : Nat) (hn : 24 ≤ n) (pool : List (Movie.Class Move)) (distinct : pool.Nodup)
    (abundant : n * 2^(n/8) ≤ pool.length)
    (single : ∀ x ∈ pool, ∃ p : Movie.Preparation Move,
      p.val.crossings = n ∧ x ∈ Movie.outcomes Move p)
    (catalog : List (List (Movie.Class Move)))
    (small : ∀ xs ∈ catalog, xs.length ≤ (n/8)^2)
    (cover : ∀ p : Movie.Preparation Move, p.val.crossings ≤ (n/8)^2 →
      ∃ xs ∈ catalog, Movie.outcomes Move p ⊆ xs)
    (count : catalog.length ≤ 48^((n/8)^2+1)) :
    ∃ f : List (Movie.Class Move), f.Nodup ∧ f.length = n ∧ f ⊆ pool ∧
      (∀ x ∈ f, ∃ p : Movie.Preparation Move, p.val.crossings = n ∧ x ∈ Movie.outcomes Move p) ∧
      (∀ p : Movie.Preparation Move, serves (Movie.outcomes Move p) f → (n/8)^2 < p.val.crossings) ∧
      ∃ p : Movie.Preparation Move, serves (Movie.outcomes Move p) f ∧ p.val.crossings ≤ n*n := by
  apply quadratic_shared_cost_of_cover (fun (p : Movie.Preparation Move) => p.val.crossings)
    (Movie.outcomes Move) (Movie.straight Move) rfl (Movie.join Move) _ _ _
    n hn pool distinct abundant single catalog small cover count
  · intro p q
    exact Nat.le_of_eq (Movie.crossings_append p.val q.val)
  · intro p q x hx
    rw [Movie.outcomes_join]
    exact List.mem_append_left _ hx
  · intro p q x hx
    rw [Movie.outcomes_join]
    exact List.mem_append_right _ hx

/-- Project long-diagram classes to the target convention, e.g. by forgetting
orientation. The crossings stay in the preparation. -/
def targetOutcomes {Target : Type} (Move : {a b : Nat} → Movie a b → Movie a b → Prop)
    (project : Movie.Class Move → Target) (p : Movie.Preparation Move) : List Target :=
  (Movie.outcomes Move p).map project

/-- Each sublist of a duplicate-free pool is its unique representative in pool
order. The existential test refers to *all* preparations within the budget. -/
noncomputable def cheapFamilyCount {Target : Type}
    (Move : {a b : Nat} → Movie a b → Movie a b → Prop) (project : Movie.Class Move → Target)
    (pool : List Target) (k D : Nat) : Nat := by
  classical
  exact ((selections k pool).filter (fun f => decide (∃ p : Movie.Preparation Move,
    p.val.crossings ≤ D ∧ serves (targetOutcomes Move project p) f))).length

private theorem diagram_coverage {Target : Type}
    (Move : {a b : Nat} → Movie a b → Movie a b → Prop) (project : Movie.Class Move → Target)
    (pool : List Target) (nd : pool.Nodup) (k D : Nat)
    (catalog : List (List Target)) (size : ∀ xs ∈ catalog, xs.length ≤ D)
    (cover : ∀ p : Movie.Preparation Move, p.val.crossings ≤ D →
      ∃ xs ∈ catalog, targetOutcomes Move project p ⊆ xs)
    (count : catalog.length ≤ 48^(D+1)) :
    cheapFamilyCount Move project pool k D ≤ 48^(D+1) * choose D k := by
  classical
  let ordered := fun (xs : List Target) => pool.filter (fun x => decide (x ∈ xs))
  apply coverage_bound (catalog.map ordered) _ k D ((selections_distinct nd k).filter _)
  · intro f hf
    exact (selected_spec pool k (List.mem_filter.mp hf).1).2
  · intro f hf
    obtain ⟨sub, witness⟩ := List.mem_filter.mp hf
    obtain ⟨p, small, servesAll⟩ := of_decide_eq_true witness
    obtain ⟨xs, member, includes⟩ := cover p small
    refine ⟨ordered xs, List.mem_map.mpr ⟨xs, member, rfl⟩, ?_⟩
    have same : f.filter (fun x => decide (x ∈ xs)) = f :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (includes (servesAll hx)))
    simpa only [same] using (selected_spec _ _ sub).1.filter (fun x => decide (x ∈ xs))
  · intro xs hx
    obtain ⟨ys, member, rfl⟩ := List.mem_map.mp hx
    apply Nat.le_trans _ (size ys member)
    exact List.Nodup.length_le_of_subset (nd.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  · simpa using count

/-- The connected-sum upper bound using prepared diagrams for each target. -/
theorem shared_preparation {Target : Type}
    (Move : {a b : Nat} → Movie a b → Movie a b → Prop) (project : Movie.Class Move → Target)
    (family : List Target) (n : Nat) (individual : ∀ x ∈ family, ∃ p : Movie.Preparation Move,
      p.val.crossings = n ∧ x ∈ targetOutcomes Move project p) :
    ∃ p : Movie.Preparation Move, serves (targetOutcomes Move project p) family ∧
      p.val.crossings = family.length*n := by
  induction family with
  | nil => exact ⟨Movie.straight Move, List.nil_subset _, by simp [Movie.straight, Movie.crossings]⟩
  | cons x xs ih =>
    obtain ⟨p, cost, hit⟩ := individual x (.head _)
    obtain ⟨q, rest, cost'⟩ := ih (fun y hy => individual y (.tail _ hy))
    refine ⟨Movie.join Move p q, ?_, ?_⟩
    · intro y hy
      simp only [targetOutcomes, Movie.outcomes_join, List.map_append]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_append_left _ hit
      · exact List.mem_append_right _ (rest hy)
    · simp [Movie.join, cost, cost', Nat.succ_mul, Nat.add_comm]

/-- The sharp shared-diagram bound, relative to the published inputs. The
hypotheses specify pool growth, an unknotting crossing on each target diagram,
and planar-diagram representatives up to equality or inclusion of outcomes.
Local moves and projection specify how diagrams represent knot types. -/
theorem shared_diagram_threshold {Target : Type}
    (Move : {a b : Nat} → Movie a b → Movie a b → Prop) (project : Movie.Class Move → Target)
    (pool : Nat → List Target) (distinct : ∀ n, (pool n).Nodup)
    (growth : SqrtTwoLowerGrowth (fun n => (pool n).length))
    (unknotting : ∀ n x, x ∈ pool n → ∃ d : Movie 1 1, d.crossings = n ∧
      project (Movie.classOf Move d) = x ∧ ∃ u ∈ d.switches, Movie.Isotopy Move u .id)
    (diagramCount : ∀ D, ∃ reps : List (Movie 1 1), reps.length ≤ 48^(D+1) ∧
      (∀ d ∈ reps, d.crossings ≤ D) ∧
      ∀ p : Movie.Preparation Move, p.val.crossings ≤ D → ∃ d ∈ reps,
        targetOutcomes Move project p ⊆ d.switches.map (fun s => project (Movie.classOf Move s)))
    (a b : Nat) (hb : 0 < b) (rate : 48^(2*a) < 2^b) (t : Nat) :
    ∃ n₀, ∀ n ≥ n₀, n ≤ (pool n).length ∧
      (∀ x ∈ pool n, ∃ p : Movie.Preparation Move, p.val.crossings = n ∧
        x ∈ targetOutcomes Move project p) ∧
      (∀ f : List Target, f.Sublist (pool n) → f.length = n →
        ∃ p : Movie.Preparation Move, serves (targetOutcomes Move project p) f ∧ p.val.crossings = n*n) ∧
      2^t * cheapFamilyCount Move project (pool n) n (a*n^2/b) ≤ choose (pool n).length n := by
  obtain ⟨n₁, bound⟩ := sharp_counting_rate _ growth a b hb rate t
  obtain ⟨n₂, grows⟩ := growth 2 2 (by decide)
  obtain ⟨n₃, linear⟩ := absorb_polynomial 1 4 1 (by decide)
  refine ⟨max n₁ (max n₂ n₃), fun n hn => ?_⟩
  have individual (x) (hx : x ∈ pool n) : ∃ p : Movie.Preparation Move,
      p.val.crossings = n ∧ x ∈ targetOutcomes Move project p := by
    obtain ⟨d, cost, rfl, u, flip, trivial⟩ := unknotting n x hx
    obtain ⟨back, eq⟩ := Movie.switch_reverse flip
    exact ⟨⟨u, trivial⟩, eq.trans cost,
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, back, rfl⟩, rfl⟩⟩
  refine ⟨?_, individual, ?_, ?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    exact Nat.le_trans (by simpa using linear n (by omega)) (grows n (by omega))
  · intro f sub len
    simpa only [len] using shared_preparation Move project f n (fun x hx => individual x (sub.subset hx))
  · let D := a*n^2/b
    obtain ⟨reps, count, small, cover⟩ := diagramCount D
    let read := fun (d : Movie 1 1) => d.switches.map (fun s => project (Movie.classOf Move s))
    have finite := diagram_coverage Move project (pool n) (distinct n) n D (reps.map read)
      (by intro xs hx; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; simpa [read] using small d hd)
      (by intro p hp; obtain ⟨d, hd, sub⟩ := cover p hp; exact ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩, sub⟩)
      (by simpa using count)
    exact Nat.le_trans (Nat.mul_le_mul_left _ finite) (bound n (by omega))

end SharedUnknot
