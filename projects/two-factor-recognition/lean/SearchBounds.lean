module

public import SeparatorSearch
public import TimeRecurrence

@[expose] public section
namespace Recognition.CutTask

private theorem sum_bound (xs : List α) (f : α → Nat) (m : Nat) (bound : ∀ x ∈ xs, f x ≤ m) :
    (xs.map f).sum ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (bound _ (.head _))
      (ih (fun y hy => bound y (.tail _ hy)))

private theorem flat_bound (xs : List α) (f : α → List β) (m : Nat) (bound : ∀ x ∈ xs, (f x).length ≤ m) :
    (xs.flatMap f).length ≤ xs.length*m := by
  simpa [List.length_flatMap, Function.comp_def] using sum_bound xs (fun x => (f x).length) m bound

theorem forest_size (ts : List (CutTask α)) (reg : ∀ t ∈ ts, Regular t) :
    ts.length ≤ totalWeight ts ∧ ∀ t ∈ ts, t.weight ≤ totalWeight ts := by
  induction ts with
  | nil => simp [totalWeight]
  | cons t ts ih =>
    obtain ⟨len, each⟩ := ih (fun u hu => reg u (.tail _ hu))
    have ht := (reg t (.head _)).2
    change _ ≤ t.weight + totalWeight ts ∧ _
    refine ⟨by simp; omega, ?_⟩
    intro u hu
    change u.weight ≤ t.weight + totalWeight ts
    rcases List.mem_cons.mp hu with rfl | hu
    · omega
    · have h := each u hu; omega

private theorem cuts_bound (t : CutTask α) (b : Nat)
    (ho : t.outside.length ≤ b) (hi : t.inside.length ≤ b) : t.cuts.length ≤ b^3 := by
  apply Nat.le_trans (flat_bound _ _ (b*b) ?_)
  · simpa [Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc] using Nat.mul_le_mul_right (b*b) ho
  intro i _
  apply Nat.le_trans (flat_bound _ _ b ?_)
  · simpa using Nat.mul_le_mul_right b hi
  intro j _
  apply Nat.le_trans (List.length_filterMap_le ..)
  simp; omega

theorem refinements_bound (ts : List (CutTask α)) (b : Nat) (reg : ∀ t ∈ ts, Regular t)
    (limit : totalWeight ts < b) : (refinements ts).length ≤ b^4 := by
  have each (t) (ht : t ∈ ts) : t.cuts.length ≤ b^3 := by
    have w := (forest_size ts reg).2 t ht
    have eq := (reg t ht).1
    unfold weight at w
    exact cuts_bound _ b (by omega) (by omega)
  have allCuts : (refinements ts).length = (ts.map (fun t => t.cuts.length)).sum := by
    clear each limit reg
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [refinements, ih]
  rw [allCuts, Nat.pow_succ, Nat.mul_comm (b^3)]
  exact Nat.le_trans (sum_bound _ _ _ each)
    (Nat.mul_le_mul_right _ (by have := (forest_size ts reg).1; omega))

theorem components_count (ts : List (CutTask α)) : (components ts).length ≤ ts.length := by
  induction ts with
  | nil => simp [components]
  | cons t ts ih =>
    simp only [components, List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le ..) ih)

private theorem regular_parts {ts : List (CutTask α)} (reg : ∀ t ∈ ts, Regular t)
    {p} (hp : p ∈ components ts) : ∀ t ∈ p, Regular t :=
  fun t ht => reg t (component_mem.mp (List.mem_flatten.mpr ⟨p, hp, ht⟩))

/-- Exhaustive cost of visiting the bounded cut prefixes. A rejected guess
is charged as well as an accepted one. Short-circuiting may skip a suffix. -/
def prefixWork (atPrefix : List (CutTask α) → Nat) : Nat → List (CutTask α) → Nat
  | 0, ts => atPrefix ts
  | k+1, ts => atPrefix ts + ((refinements ts).map (prefixWork atPrefix k)).sum

private theorem prefix_bound (visit : List (CutTask α) → Nat) (b cap N : Nat) (limit : N < b)
    (localBound : ∀ ts, (∀ t ∈ ts, Regular t) → totalWeight ts = N → visit ts ≤ cap)
    (k : Nat) (ts) (reg : ∀ t ∈ ts, Regular t) (weightEq : totalWeight ts = N) :
    prefixWork visit k ts ≤ (b^4+1)^k * cap := by
  induction k generalizing ts with
  | zero => simpa [prefixWork] using localBound ts reg weightEq
  | succ k ih =>
    let prev := (b^4+1)^k * cap
    have one : cap ≤ prev := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have sum := sum_bound (refinements ts) (prefixWork visit k) prev (by
      intro rs step
      obtain ⟨regs, eq⟩ := refinement_weight reg step
      exact ih rs regs (eq.trans weightEq))
    calc
      _ ≤ prev + (refinements ts).length * prev :=
        Nat.add_le_add (Nat.le_trans (localBound ts reg weightEq) one) sum
      _ ≤ prev + b^4*prev := Nat.add_le_add_left (Nat.mul_le_mul_right _ (refinements_bound ts b reg (by omega))) _
      _ = _ := by simp [prev, Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]

/-- Counts every prefix test and every call to the small solver in a traversal
which explores even the siblings skipped by Boolean short-circuiting. -/
def searchWork : Nat → List (CutTask α) → Nat
  | 0, _ => 1
  | fuel+1, ts =>
    let N := totalWeight ts
    if N ≤ 6 then 1 else
    prefixWork (fun rs =>
      let parts := components rs
      1 + if balanced N parts then (parts.map (searchWork fuel)).sum else 0) (cutBudget N) ts

private theorem budget_bound (m N : Nat) (le : m ≤ N) : cutBudget m ≤ 24*(N.sqrt+1) := by
  let r := N.sqrt + 1
  have bound := Nat.lt_succ_sqrt N
  have large : 8*m < (3*r)*(3*r) := by
    have id : (3*r)*(3*r) = 9*(r*r) := by rw [Nat.mul_mul_mul_comm]
    rw [id]; change N < r*r at bound; omega
  have root := Nat.sqrt_le (8*m)
  have small : (8*m).sqrt < 3*r := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul (show 3*r ≤ (8*m).sqrt by omega) (show 3*r ≤ (8*m).sqrt by omega)
    omega
  unfold cutBudget; dsimp [r] at small; omega

/-- An explicit upper envelope at weight at most N and a fixed coordinate
base b. Recursive calls always decrease their weight. -/
def workEnvelope (b : Nat) (N : Nat) : Nat :=
  if N = 0 then 1 else b^(120*(N.sqrt+1))*(1+N*workEnvelope b (2*N/3))
termination_by N
decreasing_by omega

private theorem envelope_pos (b N : Nat) (hb : 2 ≤ b) : 0 < workEnvelope b N := by
  rw [workEnvelope]; split
  · decide
  · exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

theorem work_le_envelope (b : Nat) (hb : 2 ≤ b) (fuel N : Nat) (limit : N < b)
    (ts : List (CutTask α)) (reg : ∀ t ∈ ts, Regular t) (small : totalWeight ts ≤ N) :
    searchWork fuel ts ≤ workEnvelope b N := by
  induction fuel generalizing N ts with
  | zero => exact envelope_pos b N hb
  | succ fuel ih =>
    simp only [searchWork]
    split
    · exact envelope_pos b N hb
    · rename_i large
      let m := totalWeight ts
      have hp : 0 < N := by omega
      rw [workEnvelope, ite_eq_right (by omega : N ≠ 0)]
      apply Nat.le_trans (prefix_bound _ b (1+N*workEnvelope b (2*N/3)) m (by dsimp [m]; omega) _ _ ts reg rfl)
      · apply Nat.mul_le_mul_right
        have base : b^4+1 ≤ b^5 := by
          have hi := Nat.mul_le_mul_left (b^4) hb
          have pos := Nat.pow_pos (n := 4) (by omega : 0 < b)
          rw [Nat.pow_succ b 4]; omega
        calc
          _ ≤ (b^5)^(cutBudget m) := Nat.pow_le_pow_left base _
          _ = b^(5*cutBudget m) := (Nat.pow_mul ..).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by have := budget_bound m N small; omega)
      · intro rs regs eq
        split
        · rename_i balance
          have num := Nat.le_trans (components_count rs) (forest_size rs regs).1
          apply Nat.add_le_add_left
          apply Nat.le_trans (sum_bound _ _ (workEnvelope b (2*N/3)) ?_)
          · apply Nat.mul_le_mul_right
            omega
          intro p member
          have low := of_decide_eq_true (List.all_eq_true.mp balance p member)
          exact ih _ (by omega) p (regular_parts regs member) (by omega)
        · omega

/-- Number of charged search nodes including rejected prefixes. For N ≤ 4^h
the exponent is O(2^h), uniformly in the finite alphabet. -/
theorem separator_work_bound (b : Nat) (hb : 2 ≤ b) (fuel h N : Nat) (limit : N < b)
    (size : N ≤ 4^h) (ts : List (CutTask α)) (reg : ∀ t ∈ ts, Regular t) (small : totalWeight ts ≤ N) :
    searchWork fuel ts ≤ b^(121*(16*2^h)) := by
  apply Nat.le_trans (work_le_envelope b hb fuel N limit ts reg small)
  have result := Recognition.separator_time_bound b 120 0 hb (workEnvelope b) (fun m => envelope_pos b m hb)
  have base : workEnvelope b 0 ≤ b^0 := by rw [workEnvelope]; simp
  have step (m : Nat) (pos : 0 < m) (_ : m < b) :
      workEnvelope b m ≤ b^(120*(m.sqrt+1))*(1+m*workEnvelope b (2*m/3)) := by
    rw [workEnvelope, ite_eq_right (by omega : m ≠ 0)]
    exact Nat.le_refl _
  simpa using result base step h N limit size

/-- Number of token and task records in a forest, prior to sharing any lists. -/
def forestRecords (ts : List (CutTask α)) :=
  (ts.map (fun t => t.outside.length + t.inside.length + 1)).sum

theorem records_bound (ts : List (CutTask α)) (reg : ∀ t ∈ ts, Regular t) :
    forestRecords ts ≤ 5*totalWeight ts := by
  induction ts with
  | nil => simp [forestRecords, totalWeight]
  | cons t ts ih =>
    have ht := reg t (.head _)
    obtain ⟨equal, positive⟩ := ht
    have tokens : t.inside.length ≤ t.weight+1 := by simp only [weight]; omega
    have tail := ih (fun u hu => reg u (.tail _ hu))
    change t.outside.length + t.inside.length + 1 + forestRecords ts ≤ 5*(t.weight+totalWeight ts)
    omega

/-- Even retaining an entire list of single-cut alternatives requires only
polynomially many records. The list of all multi-cut prefixes is never stored. -/
theorem alternatives_storage (ts : List (CutTask α)) (reg : ∀ t ∈ ts, Regular t)
    (b : Nat) (small : totalWeight ts < b) :
    ((refinements ts).map (fun rs => 1 + forestRecords rs)).sum ≤ b^4*(1+5*b) := by
  apply Nat.le_trans (sum_bound _ _ (1+5*b) ?_)
  · exact Nat.mul_le_mul_right _ (refinements_bound ts b reg small)
  intro rs h
  obtain ⟨regs, same⟩ := refinement_weight reg h
  have := records_bound rs regs
  omega

def peak (xs : List α) (f : α → Nat) : Nat := xs.foldr (fun x acc => max (f x) acc) 0

private theorem peak_le (xs : List α) (f : α → Nat) (m : Nat) (h : ∀ x ∈ xs, f x ≤ m) :
    peak xs f ≤ m := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨h _ (.head _), ih (fun y hy => h _ (.tail _ hy))⟩

/-- Count simultaneous control frames. A prefix has one suspended iterator.
Sequential siblings contribute their maximum stack height. -/
def prefixFrames (atPrefix : List (CutTask α) → Nat) : Nat → List (CutTask α) → Nat
  | 0, ts => 1 + atPrefix ts
  | k+1, ts => 1 + max (atPrefix ts) (peak (refinements ts) (prefixFrames atPrefix k))

private theorem prefix_depth (visit : List (CutTask α) → Nat) (m : Nat) (h : ∀ ts, visit ts ≤ m)
    (k : Nat) (ts) : prefixFrames visit k ts ≤ k+1+m := by
  induction k generalizing ts with
  | zero => have := h ts; simp only [prefixFrames]; omega
  | succ k ih =>
    have child := peak_le (refinements ts) (prefixFrames visit k) (k+1+m) (fun rs _ => ih rs)
    have here := h ts
    simp only [prefixFrames]; omega

def searchFrames : Nat → List (CutTask α) → Nat
  | 0, _ => 1
  | fuel+1, ts =>
    let N := totalWeight ts
    if N ≤ 6 then 1 else
    1 + prefixFrames (fun rs => let parts := components rs
      if balanced N parts then peak parts (searchFrames fuel) else 0) (cutBudget N) ts

theorem separator_stack_bound (fuel N : Nat) (ts : List (CutTask α)) (small : totalWeight ts ≤ N) :
    searchFrames fuel ts ≤ (fuel+1)*(24*(N.sqrt+1)+2) := by
  induction fuel generalizing ts with
  | zero => simp [searchFrames]
  | succ fuel ih =>
    simp only [searchFrames]
    split
    · exact Nat.mul_pos (by omega) (by omega)
    · let prev := (fuel+1)*(24*(N.sqrt+1)+2)
      have localMax (rs : List (CutTask α)) :
          (if balanced (totalWeight ts) (components rs) then peak (components rs) (searchFrames fuel) else 0) ≤ prev := by
        split
        · rename_i balance
          apply peak_le
          intro p member
          have low := of_decide_eq_true (List.all_eq_true.mp balance p member)
          exact ih p (by omega)
        · omega
      have bound := prefix_depth _ prev localMax (cutBudget (totalWeight ts)) ts
      have cuts := budget_bound _ _ small
      change 1 + _ ≤ (fuel+1+1)*(24*(N.sqrt+1)+2)
      rw [Nat.succ_mul]
      dsimp only [prev] at bound
      omega

private theorem root_weight (xs : List α) :
    (root xs).slots = List.range xs.length ∧ (root xs).weight = 2*xs.length-1 := by
  have identity (is : List Nat) : slotIds (is.map Token.atom) = is := by
    induction is with
    | nil => rfl
    | cons x xs ih => simpa [slotIds] using ih
  simp [weight, slots, root, identity, Nat.two_mul]

/-- Top-level parameters with no recurrence hypothesis. Counts prefixes
and base-case invocations, and bounds the live cut and component frames. -/
theorem root_search_bounds (xs ys : List (Fin (n+1))) (lengths : xs.length = ys.length)
    (nonempty : 0 < xs.length) :
    let N := 4*xs.length-2
    let roots := [root xs, root ys]
    searchWork (N+1) roots ≤ (N+2)^(3872*(N.sqrt+1)) ∧
      searchFrames (N+1) roots ≤ (N+2)*(24*(N.sqrt+1)+2) := by
  let N := 4*xs.length-2
  let roots := [root xs, root ys]
  have regWord (x : List (Fin (n+1))) (pos : 0 < x.length) : Regular (root x) := by
    refine ⟨by simp [root], ?_⟩
    rw [(root_weight x).2]; omega
  have reg : ∀ t ∈ roots, Regular t := by
    simp only [roots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
    exact ⟨regWord _ nonempty, fun _ eq => eq ▸ regWord _ (by omega)⟩
  have total : totalWeight roots = N := by
    simp [totalWeight, roots, (root_weight xs).2, (root_weight ys).2, N]; omega
  let r := N.sqrt+1
  let h := r.log2+1
  have rp : r ≠ 0 := by dsimp [r]; omega
  have lo : r ≤ 2^h := Nat.le_of_lt ((Nat.log2_lt rp).mp (Nat.lt_succ_self _))
  have hi : 2^h ≤ 2*r := by simpa [h, Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right 2 (Nat.log2_self_le rp)
  have sq : N ≤ 4^h := calc
    _ ≤ r*r := Nat.le_of_lt (Nat.lt_succ_sqrt N)
    _ ≤ 2^h*2^h := Nat.mul_le_mul lo lo
    _ = 4^h := (Nat.mul_pow ..).symm
  refine ⟨Nat.le_trans (separator_work_bound (N+2) (by omega) (N+1) h N (by omega) sq roots reg
    (Nat.le_of_eq total)) (Nat.pow_le_pow_right (by omega) ?_), separator_stack_bound _ _ _ (Nat.le_of_eq total)⟩
  change 121*(16*2^h) ≤ 3872*r
  omega

end Recognition.CutTask
