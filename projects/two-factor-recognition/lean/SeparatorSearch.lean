module

public import CutTask

@[expose] public section
namespace Recognition.CutTask

def weight (t : CutTask α) : Nat := t.slots.length + t.inside.length - 1

def totalWeight (tasks : List (CutTask α)) : Nat := (tasks.map weight).sum

/-- The list at a single level has polynomial length. The caller explores
nested cuts depth first. Positions and sizes refer to contracted token words. -/
def cuts (t : CutTask α) : List (CutTask α × CutTask α) :=
  (List.range t.outside.length).flatMap fun i =>
  (List.range t.inside.length).flatMap fun j =>
  (List.range (min (t.outside.length-i) (t.inside.length-j))).filterMap fun k =>
    let len := k+1
    let child := mk ((t.outside.drop i).take len) ((t.inside.drop j).take len)
    if len < t.outside.length && 0 < weight child then
      some (parent (t.outside.take i) ((t.outside.drop i).drop len)
        (t.inside.take j) ((t.inside.drop j).drop len), child)
    else none

theorem cuts_sound {t p q : CutTask α} (h : (p,q) ∈ cuts t) {f : Nat → α}
    (hp : p.Realizes f) (hq : q.Realizes f) : t.Realizes f := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨j, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨k, _, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h <;> simp_all only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq]
  obtain ⟨rfl, rfl⟩ := h
  have restore {β : Type} (xs : List β) (a n : Nat) :
      xs.take a ++ (xs.drop a).take n ++ (xs.drop a).drop n = xs := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  simpa only [restore] using paste hp hq

def refinements : List (CutTask α) → List (List (CutTask α))
  | [] => []
  | t :: ts => (cuts t).map (fun (p,q) => p :: q :: ts) ++ (refinements ts).map (t :: ·)

theorem refinement_sound {ts rs : List (CutTask α)} (h : rs ∈ refinements ts)
    {f : Nat → α} (valid : ∀ t ∈ rs, t.Realizes f) : ∀ t ∈ ts, t.Realizes f := by
  induction ts generalizing rs with
  | nil => simp
  | cons t ts ih =>
    rcases List.mem_append.mp h with here | later
    · obtain ⟨⟨p,q⟩, cut, rfl⟩ := List.mem_map.mp here
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact cuts_sound cut (valid _ (.head _)) (valid _ (.tail _ (.head _)))
      · exact valid _ (.tail _ (.tail _ hs))
    · obtain ⟨r, step, rfl⟩ := List.mem_map.mp later
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact valid _ (.head _)
      · exact ih step (fun v hv => valid _ (.tail _ hv)) _ hs

/-- The executable enumeration contains every proper pair of aligned
contracted subwords of positive weight. Offsets are measured independently. -/
theorem cuts_include {a x b : List (Token α)} {c y d : List (Token Nat)}
    (same : x.length = y.length) (nonempty : 0 < x.length)
    (proper : x.length < (a ++ x ++ b).length) (real : 0 < weight (mk x y)) :
    (parent a b c d, mk x y) ∈ cuts (mk (a ++ x ++ b) (c ++ y ++ d)) := by
  apply List.mem_flatMap.mpr
  refine ⟨a.length, List.mem_range.mpr (by simp; omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨c.length, List.mem_range.mpr (by simp; omega), List.mem_filterMap.mpr ?_⟩
  refine ⟨x.length-1, List.mem_range.mpr (by simp; omega), ?_⟩
  have len : x.length-1+1 = x.length := by omega
  simp only [len, List.append_assoc, List.take_left, List.drop_left]
  rw [show (List.take x.length (y ++ d)) = y from same ▸ List.take_left,
      show (List.drop x.length (y ++ d)) = d from same ▸ List.drop_left]
  simp [real, List.append_assoc] at proper ⊢
  exact proper

/-- Every proper witness edge leading to a real vertex is present in the
finite search. A symbolic hole leaf carries no vertex of the residual graph. -/
theorem witness_edge_in_cuts {t : CutTask α} {assign : Nat → α} {w u : FactorTree (Token α)}
    {path ctx} (outer : w.outer = t.outside) (inner : w.middle = t.inside.map (Token.relabel assign))
    (cut : FactorTree.cut w path = some (u,ctx)) (edge : path ≠ [])
    (vertex : 2 ≤ u.middle.length ∨ ∃ x, Token.atom x ∈ u.middle) :
    ∃ p q, (p,q) ∈ cuts t ∧ p.Realizes assign ∧ q.Realizes assign ∧ q.outside = u.outer := by
  have strict : u.outer.length < w.outer.length := by
    cases path with
    | nil => contradiction
    | cons dir ds =>
      cases w with
      | leaf => contradiction
      | join s l r =>
        have lp := outer_length_pos l
        have rp := outer_length_pos r
        cases dir <;> simp only [FactorTree.cut, Option.map_eq_some_iff] at cut <;>
          obtain ⟨⟨v,rest⟩, next, matchEq⟩ := cut <;> cases matchEq <;>
          have := FactorTree.cut_length_le next <;> simp only [FactorTree.outer, List.length_append] <;> omega
  obtain ⟨a,x,b,c,y,d,ho,hi,rfl,lookup,len,around,within⟩ := restrict_cut outer inner cut
  have pos : 0 < (mk u.outer y).weight := by
    rcases vertex with big | ⟨v,hv⟩
    · have lenEq := congrArg List.length lookup
      simp only [List.length_map] at lenEq
      simp only [weight]; omega
    · rw [← lookup] at hv
      obtain ⟨tok,member,eq⟩ := List.mem_map.mp hv
      cases tok with
      | hole => contradiction
      | atom i =>
        have used : i ∈ (mk u.outer y).slots := List.mem_filterMap.mpr ⟨_, member, rfl⟩
        have nonempty : 0 < (mk u.outer y).slots.length := List.length_pos_of_mem used
        have ly := outer_length_pos u
        simp only [weight]; omega
  refine ⟨parent a b c d, mk u.outer y, ?_, around, within, rfl⟩
  have task : t = mk (a ++ u.outer ++ b) (c ++ y ++ d) := by rw [← ho, ← hi]
  rw [task]
  apply cuts_include len (outer_length_pos u) _ pos
  rwa [← ho, ← outer]

def Regular (t : CutTask α) := t.outside.length = t.inside.length ∧ 0 < t.weight

private theorem cut_decomposition {t p q : CutTask α} (h : (p,q) ∈ cuts t) :
    ∃ a x b c y d, t = mk (a ++ x ++ b) (c ++ y ++ d) ∧
      p = parent a b c d ∧ q = mk x y ∧ 0 < x.length ∧ x.length = y.length ∧
      x.length < t.outside.length ∧ 0 < q.weight := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h <;> simp_all only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq]
  obtain ⟨rfl, rfl⟩ := h
  have guard : (decide (k+1 < t.outside.length) && decide (0 < (mk ((t.outside.drop i).take (k+1)) ((t.inside.drop j).take (k+1))).weight)) = true := by assumption
  obtain ⟨proper, real⟩ := Bool.and_eq_true_iff.mp guard
  have sizes := List.mem_range.mp hk
  have outerSize : ((t.outside.drop i).take (k+1)).length = k+1 := by simp; omega
  have innerSize : ((t.inside.drop j).take (k+1)).length = k+1 := by simp; omega
  refine ⟨_, _, _, _, _, _, ?_, rfl, rfl, by rw [outerSize]; omega, outerSize.trans innerSize.symm,
    by rw [outerSize]; exact of_decide_eq_true proper, of_decide_eq_true real⟩
  simp only [List.append_assoc, List.take_append_drop]

private theorem slotIds_lift (xs : List (Token Nat)) :
    slotIds (xs.map Token.liftHole) = slotIds xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih => cases v <;> simp_all [slotIds, Token.liftHole]

theorem split_weight {t p q : CutTask α} (regular : Regular t) (h : (p,q) ∈ cuts t) :
    Regular p ∧ Regular q ∧ p.weight + q.weight = t.weight := by
  obtain ⟨a,x,b,c,y,d,rfl,rfl,rfl,hx,same,proper,real⟩ := cut_decomposition h
  obtain ⟨equal, _⟩ := regular
  simp only [List.length_append] at equal proper
  have parentLen : (parent a b c d).outside.length = (parent a b c d).inside.length := by
    simp [parent]; omega
  have parentPos : 0 < (parent a b c d).weight := by
    simp [weight, parent]; omega
  refine ⟨⟨parentLen, parentPos⟩, ⟨same,real⟩, ?_⟩
  have joinSlots (left right : List (Token Nat)) :
      slotIds (left ++ right) = slotIds left ++ slotIds right := List.filterMap_append
  change (slotIds _).length + _ - 1 + ((slotIds y).length + y.length - 1) = (slotIds _).length + _ - 1
  simp only [parent, joinSlots, List.length_append, List.length_cons, List.length_map,
    show ∀ (ws : List (Token Nat)), slotIds (.hole 0 :: ws) = slotIds ws from fun _ => rfl, slotIds_lift]
  omega

theorem refinement_weight {ts rs : List (CutTask α)} (well : ∀ t ∈ ts, Regular t)
    (h : rs ∈ refinements ts) : (∀ t ∈ rs, Regular t) ∧ totalWeight rs = totalWeight ts := by
  induction ts generalizing rs with
  | nil => contradiction
  | cons t ts ih =>
    rcases List.mem_append.mp h with here | later
    · obtain ⟨⟨p,q⟩, cut, rfl⟩ := List.mem_map.mp here
      obtain ⟨hp,hq,cost⟩ := split_weight (well t (.head _)) cut
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hp, hq, fun u hu => well u (.tail _ hu)⟩
      · simp [totalWeight, ← Nat.add_assoc, cost]
    · obtain ⟨r, step, rfl⟩ := List.mem_map.mp later
      obtain ⟨good,cost⟩ := ih (fun u hu => well u (.tail _ hu)) step
      exact ⟨by simpa using And.intro (well t (.head _)) good,
        by simpa [totalWeight] using congrArg (t.weight + ·) cost⟩

def touches (t : CutTask α) (p : List (CutTask α)) : Bool :=
  p.any fun u => t.slots.any fun i => decide (i ∈ u.slots)

private theorem touches_iff {t : CutTask α} {p} :
    touches t p = true ↔ ∃ u ∈ p, ∃ i ∈ t.slots, i ∈ u.slots := by
  simp [touches]

/-- Merge all old parts meeting the new task, retaining isolated hole-only tasks. -/
def components : List (CutTask α) → List (List (CutTask α))
  | [] => []
  | t :: ts =>
    let ps := components ts
    (t :: (ps.filter (touches t)).flatten) :: ps.filter (fun p => !touches t p)

theorem component_mem {ts : List (CutTask α)} {x} :
    x ∈ (components ts).flatten ↔ x ∈ ts := by
  induction ts with
  | nil => simp [components]
  | cons t ts ih =>
    rw [List.mem_cons, ← ih]
    simp only [components, List.flatten_cons, List.mem_append, List.mem_cons, List.mem_flatten,
      List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ((rfl | ⟨p, ⟨hp, _⟩, hx⟩) | ⟨p, ⟨hp, _⟩, hx⟩)
      · exact .inl rfl
      all_goals exact .inr ⟨p, hp, hx⟩
    · rintro (rfl | ⟨p, hp, hx⟩)
      · exact .inl (.inl rfl)
      · cases ht : touches t p
        · exact .inr ⟨p, ⟨hp, ht⟩, hx⟩
        · exact .inl (.inr ⟨p, ⟨hp, ht⟩, hx⟩)

private theorem components_separate (ts : List (CutTask α)) :
    ∀ p ∈ components ts, ∀ q ∈ components ts, ∀ x ∈ p, ∀ y ∈ q,
      ∀ i ∈ x.slots, i ∈ y.slots → p = q := by
  induction ts with
  | nil => simp [components]
  | cons t ts ih =>
    let ps := components ts
    let merged := t :: (ps.filter (touches t)).flatten
    have no : ∀ q ∈ ps, touches t q = false → ∀ x ∈ merged, ∀ y ∈ q,
        ∀ i ∈ x.slots, i ∉ y.slots := by
      intro q hq clear x hx y hy i hix hiy
      rcases List.mem_cons.mp hx with rfl | tail
      · have := touches_iff.mpr (show ∃ y ∈ q, ∃ i ∈ x.slots, i ∈ y.slots from ⟨y, hy, i, hix, hiy⟩)
        simp_all
      · obtain ⟨p, linked, member⟩ := List.mem_flatten.mp tail
        obtain ⟨hp, meets⟩ := List.mem_filter.mp linked
        have eq := ih p hp q hq x member y hy i hix hiy
        simp_all
    intro p hp q hq x hx y hy i hix hiy
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · obtain ⟨hq, clear⟩ := List.mem_filter.mp hq
      exact False.elim (no q hq (by simpa using clear) x hx y hy i hix hiy)
    · obtain ⟨hp, clear⟩ := List.mem_filter.mp hp
      exact False.elim (no p hp (by simpa using clear) y hy x hx i hiy hix)
    · exact ih _ (List.mem_filter.mp hp).1 _ (List.mem_filter.mp hq).1 x hx y hy i hix hiy

theorem components_correct [Inhabited α] (ts : List (CutTask α)) :
    Feasible ts ↔ ∀ p ∈ components ts, Feasible p := by
  rw [← independent_parts (components ts) (components_separate ts)]
  simp only [Feasible, component_mem]

/-- Assign only slots occurring in this call. Repeated occurrences are
harmless because each full assignment is tested against all retained tasks. -/
def visitSlots (alphabet : List α) : List Nat → (Nat → α) → ((Nat → α) → Bool) → Bool
  | [], f, test => test f
  | i :: is, f, test => alphabet.any fun x =>
    visitSlots alphabet is (fun j => if j = i then x else f j) test

private theorem slot_sound {alphabet : List α} (ids : List Nat) (f : Nat → α) (test)
    (h : visitSlots alphabet ids f test = true) : ∃ g, test g = true := by
  induction ids generalizing f with
  | nil => exact ⟨_, h⟩
  | cons _ _ ih => obtain ⟨_, _, hi⟩ := List.any_eq_true.mp h; exact ih _ hi

private theorem slot_complete (alphabet : List α) (all : ∀ x, x ∈ alphabet)
    (ids : List Nat) (f goal : Nat → α) (test : (Nat → α) → Bool)
    (hit : test (fun i => if i ∈ ids then goal i else f i) = true) :
    visitSlots alphabet ids f test = true := by
  induction ids generalizing f with
  | nil => simpa [visitSlots] using hit
  | cons i is ih =>
    apply List.any_eq_true.mpr
    refine ⟨goal i, all _, ih _ ?_⟩
    have eq : (fun j => if j ∈ is then goal j else if j = i then goal i else f j) =
        (fun j => if j ∈ i :: is then goal j else f j) := by
      funext j
      by_cases same : j = i <;> by_cases inside : j ∈ is <;> simp_all
    simpa only [eq] using hit

def checkAt [DecidableEq α] (t : CutTask α) (f : Nat → α) : Bool :=
  visitFrontiers t.outside.length t.outside fun word => decide (word = t.inside.map (Token.relabel f))

theorem checkAt_correct [DecidableEq α] (t : CutTask α) (f : Nat → α) :
    checkAt t f = true ↔ t.Realizes f := by
  constructor
  · intro h
    obtain ⟨w, ho, hm⟩ := visit_sound _ _ _ h
    exact ⟨w, ho, of_decide_eq_true hm⟩
  · rintro ⟨w, ho, hm⟩
    unfold checkAt
    rw [← ho]
    exact visit_complete w _ (Nat.le_refl _) _ (decide_eq_true hm)

def direct (tasks : List (CutTask (Fin (n+1)))) : Bool :=
  visitSlots (List.finRange (n+1)) (tasks.flatMap slots) (fun _ => 0)
    (fun f => tasks.all (checkAt · f))

theorem direct_correct (tasks : List (CutTask (Fin (n+1)))) :
    direct tasks = true ↔ Feasible tasks := by
  constructor
  · intro h
    obtain ⟨f, valid⟩ := slot_sound _ _ _ h
    exact ⟨f, fun t ht => (checkAt_correct t f).mp (List.all_eq_true.mp valid _ ht)⟩
  · rintro ⟨f, valid⟩
    apply slot_complete _ (fun _ => List.mem_finRange _) _ _ f
    apply List.all_eq_true.mpr
    intro t ht
    apply (checkAt_correct t _).mpr
    apply (realizes_congr t (f := f) (g := _) _).mp (valid t ht)
    intro i hi
    simp [List.mem_flatMap.mpr (show ∃ a ∈ tasks, i ∈ a.slots from ⟨t, ht, hi⟩)]

inductive Within : Nat → List (CutTask α) → List (CutTask α) → Prop where
  | stop : Within k ts ts
  | step : mid ∈ refinements ts → Within k mid final → Within (k+1) ts final

theorem Within.sound {ts rs : List (CutTask α)} (path : Within k ts rs) (h : Feasible rs) :
    Feasible ts := by
  induction path with
  | stop => exact h
  | step cut _ ih => obtain ⟨f, valid⟩ := ih h; exact ⟨f, refinement_sound cut valid⟩

/-- Whether an absolute slot has some candidate letter shared by all the
tasks using it. This inexpensive necessary condition detects conflicting
singleton cuts before descending further. -/
def possible (ts : List (CutTask (Fin (n+1)))) : Bool :=
  (ts.flatMap slots).all fun i => (List.finRange (n+1)).any fun x =>
    ts.all fun t => decide (i ∉ t.slots ∨ Token.atom x ∈ t.outside)

theorem possible_of_feasible {ts : List (CutTask (Fin (n+1)))} (ok : Feasible ts) :
    possible ts = true := by
  obtain ⟨f, valid⟩ := ok
  apply List.all_eq_true.mpr
  intro i _
  apply List.any_eq_true.mpr
  refine ⟨f i, List.mem_finRange _, List.all_eq_true.mpr ?_⟩
  intro t ht
  apply decide_eq_true
  by_cases used : i ∈ t.slots
  · right
    obtain ⟨w, ho, hm⟩ := valid t ht
    obtain ⟨v, member, hv⟩ := List.mem_filterMap.mp used
    cases v with
    | hole => contradiction
    | atom j =>
      obtain rfl := Option.some.inj hv
      rw [← ho, w.middle_perm.mem_iff, hm]
      exact List.mem_map.mpr ⟨_, member, rfl⟩
  · exact .inl used

/-- A terminal prefix returns its decision immediately. Only undecided
prefixes generate another list of single-cut alternatives. -/
def scan (check : List (CutTask α) → Option Bool) : Nat → List (CutTask α) → Bool
  | 0, ts => (check ts).getD false
  | k+1, ts => match check ts with
    | some ans => ans
    | none => (refinements ts).any (scan check k)

private theorem scan_hit (check : List (CutTask α) → Option Bool) (k : Nat) (ts)
    (yes : scan check k ts = true) : ∃ rs, Within k ts rs ∧ check rs = some true := by
  induction k generalizing ts with
  | zero =>
    cases e : check ts with
    | none => simp [scan, e] at yes
    | some b => exact ⟨ts, .stop, by simpa [scan, e] using congrArg some yes⟩
  | succ k ih =>
    cases e : check ts with
    | some b => exact ⟨ts, .stop, by simpa [scan, e] using congrArg some yes⟩
    | none =>
      obtain ⟨mid, step, accepted⟩ := List.any_eq_true.mp (by simpa [scan,e] using yes)
      obtain ⟨rs, path, hit⟩ := ih _ accepted
      exact ⟨_, .step step path, hit⟩

private theorem scan_before (check : List (CutTask α) → Option Bool)
    {k ts rs} (path : Within k ts rs) (valid : Feasible rs) (hit : check rs = some true)
    (noFailure : ∀ mid, Within k ts mid → Feasible mid → check mid ≠ some false) :
    scan check k ts = true := by
  induction path with
  | @stop k start => cases k <;> simp [scan, hit]
  | @step ts mid k rs cut path ih =>
    have ok : Feasible ts := (Within.step cut path).sound valid
    cases e : check ts with
    | some ans =>
      cases ans
      · exact False.elim (noFailure ts .stop ok e)
      · simp [scan,e]
    | none =>
      simp only [scan,e]
      exact List.any_eq_true.mpr ⟨mid,cut,ih valid hit (fun p h => noFailure p (.step cut h))⟩

def cutBudget (N : Nat) := 6*((8*N).sqrt+1)

def balanced (N : Nat) (parts : List (List (CutTask α))) : Bool :=
  parts.all fun p => decide (totalWeight p ≤ 2*N/3)

def search : Nat → List (CutTask (Fin (n+1))) → Bool
  | 0, _ => false
  | fuel+1, ts =>
    let N := totalWeight ts
    if N ≤ 6 then direct ts else
    scan (fun rs =>
      if possible rs then
        let parts := components rs
        if balanced N parts then some (parts.all (search fuel)) else none
      else some false) (cutBudget N) ts

theorem search_sound (fuel : Nat) (ts : List (CutTask (Fin (n+1)))) :
    search fuel ts = true → Feasible ts := by
  induction fuel generalizing ts with
  | zero => simp [search]
  | succ fuel ih =>
    simp only [search]
    split
    · exact (direct_correct ts).mp
    · intro h
      obtain ⟨rs, path, yes⟩ := scan_hit _ _ _ h
      split at yes <;> try contradiction
      split at yes <;> try contradiction
      apply path.sound ∘ (components_correct rs).mpr
      intro p hp
      exact ih _ (List.all_eq_true.mp (Option.some.inj yes) p hp)

/-- Subproblems reached after an enumerated balanced refinement of these
specific roots. This excludes arbitrary forests with unbounded slot multiplicity. -/
inductive Descendant (roots : List (CutTask α)) : List (CutTask α) → Prop where
  | root : Descendant roots roots
  | child : Descendant roots ts → Within (cutBudget (totalWeight ts)) ts rs →
      balanced (totalWeight ts) (components rs) = true → p ∈ components rs → Descendant roots p

/-- The geometric obligation: a feasible large descendant admits a sequence
of named cuts within the numerical budget, still feasible and balanced. -/
def HasSeparators (roots : List (CutTask α)) : Prop :=
  ∀ ts, Descendant roots ts → 6 < totalWeight ts → Feasible ts →
    ∃ rs, Within (cutBudget (totalWeight ts)) ts rs ∧
      balanced (totalWeight ts) (components rs) = true ∧ Feasible rs

theorem search_complete {roots : List (CutTask (Fin (n+1)))} (sep : HasSeparators roots)
    (fuel : Nat) {ts} (desc : Descendant roots ts) (enough : totalWeight ts < fuel)
    (yes : Feasible ts) : search fuel ts = true := by
  induction fuel generalizing ts with
  | zero => omega
  | succ fuel ih =>
    simp only [search]
    split
    · exact (direct_correct _).mpr yes
    · obtain ⟨rs, path, balance, valid⟩ := sep _ desc (by omega) yes
      have allYes (parted) (steps : Within (cutBudget (totalWeight ts)) ts parted)
          (ok : Feasible parted) (bal : balanced (totalWeight ts) (components parted) = true) :
          (components parted).all (search fuel) = true := by
        apply List.all_eq_true.mpr
        intro p hp
        have small := of_decide_eq_true (List.all_eq_true.mp bal p hp)
        exact ih (.child desc steps bal hp) (by omega) ((components_correct parted).mp ok p hp)
      apply scan_before _ path valid
      · simp [possible_of_feasible valid, balance, allYes rs path valid balance]
      · intro mid steps ok
        simp only [possible_of_feasible ok, ite_true]
        split
        · rename_i bal
          simp [allYes mid steps ok bal]
        · simp

def recognize (xs ys : List (Fin (n+1))) : Bool :=
  let roots := [root xs, root ys]
  search (totalWeight roots+1) roots

theorem recognize_sound (xs ys : List (Fin (n+1))) (len : xs.length = ys.length)
    (yes : recognize xs ys = true) : ∃ l r : FactorTree (Fin (n+1)),
      l.outer = xs ∧ r.outer = ys ∧ l.middle = r.middle :=
  (commonMiddle_correct ..).mp ((root_correct xs ys len).mp (search_sound _ _ yes))

theorem recognize_correct (xs ys : List (Fin (n+1))) (len : xs.length = ys.length)
    (sep : HasSeparators [root xs, root ys]) :
    recognize xs ys = true ↔ ∃ l r : FactorTree (Fin (n+1)),
      l.outer = xs ∧ r.outer = ys ∧ l.middle = r.middle := by
  refine ⟨recognize_sound _ _ len, fun h => ?_⟩
  exact search_complete sep _ .root (Nat.lt_succ_self _)
    ((root_correct xs ys len).mpr ((commonMiddle_correct ..).mpr h))

/-- Membership in the product of two separable factors, in composition order.
The output of the first factor is the input of the second factor. -/
theorem recognize_two_factors (xs ys : List (Fin (n+1))) (len : xs.length = ys.length)
    (sep : HasSeparators [root xs, root ys]) :
    recognize xs ys = true ↔ ∃ l r : FactorTree (Fin (n+1)),
      l.outer = xs ∧ l.middle = r.outer ∧ r.middle = ys := by
  rw [recognize_correct xs ys len sep]
  constructor
  · rintro ⟨l,r,first,last,mid⟩
    obtain ⟨ho,hm⟩ := r.inverse_frontiers
    exact ⟨l,r.inverse,first,mid.trans ho.symm,hm.trans last⟩
  · rintro ⟨l,r,first,mid,last⟩
    obtain ⟨ho,hm⟩ := r.inverse_frontiers
    exact ⟨l,r.inverse,first,ho.trans last,mid.trans hm.symm⟩

end Recognition.CutTask
