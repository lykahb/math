import Round

/-! A complete search over common middle orders by inserting one letter at a time. -/
namespace LocalFlips

private theorem restricted_filter {xs ys : List Nat} (h : Restricted xs ys) (p : Nat → Bool) :
    Restricted (xs.filter p) (ys.filter p) := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, rfl⟩
  induction h with
  | leaf x =>
    cases hx : p x
    · simp [hx, Restricted]
    · simp only [List.filter_cons, hx, List.filter_nil, ite_true]
      exact Or.inr (.leaf x)
  | keep _ _ hl hr => simpa only [List.filter_append] using (restricted_join hl hr).1
  | swap _ _ hl hr => simpa only [List.filter_append] using (restricted_join hl hr).2

theorem TwoRound.filter_of_nonempty {xs ys : List Nat} (h : TwoRound xs ys) (p : Nat → Bool)
    (nonempty : xs.filter p ≠ []) : TwoRound (xs.filter p) (ys.filter p) := by
  obtain ⟨mid, l, r⟩ := h
  rcases restricted_filter (Or.inr l) p with ⟨he, _⟩ | hl
  · exact False.elim (nonempty he)
  rcases restricted_filter (Or.inr r) p with ⟨he, _⟩ | hr
  · have hp := hl.perm.length_eq
    rw [he] at hp
    exact False.elim (nonempty (List.length_eq_zero_iff.mp hp))
  exact ⟨_, hl, hr⟩

private def splitTest (child : List Nat → List Nat → Bool) (xs ys : List Nat) : Bool :=
  (List.range (xs.length - 1)).any fun i =>
    let k := i + 1
    let left := xs.take k
    let right := xs.drop k
    let j := xs.length - k
    (child left (ys.take k) && child right (ys.drop k)) ||
    (child left (ys.drop j) && child right (ys.take j))

/-- Necessary tests for a round. Running out of depth accepts the candidate. -/
private def possible : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | depth + 1, xs, ys =>
    xs.all (fun a => ys.contains a) &&
      (decide (xs.length ≤ 1) || splitTest (possible depth) xs ys)

private theorem split_join {a b c d : List Nat} {f : List Nat → List Nat → Bool}
    (ha : 0 < a.length) (hc : 0 < c.length) (hab : a.length = b.length)
    (hcd : c.length = d.length) (hl : f a b = true) (hr : f c d = true) :
    splitTest f (a ++ c) (b ++ d) = true ∧ splitTest f (a ++ c) (d ++ b) = true := by
  have hi : a.length - 1 ∈ List.range ((a ++ c).length - 1) := by
    simp only [List.mem_range, List.length_append]
    omega
  have hk : a.length - 1 + 1 = a.length := by omega
  have hb₁ : (b ++ d).take a.length = b := by simp [hab]
  have hb₂ : (b ++ d).drop a.length = d := by simp [hab]
  have hd₁ : (d ++ b).take c.length = d := by simp [hcd]
  have hd₂ : (d ++ b).drop c.length = b := by simp [hcd]
  constructor <;> apply List.any_eq_true.mpr <;> refine ⟨_, hi, ?_⟩ <;>
    simp [hk, List.length_append, hb₁, hb₂, hd₁, hd₂, hl, hr]

private theorem possible_of_round {xs ys : List Nat} (depth : Nat) (h : OneRound xs ys) :
    possible depth xs ys = true := by
  induction depth generalizing xs ys with
  | zero => rfl
  | succ depth ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr (fun a ha => List.contains_iff_mem.mpr (h.perm.mem_iff.mp ha)), ?_⟩
    cases h with
    | leaf => rfl
    | keep l r => exact Bool.or_eq_true_iff.mpr (Or.inr
        (split_join l.positive r.positive l.perm.length_eq r.perm.length_eq (ih l) (ih r)).1)
    | swap l r => exact Bool.or_eq_true_iff.mpr (Or.inr
        (split_join l.positive r.positive l.perm.length_eq r.perm.length_eq (ih l) (ih r)).2)

private def insertions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | a :: rest => (x :: a :: rest) :: (insertions x rest).map (a :: ·)

private theorem insertions_split (x : Nat) (pre post : List Nat) :
    pre ++ x :: post ∈ insertions x (pre ++ post) := by
  induction pre with
  | nil => cases post <;> simp [insertions]
  | cons a pre ih => simp [insertions, ih]

private theorem recover_insertion {m : List Nat} {x : Nat} (nd : m.Nodup) (mem : x ∈ m) :
    m ∈ insertions x (m.filter (· != x)) := by
  obtain ⟨pre, post, rfl, hp⟩ := List.eq_append_cons_of_mem mem
  obtain ⟨_, hpost, _⟩ := List.nodup_append.mp nd
  have hq := (List.nodup_cons.mp hpost).1
  simpa [List.filter_bne_eq_self_of_not_mem hp, List.filter_bne_eq_self_of_not_mem hq]
    using insertions_split x pre post

private def candidates : List Nat → List Nat → List (List Nat)
  | [], _ => [[]]
  | x :: rest, target =>
    let smaller := candidates rest (target.filter (· != x))
    let source := x :: rest
    (smaller.flatMap (insertions x)).filter fun m =>
      possible source.length source m && possible source.length target m

private theorem candidates_complete {xs ys m : List Nat} (nd : xs.Nodup)
    (h₁ : Restricted xs m) (h₂ : Restricted ys m) : m ∈ candidates xs ys := by
  induction xs generalizing m ys with
  | nil =>
    rcases h₁ with ⟨_, rfl⟩ | h
    · simp [candidates]
    · have := h.positive
      simp at this
  | cons x rest ih =>
    rcases h₁ with ⟨h, _⟩ | h₁
    · cases h
    rcases h₂ with ⟨_, hm⟩ | h₂
    · have hp := h₁.perm.length_eq
      simp [hm] at hp
    obtain ⟨hx, hrest⟩ := List.nodup_cons.mp nd
    let p := fun a : Nat => a != x
    have hl : Restricted rest (m.filter p) := by
      simpa [p, List.filter_bne_eq_self_of_not_mem hx] using
        restricted_filter (Or.inr h₁) p
    have hr := restricted_filter (Or.inr h₂) p
    have hs := ih hrest hl hr
    have hm := recover_insertion (nd.perm h₁.perm) (h₁.perm.mem_iff.mp (.head _))
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hs, hm⟩,
      Bool.and_eq_true_iff.mpr ⟨possible_of_round _ h₁, possible_of_round _ h₂⟩⟩

/-- Check a property on every candidate for the common middle order. -/
def allMiddles (xs ys : List Nat) (test : List Nat → Bool) : Bool :=
  (candidates xs ys).all test

theorem projected_middle_passes {xs ys m : List Nat} (nd : xs.Nodup)
    (left : OneRound xs m) (right : OneRound m ys) (select : Nat → Bool)
    (test : List Nat → Bool)
    (checked : allMiddles (xs.filter select) (ys.filter select) test = true) :
    test (m.filter select) = true :=
  List.all_eq_true.mp checked _ (candidates_complete (nd.filter _)
    (restricted_filter (Or.inr left) select) (restricted_filter (Or.inr right.symm) select))

def modThirteen : List Nat := (identityWord 12).map fun i => (5 * i) % 13

private theorem empty_search_rules_out {xs ys : List Nat} (nd : xs.Nodup)
    (hempty : candidates xs ys = []) : ¬ TwoRound xs ys := by
  rintro ⟨m, h₁, h₂⟩
  have hm := candidates_complete nd (Or.inr h₁) (Or.inr h₂.symm)
  simp [hempty] at hm

theorem modThirteen_excluded : ¬ TwoRound (identityWord 12) modThirteen := by
  apply empty_search_rules_out (by decide)
  native_decide

#print axioms modThirteen_excluded

end LocalFlips
