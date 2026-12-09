module

public import SeparatorSearch

@[expose] public section
namespace Recognition
open FactorTree

/-- Real vertices of a residual binary certificate. A remaining join
contributes one, an ordinary leaf contributes one, and a symbolic hole none. -/
def realVertices : FactorTree (Token α) → Nat
  | .leaf (.atom _) => 1
  | .leaf (.hole _) => 0
  | .join _ l r => 1 + realVertices l + realVertices r

private def atoms (word : List (Token α)) :=
  word.countP fun v => match v with | .atom _ => true | .hole _ => false

private theorem vertices_identity (t : FactorTree (Token α)) :
    realVertices t + 1 = atoms t.middle + t.middle.length := by
  induction t with
  | leaf v => cases v <;> rfl
  | join s l r hl hr =>
    cases s <;> simp only [realVertices, middle, atoms, List.countP_append, List.length_append] at * <;> omega

theorem witness_weight {t : CutTask α} {f : Nat → α} {tree : FactorTree (Token α)}
    (inner : tree.middle = t.inside.map (Token.relabel f)) : realVertices tree = t.weight := by
  have eq (xs : List (Token Nat)) : atoms (xs.map (Token.relabel f)) = (CutTask.slotIds xs).length := by
    induction xs with
    | nil => rfl
    | cons v xs ih => cases v <;> simp_all [atoms, CutTask.slotIds, Token.relabel]
  have h := vertices_identity tree
  rw [inner, eq, List.length_map] at h
  change realVertices tree = (CutTask.slotIds t.inside).length + t.inside.length - 1
  omega

/-- A vertex separator divides the undeleted vertices into two bounded sides.
Close the separator under the matching involution. Outside this closure, keep
the original side. Inside it, put each matched leaf pair (or fixed internal
vertex) into its own color. Vertex numbers distinguish different pairs. -/
def separatorColor (S : List Nat) (mate : Nat → Nat) (side : Nat → Bool) (v : Nat) : Sum Bool Nat :=
  if v ∈ S ++ S.map mate then .inr (min v (mate v)) else .inl (side v)

/-- Turning a binary witness vertex separator into tree-edge cuts costs at
most six cuts per separator vertex. The result preserves every matching edge,
and all tree edges whose ends avoid the enlarged separator. Its color classes
have at most floor(2N/3) vertices, even when the separator contains a leaf. -/
theorem separator_to_cuts (V S : List Nat) (unique : V.Nodup) (large : 3 ≤ V.length)
    (mate : Nat → Nat) (invol : ∀ v, mate (mate v) = v) (side : Nat → Bool)
    (incident : Nat → List Edge) (degree : ∀ v, (incident v).length ≤ 3)
    (sides : ∀ b, (V.filter (fun v => decide (v ∉ S ∧ side v = b))).length ≤ 2*V.length/3)
    (matchSide : ∀ v, v ∉ S → mate v ∉ S → side v = side (mate v))
    (treeSide : ∀ u v e, e ∈ incident u → e ∈ incident v → u ∉ S → v ∉ S → side u = side v) :
    ∃ removed : List Edge, removed.length ≤ 6*S.length ∧
      (∀ v, separatorColor S mate side v = separatorColor S mate side (mate v)) ∧
      (∀ u v e, e ∈ incident u → e ∈ incident v → e ∉ removed →
        separatorColor S mate side u = separatorColor S mate side v) ∧
      ∀ c, (V.filter (fun v => decide (separatorColor S mate side v = c))).length ≤ 2*V.length/3 := by
  let enlarged := S ++ S.map mate
  have samePair (v : Nat) : v ∈ enlarged ↔ mate v ∈ enlarged := by
    have found (u : Nat) : u ∈ enlarged → mate u ∈ enlarged := by
      intro member
      rcases List.mem_append.mp member with member | linked
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨u, member, rfl⟩)
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp linked
        exact List.mem_append_left _ (by simpa only [invol] using hw)
    exact ⟨found v, fun h => invol v ▸ found _ h⟩
  have clear (v : Nat) (h : v ∉ enlarged) : v ∉ S := fun mem => h (List.mem_append_left _ mem)
  refine ⟨enlarged.flatMap incident, ?_, ?_, ?_, ?_⟩
  · have bound (xs : List Nat) : (xs.flatMap incident).length ≤ 3*xs.length := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := degree x; omega
    have total : enlarged.length = 2*S.length := by simp [enlarged, Nat.two_mul]
    have h := bound enlarged
    rw [total] at h
    omega
  · intro v
    by_cases h : v ∈ enlarged
    · simp only [separatorColor, show mate v ∈ S ++ S.map mate from (samePair v).mp h, show v ∈ S ++ S.map mate from h, ite_true, invol, Nat.min_comm]
    · have hm : mate v ∉ enlarged := fun hm => h ((samePair v).mpr hm)
      simp only [separatorColor, show v ∉ S ++ S.map mate from h,
        show mate v ∉ S ++ S.map mate from hm, ite_false, matchSide v (clear _ h) (clear _ hm)]
  · intro u v e hu hv kept
    have a : u ∉ enlarged := fun mem => kept (List.mem_flatMap.mpr ⟨_,mem,hu⟩)
    have b : v ∉ enlarged := fun mem => kept (List.mem_flatMap.mpr ⟨_,mem,hv⟩)
    simp only [separatorColor, show u ∉ S ++ S.map mate from a, show v ∉ S ++ S.map mate from b,
      ite_false, treeSide u v e hu hv (clear _ a) (clear _ b)]
  · intro c
    cases c with
    | inl b =>
      apply Nat.le_trans _ (sides b)
      apply List.Nodup.length_le_of_subset (unique.filter _)
      intro v member
      obtain ⟨hv, hc⟩ := List.mem_filter.mp member
      have col := of_decide_eq_true hc
      unfold separatorColor at col
      split at col
      · contradiction
      · rename_i outside
        exact List.mem_filter.mpr ⟨hv, decide_eq_true ⟨clear _ outside, Sum.inl.inj col⟩⟩
    | inr a =>
      have pair : (V.filter (fun v => decide (separatorColor S mate side v = Sum.inr a))).length ≤
          [a, mate a].length := by
        apply List.Nodup.length_le_of_subset (unique.filter _)
        intro v member
        have col := of_decide_eq_true (List.mem_filter.mp member).2
        unfold separatorColor at col
        split at col
        · have eq := Sum.inr.inj col
          by_cases less : v ≤ mate v
          · rw [Nat.min_eq_left less] at eq; simp [eq]
          · rw [Nat.min_eq_right (by omega)] at eq
            have right := congrArg mate eq
            rw [invol] at right
            simp [right]
        · contradiction
      simp only [List.length_cons, List.length_nil] at pair
      omega

namespace CutTask

theorem components_perm (ts : List (CutTask α)) : (components ts).flatten.Perm ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    let ps := components ts
    have keep := (List.filter_append_perm (touches t) ps).flatten
    simp only [List.flatten_append] at keep
    exact (keep.trans ih).cons t

private theorem monochrome {C : Type u} (ts : List (CutTask α)) (color : CutTask α → C)
    (edge : ∀ t ∈ ts, ∀ u ∈ ts, ∀ i ∈ t.slots, i ∈ u.slots → color t = color u) :
    ∀ p ∈ components ts, ∀ t ∈ p, ∀ u ∈ p, color t = color u := by
  induction ts with
  | nil => simp [components]
  | cons v ts ih =>
    have prev := ih (fun t ht u hu => edge t (.tail _ ht) u (.tail _ hu))
    have inOld {p} (hp : p ∈ components ts) {u} (hu : u ∈ p) : u ∈ ts :=
      component_mem.mp (List.mem_flatten.mpr ⟨p,hp,hu⟩)
    have uniform (x) (hx : x ∈ v :: ((components ts).filter (touches v)).flatten) : color v = color x := by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · obtain ⟨q, hq, xq⟩ := List.mem_flatten.mp hx
        obtain ⟨old, meet⟩ := List.mem_filter.mp hq
        obtain ⟨y, yq, hy⟩ := List.any_eq_true.mp meet
        obtain ⟨i, hi, hiy⟩ := List.any_eq_true.mp hy
        exact (edge v (.head _) y (.tail _ (inOld old yq)) i hi (of_decide_eq_true hiy)).trans (prev q old y yq x xq)
    intro p hp t ht u hu
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (uniform t ht).symm.trans (uniform u hu)
    · exact prev p (List.mem_filter.mp hp).1 t ht u hu

/-- Hole-only tasks cannot merge with any other task, including an identical
copy of the same hole-only word. -/
theorem isolated_empty_slots {ts : List (CutTask α)} {p} (hp : p ∈ components ts)
    {t} (ht : t ∈ p) (empty : t.slots = []) : p = [t] := by
  induction ts generalizing p t with
  | nil => contradiction
  | cons v ts ih =>
    rcases List.mem_cons.mp hp with rfl | old
    · rcases List.mem_cons.mp ht with rfl | ht
      · have absent (q : List (CutTask α)) : touches t q = false := by simp [touches, empty]
        simp [absent]
      · obtain ⟨q, attached, member⟩ := List.mem_flatten.mp ht
        obtain ⟨prev, connected⟩ := List.mem_filter.mp attached
        have eq := ih prev member empty
        simp [touches,eq,empty] at connected
    · exact ih (List.mem_filter.mp old).1 ht empty

/-- A balanced coloring of the witness fragments suffices for the actual
component test. Weights in a color class count task occurrences with multiplicity. -/
theorem balanced_of_coloring {C : Type u} [DecidableEq C] (N : Nat) (ts : List (CutTask α)) (color : CutTask α → C)
    (edge : ∀ t ∈ ts, ∀ u ∈ ts, ∀ i ∈ t.slots, i ∈ u.slots → color t = color u)
    (isolated : ∀ t ∈ ts, t.slots = [] → t.weight ≤ 2*N/3)
    (budget : ∀ c, totalWeight (ts.filter (fun t => decide (t.slots ≠ [] ∧ color t = c))) ≤ 2*N/3) :
    balanced N (components ts) = true := by
  have mono := monochrome ts color edge
  have partLe (ps : List (List (CutTask α))) (p : List (CutTask α)) (hp : p ∈ ps) (f : CutTask α → Bool) :
      totalWeight (p.filter f) ≤ totalWeight (ps.flatten.filter f) := by
    induction ps with
    | nil => contradiction
    | cons a ps ih =>
      simp only [List.flatten_cons, List.filter_append, totalWeight, List.map_append, List.sum_append_nat]
      rcases List.mem_cons.mp hp with rfl | later
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  cases p with
  | nil => exact Nat.zero_le _
  | cons t rest =>
    by_cases empty : t.slots = []
    · have alone := isolated_empty_slots hp (.head _) empty
      obtain rfl := (List.cons.inj alone).2
      simpa [totalWeight] using isolated t (component_mem.mp (List.mem_flatten.mpr ⟨_,hp,.head _⟩)) empty
    let f := fun u => decide (u.slots ≠ [] ∧ color u = color t)
    have live (u) (hu : u ∈ t :: rest) : u.slots ≠ [] := by
      intro gone
      have alone := isolated_empty_slots hp hu gone
      have eq := (List.cons.inj alone).1
      exact empty (eq ▸ gone)
    have same : (t :: rest).filter f = t :: rest := List.filter_eq_self.mpr
      (fun u hu => decide_eq_true ⟨live u hu, mono _ hp u hu t (.head _)⟩)
    have equal := (((components_perm ts).filter f).map weight).sum_nat
    have w := partLe _ _ hp f
    rw [same] at w
    exact Nat.le_trans w (Nat.le_trans (Nat.le_of_eq equal) (budget (color t)))

end CutTask
end Recognition
