module

public import OrdinaryCounts
public import BoundaryPatterns

@[expose] public section

/-! End-to-end enumeration in ordinary one-line notation. -/
namespace LocalFlips

def valueBlock (v : Filling) (m : Nat) : Cell → List Nat
  | .first => List.range' 1 v.first
  | .inner i => List.range' (start (widths v m) i) (v.weight (.inner i))
  | .last => List.range' (start (widths v m) (m+1)) v.last

def oneLine (m : Nat) (target : List Nat) (v : Filling) := cellWord (valueBlock v m) target

private theorem block_length (v : Filling) (m : Nat) (k : Cell) :
    (valueBlock v m k).length = v.weight k := by cases k <;> simp [valueBlock, Filling.weight]

private theorem unframe (f : Cell → List Nat) (w : List Nat) :
    cellWord f w = f .first ++ w.flatMap (fun i => f (.inner i)) ++ f .last := by
  simp [cellWord, frameLabels, List.flatMap_map, List.append_assoc]

private theorem identity_mem {i m : Nat} : i ∈ identityWord m ↔ 0 < i ∧ i ≤ m := by
  simp only [identityWord, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · intro ⟨h,j⟩; exact ⟨i-1, by omega, by omega⟩

private theorem start_sum (w : Nat → Nat) (i : Nat) :
    start w i = ((List.range i).map w).sum := by
  induction i with
  | zero => rfl
  | succ i ih => simp [start, List.range_succ, ih]

private theorem inner_width (v : Filling) {m i : Nat} (len : v.inner.length = m)
    (hi : i ∈ identityWord m) : widths v m i = v.weight (.inner i) := by
  obtain ⟨hp,hm⟩ := identity_mem.mp hi
  have inside : i-1 < v.inner.length := by omega
  simp [widths, Filling.weight, Nat.ne_of_gt hp, show i ≠ m+1 by omega, inside]

private theorem start_last (v : Filling) {m : Nat} (len : v.inner.length = m) :
    start (widths v m) (m+1) = v.first + 1 + v.inner.sum := by
  have inner : (identityWord m).map (widths v m) = v.inner := by
    apply List.ext_getElem
    · simp [identityWord, len]
    · intro i h h'
      have bound : i < m := by omega
      have hi : i+1 ∈ identityWord m := identity_mem.mpr (by omega)
      simp [identityWord, inner_width v len hi, Filling.weight, h']
  rw [start_sum, List.range_succ_eq_map]
  change widths v m 0 + ((identityWord m).map (widths v m)).sum = _
  simp [inner, widths]

private theorem padded_eq (v : Filling) {m : Nat} {p : List Nat} (len : v.inner.length = m)
    (valid : ∀ i ∈ p, i ∈ identityWord m) :
    paddedWord m p v = 0 :: (oneLine m p v ++ [v.size+1]) := by
  have middle : p.flatMap (fun i => List.range' (start (widths v m) i) (widths v m i)) =
      p.flatMap (fun i => valueBlock v m (.inner i)) := by
    induction p with
    | nil => rfl
    | cons a p ih =>
      simp only [List.flatMap_cons, valueBlock, inner_width v len (valid a (.head _)),
        ih (fun i hi => valid i (.tail _ hi))]
  have last : List.range' (start (widths v m) (m+1)) (v.last+1) =
      valueBlock v m .last ++ [v.size+1] := by
    rw [List.range'_1_concat]
    simp [valueBlock, start_last v len, Filling.size]; omega
  simp only [paddedWord, writeBlocks, labels, List.flatMap_cons, List.flatMap_append,
    oneLine, unframe, ← List.append_assoc]
  rw [middle, show widths v m (m+1) = v.last+1 by simp [widths], last]
  simp [start, widths, List.range'_succ, valueBlock, List.append_assoc]

private theorem write_identity (w : Nat → Nat) (n : Nat) :
    writeBlocks w (List.range n) = List.range' 0 (start w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ]
    change (List.range n ++ [n]).flatMap _ = _
    rw [List.flatMap_append]
    simp only [List.flatMap_singleton]
    change writeBlocks w (List.range n) ++ List.range' (start w n) (w n) = _
    rw [ih]
    simpa only [Nat.zero_add, start] using (List.range'_append_1 (s := 0) (m := start w n) (n := w n))

private theorem labels_identity (n : Nat) : labels n (identityWord n) = List.range (n+2) := by
  rw [List.range_succ (n := n+1), List.range_succ_eq_map]
  rfl

private theorem oneLine_source (v : Filling) {m : Nat} (len : v.inner.length = m) :
    oneLine m (identityWord m) v = identityWord v.size := by
  have h := padded_eq v len (p := identityWord m) (fun _ hi => hi)
  simp only [paddedWord, labels_identity, write_identity] at h
  have total : start (widths v m) (m+2) = v.size + 2 := by
    change start (widths v m) (m+1) + widths v m (m+1) = _
    rw [start_last v len]
    simp [widths, Filling.size]; omega
  rw [total, ← List.range_eq_range', ← labels_identity] at h
  exact List.append_cancel_right (List.cons.inj h).2.symm

def fromBlocks (m : Nat) (f : Cell → List Nat) : Filling :=
  ⟨(f .first).length, (identityWord m).map (fun i => (f (.inner i)).length), (f .last).length⟩

private theorem from_shape (m : Nat) (f : Cell → List Nat) : (fromBlocks m f).inner.length = m := by
  simp [fromBlocks, identityWord]

private theorem from_size (m : Nat) (f : Cell → List Nat) :
    (fromBlocks m f).size = (cellWord f (identityWord m)).length := by
  simp [fromBlocks, Filling.size, unframe, List.length_flatMap, Nat.add_assoc]

private theorem same_pieces {α β : Type} {f g : α → List β} (l : List α)
    (lengths : ∀ a ∈ l, (f a).length = (g a).length) (whole : l.flatMap f = l.flatMap g) :
    ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have eq := congrArg (List.take (f a).length) whole
    simp only [List.flatMap_cons, List.take_left] at eq
    rw [lengths a (.head _), List.take_left] at eq
    have tail : l.flatMap f = l.flatMap g := by
      simp only [List.flatMap_cons, eq] at whole
      exact List.append_cancel_left whole
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact eq
    · exact ih (fun z hz => lengths z (.tail _ hz)) tail _ hb

private theorem from_weight (m : Nat) (f : Cell → List Nat) (k : Cell)
    (hk : k ∈ frameLabels (identityWord m)) : (fromBlocks m f).weight k = (f k).length := by
  cases k with
  | first | last => rfl
  | inner i =>
    have hi : i ∈ identityWord m := by simpa [frameLabels] using hk
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp hi
    have hj := List.mem_range.mp b
    simp [fromBlocks, Filling.weight, identityWord, hj]

private theorem frame_perm {a b : List Nat} (h : a.Perm b) : (frameLabels a).Perm (frameLabels b) :=
  ((h.map Cell.inner).append_right _).cons _

private theorem cell_perm (f : Cell → List Nat) {a b : List Nat} (h : a.Perm b) :
    (cellWord f a).Perm (cellWord f b) := (frame_perm h).flatMap_right f

private theorem oneLine_of_source {m n : Nat} {p : List Nat} (perm : (identityWord m).Perm p)
    (f : Cell → List Nat) (source : cellWord f (identityWord m) = identityWord n) :
    oneLine m p (fromBlocks m f) = cellWord f p := by
  let v := fromBlocks m f
  have size : v.size = n := by rw [from_size, source]; simp [identityWord]
  have std := (oneLine_source v (from_shape m f)).trans (congrArg identityWord size)
  have eq := same_pieces (f := valueBlock v m) (g := f) (frameLabels (identityWord m))
    (fun k hk => (block_length _ _ _).trans (from_weight _ _ _ hk)) (std.trans source.symm)
  apply congrArg List.flatten
  exact List.map_eq_map_iff.mpr (fun k hk => eq k ((frame_perm perm).mem_iff.mpr hk))

def ordinaryWords (n m : Nat) (p : List Nat) := (profiles n m).map (oneLine m p)

/-- A duplicate-free list of exactly the ordinary length-n permutations of index three in the box. -/
def EnumeratesIndexThree (r c m : Nat) (p : List Nat) : Prop :=
  ∀ n, 0 < n → let words := ordinaryWords n m p
    words.Nodup ∧ words.length = binomial (n+1) (m+1) ∧
    ∀ ys, ys ∈ words ↔ (identityWord n).Perm ys ∧ HasRunBounds r c (identityWord n) ys ∧
      ThreeRound (identityWord n) ys ∧ ¬ TwoRound (identityWord n) ys

private theorem enumerate_box {r c m : Nat} {p : List Nat}
    (perm : (identityWord m).Perm p) (count : CountsBoundary m p)
    (distinct : distinctBoundaryWords m p)
    (support : ∀ wt, (¬ WeakTwo (filled wt (identityWord m)) (filled wt p)) ↔
      ∀ x ∈ identityWord m, wt (.inner x) ≠ 0)
    (frames : ∀ {xs ys}, xs.Nodup → ys.Nodup → (HasRunBounds r c xs ys ↔
      ∃ f, cellWord f (identityWord m) = xs ∧ cellWord f p = ys))
    (upper : ∀ {xs ys}, xs.Nodup → ys.Nodup → xs ≠ [] → HasRunBounds r c xs ys →
      ¬ WeakTwo xs ys → ThreeRound xs ys ∧ ¬ TwoRound xs ys) : EnumeratesIndexThree r c m p := by
  intro n hn
  have nx : (identityWord n).Nodup := by
    have h := List.nodup_range (n := n+1)
    rw [List.range_succ_eq_map] at h
    exact (List.nodup_cons.mp h).2
  have ne : identityWord n ≠ [] := by simp [identityWord]; omega
  obtain ⟨_,length,mem⟩ := count n
  refine ⟨?_, by simpa [ordinaryWords] using length, ?_⟩
  · have padded := List.pairwise_map.mp (distinct n).1
    apply List.pairwise_map.mpr
    apply padded.imp_of_mem
    intro a b ha hb different eq
    obtain ⟨sa,la,_⟩ := (mem a).mp ha
    obtain ⟨sb,lb,_⟩ := (mem b).mp hb
    apply different
    have valid := fun i (hi : i ∈ p) => perm.mem_iff.mpr hi
    rw [padded_eq a la valid, padded_eq b lb valid, sa, sb, eq]
  · intro ys
    change ys ∈ (profiles n m).map _ ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨size,shape,fails⟩ := (mem v).mp hv
      let f := valueBlock v m
      have src : cellWord f (identityWord m) = identityWord n :=
        (oneLine_source _ shape).trans (congrArg identityWord size)
      have per := cell_perm f perm
      rw [src] at per
      have ny := per.nodup nx
      have box := (frames nx ny).mpr ⟨f,src,rfl⟩
      have neg : ¬ WeakTwo (identityWord n) (cellWord f p) := by
        rw [← src]
        intro h
        have bad := (named_iff_copies f perm (src ▸ nx)).mp h
        have weights : (fun k => (f k).length) = v.weight := funext (block_length v m)
        exact fails (by simpa only [weights] using bad)
      exact ⟨per,box,upper nx ny ne box neg⟩
    · rintro ⟨per,box,_,noTwo⟩
      obtain ⟨f,src,dst⟩ := (frames nx (per.nodup nx)).mp box
      let v := fromBlocks m f
      have size : v.size = n := by rw [from_size, src]; simp [identityWord]
      have neg : ¬ WeakTwo (cellWord f (identityWord m)) (cellWord f p) := by
        rw [src,dst,weak_iff_two ne]; exact noTwo
      have occupied := (support _).mp (fun h => neg ((named_iff_copies f perm (src ▸ nx)).mpr h))
      refine ⟨v,(mem v).mpr ⟨size, from_shape m f, (support _).mpr ?_⟩,
        (oneLine_of_source perm f src).trans dst⟩
      intro x hx
      rw [from_weight m f (.inner x) (by simp [frameLabels,hx])]
      exact occupied x hx

theorem enumerate_three_eight : EnumeratesIndexThree 3 8 22 core22 :=
  enumerate_box (by decide +kernel) count_three_eight ordinary_three_eight boundary_three_eight
    box38_frames (fun nx ny ne box h =>
      (three_eight_index_three nx ny ne box).mpr ((three_eight_pattern nx ny box).mp h))

theorem enumerate_four_five : EnumeratesIndexThree 4 5 18 core18 :=
  enumerate_box (by decide +kernel) count_four_five ordinary_four_five boundary_four_five
    box45_frames (fun nx ny ne box h =>
      (four_five_index_three nx ny ne box).mpr ((four_five_pattern nx ny box).mp h))

#print axioms enumerate_three_eight
#print axioms enumerate_four_five

end LocalFlips
