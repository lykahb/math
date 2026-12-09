module

public import RunBox
public import BoundaryInflation

@[expose] public section

/-! The relative forbidden-pattern theorem on two ordinary run-bounded orders. -/
namespace LocalFlips

/-- A choice of letters followed by a relabeling. Distinctness of the smaller
orders makes the relabeling injective on the selected letters. -/
def Exhibits (xs ys a b : List Nat) : Prop :=
  ∃ pick : Nat → Option Nat, xs.filterMap pick = a ∧ ys.filterMap pick = b

def frameLabels (w : List Nat) := Cell.first :: (w.map Cell.inner ++ [Cell.last])

private theorem frame_flat (f : Cell → List α) (w : List Nat) :
    (frameLabels w).flatMap f = f .first ++ w.flatMap (fun i => f (.inner i)) ++ f .last := by
  simp [frameLabels, List.flatMap_map, List.append_assoc]

def colCoords (r c : Nat) :=
  (List.finRange c).flatMap fun j => (List.finRange r).map fun i => (i,j)

def rowCoords (r c : Nat) :=
  (List.finRange r).flatMap fun i => (List.finRange c).map fun j => (i,j)

private theorem col_flat {r c} (g : Fin r → Fin c → List Nat) :
    columnOrder g = (colCoords r c).flatMap (fun ij => g ij.1 ij.2) := by
  simp [columnOrder, colCoords, List.flatMap_assoc, List.flatMap_map]

private theorem row_flat {r c} (g : Fin r → Fin c → List Nat) :
    rowOrder g = (rowCoords r c).flatMap (fun ij => g ij.1 ij.2) := by
  simp [rowOrder, rowCoords, List.flatMap_assoc, List.flatMap_map]

def coord (r c m : Nat) [NeZero r] [NeZero c] (k : Cell) : Fin r × Fin c :=
  let t := match k with | .first => 0 | .inner i => i | .last => m+1
  (Fin.ofNat r t, Fin.ofNat c (t/r))

def readCopy (f : Cell → List Nat) (z : Cell × Nat) := (f z.1)[z.2]?.getD 0

private theorem read_block (f : Cell → List Nat) (k : Cell) :
    (copies (fun t => (f t).length) k).map (readCopy f) = f k := by
  have blocks : copies (fun t => (f t).length) k = (List.range (f k).length).map (k, ·) := by
    cases h : (f k).length <;> simp [copies, h, List.range_succ_eq_map, Function.comp_def]
  rw [blocks]
  apply List.ext_getElem
  · simp
  · intro i _ hi; simp [readCopy, hi]

private theorem read_filled (f : Cell → List Nat) (w : List Nat) :
    (filled (fun t => (f t).length) w).map (readCopy f) = (frameLabels w).flatMap f := by
  simp [filled, frame_flat, List.map_flatMap, read_block]

private theorem filterMap_congr_mem (w : List α) {f g : α → Option β}
    (eq : ∀ a ∈ w, f a = g a) : w.filterMap f = w.filterMap g := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.filterMap_cons, eq a (.head _), ih (fun x hx => eq x (.tail _ hx))]

private theorem toList_flatMap (w : List α) (f : α → Option β) :
    w.flatMap (fun x => (f x).toList) = w.filterMap f := by
  induction w with
  | nil => rfl
  | cons a w ih => cases h : f a <;> simp [h, ih]

/-- Pull a choice of copy labels back to the actual letters of an arbitrary grid. -/
private theorem pull_selection {α : Type} [Inhabited α] (f : α → Nat) (u v : List α)
    (uv : u.Perm v) (nd : (u.map f).Nodup) (p : α → Option β) :
    ∃ pick : Nat → Option β, (u.map f).filterMap pick = u.filterMap p ∧
      (v.map f).filterMap pick = v.filterMap p := by
  let back := fun y => u[(u.map f).idxOf y]?.getD default
  have retract (x) (hx : x ∈ u) : back (f x) = x := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have bound : i < (u.map f).length := by simpa using hi
    have atIndex := nd.idxOf_getElem i bound
    simp only [List.getElem_map] at atIndex
    simp [back, atIndex, hi]
  refine ⟨fun y => p (back y), ?_, ?_⟩
  · rw [List.filterMap_map]; apply filterMap_congr_mem
    intro a ha; simp [retract a ha]
  · rw [List.filterMap_map]; apply filterMap_congr_mem
    intro a ha; simp [retract a (uv.mem_iff.mpr ha)]

def pickCore : Cell × Nat → Option Nat
  | (.inner x, 0) => some x
  | _ => none

private theorem pick_filled (wt : Cell → Nat) (w : List Nat) (pos : ∀ x ∈ w, wt (.inner x) ≠ 0) :
    (filled wt w).filterMap pickCore = w := by
  have block (k : Cell) : (copies wt k).filterMap pickCore =
      if wt k = 0 then [] else (pickCore (k,0)).toList := by
    cases h : wt k with
    | zero => simp [copies, h]
    | succ n =>
      have tail : ∀ js : List Nat, (js.map fun j => (k,j+1)).filterMap pickCore = [] := by
        intro js; induction js with
        | nil => rfl
        | cons j js ih => cases k <;> simp [pickCore, ih]
      simp [copies,h,tail,List.filterMap_cons]; cases k <;> rfl
  have inner : (w.flatMap fun x => copies wt (.inner x)).filterMap pickCore = w := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      simp [block, pos x (.head _), pickCore, ih (fun y hy => pos y (.tail _ hy))]
  simp [filled, block, inner, pickCore]

private theorem grid_copy_orders {r c m : Nat} {p xs ys : List Nat}
    (nd : xs.Nodup) (ny : ys.Nodup) (bounds : HasRunBounds r c xs ys)
    (order : Cell → Fin r × Fin c)
    (xorder : (frameLabels (identityWord m)).map order = colCoords r c)
    (yorder : (frameLabels p).map order = rowCoords r c) :
    ∃ f : Cell → List Nat, let wt := fun k => (f k).length
      (filled wt (identityWord m)).map (readCopy f) = xs ∧ (filled wt p).map (readCopy f) = ys := by
  obtain ⟨g, xg, yg⟩ := (run_bounds_iff_grid nd ny).mp bounds
  let f := fun k => g (order k).1 (order k).2
  refine ⟨f, ?_, ?_⟩
  · rw [xg, col_flat, ← xorder, List.flatMap_map]; exact read_filled f _
  · rw [yg, row_flat, ← yorder, List.flatMap_map]; exact read_filled f _

def cellWord (f : Cell → List Nat) (w : List Nat) := (frameLabels w).flatMap f

def key {r c} (m : Nat) (ij : Fin r × Fin c) : Cell :=
  let t := ij.2.val * r + ij.1.val
  if t = 0 then .first else if t = m+1 then .last else .inner t

/-- The finite coordinate calculations put the run grids in the same cell
order as the endpoint-framed cores. -/
private theorem box_frames {r c m : Nat} {p xs ys : List Nat}
    (nd : xs.Nodup) (ny : ys.Nodup) (order : Cell → Fin r × Fin c)
    (xc : (frameLabels (identityWord m)).map order = colCoords r c)
    (yc : (frameLabels p).map order = rowCoords r c)
    (cx : (colCoords r c).map (key m) = frameLabels (identityWord m))
    (cy : (rowCoords r c).map (key m) = frameLabels p) :
    HasRunBounds r c xs ys ↔ ∃ f, cellWord f (identityWord m) = xs ∧ cellWord f p = ys := by
  constructor
  · intro box
    obtain ⟨f,hx,hy⟩ := grid_copy_orders nd ny box order xc yc
    exact ⟨f, (read_filled f _).symm.trans hx, (read_filled f _).symm.trans hy⟩
  · rintro ⟨f,rfl,rfl⟩
    apply (run_bounds_iff_grid nd ny).mpr
    refine ⟨fun i j => f (key m (i,j)), ?_, ?_⟩
    · simp only [cellWord, col_flat, ← cx, List.flatMap_map]
    · simp only [cellWord, row_flat, ← cy, List.flatMap_map]

theorem box38_frames {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) :
    HasRunBounds 3 8 xs ys ↔ ∃ f, cellWord f (identityWord 22) = xs ∧ cellWord f core22 = ys :=
  box_frames nx ny (coord 3 8 22) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem box45_frames {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) :
    HasRunBounds 4 5 xs ys ↔ ∃ f, cellWord f (identityWord 18) = xs ∧ cellWord f core18 = ys :=
  box_frames nx ny (coord 4 5 18) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem named_iff_copies (f : Cell → List Nat) {xs ys : List Nat}
    (per : xs.Perm ys) (nd : (cellWord f xs).Nodup) :
    let wt := fun k => (f k).length
    WeakTwo (cellWord f xs) (cellWord f ys) ↔ WeakTwo (filled wt xs) (filled wt ys) := by
  let wt := fun k => (f k).length
  have src := read_filled f xs
  have dst := read_filled f ys
  constructor
  · intro h
    have perm : (filled wt xs).Perm (filled wt ys) :=
      ((per.flatMap_right _).append_left _).append_right _
    obtain ⟨pick,l,r⟩ := pull_selection (readCopy f) _ _ perm (src ▸ nd) some
    have hh := h.replace (fun x => (pick x).toList)
    rw [toList_flatMap,toList_flatMap] at hh
    simp only [List.filterMap_some] at l r
    rw [show cellWord f xs = _ from src.symm, show cellWord f ys = _ from dst.symm] at hh
    rw [l,r] at hh
    exact hh
  · intro h
    simpa only [← List.map_eq_flatMap,src,dst,cellWord] using h.replace (fun x => [readCopy f x])

private theorem relative_pattern {r c m : Nat} {p xs ys : List Nat}
    (nd : xs.Nodup) (ny : ys.Nodup) (bounds : HasRunBounds r c xs ys)
    (order : Cell → Fin r × Fin c)
    (xorder : (frameLabels (identityWord m)).map order = colCoords r c)
    (yorder : (frameLabels p).map order = rowCoords r c)
    (per : (identityWord m).Perm p) (hne : identityWord m ≠ [])
    (no : ¬ TwoRound (identityWord m) p) (dels : AllDeletions (identityWord m) p) :
    (¬ WeakTwo xs ys) ↔ Exhibits xs ys (identityWord m) p := by
  constructor
  · intro excluded
    obtain ⟨f, src, dst⟩ := grid_copy_orders nd ny bounds order xorder yorder
    let w := fun k => (f k).length
    have neg : ¬ WeakTwo (filled w (identityWord m)) (filled w p) := by
      intro h
      apply excluded
      rw [← src, ← dst]
      simpa only [← List.map_eq_flatMap] using h.replace (fun x => [readCopy f x])
    have pos := (filled_excluded_iff hne per no dels w).mp neg
    have both : (filled w (identityWord m)).Perm (filled w p) :=
      ((per.flatMap_right _).append_left _).append_right _
    obtain ⟨pick, a, b⟩ := pull_selection (readCopy f) _ _ both (src ▸ nd) pickCore
    exact ⟨pick, src ▸ a.trans (pick_filled _ _ pos),
      dst ▸ b.trans (pick_filled _ _ (fun x hx => pos x (per.mem_iff.mpr hx)))⟩
  · rintro ⟨pick, ha, hb⟩ h
    have reduced := h.replace (fun x => (pick x).toList)
    rw [toList_flatMap, toList_flatMap, ha, hb] at reduced
    exact no ((weak_iff_two hne).mp reduced)

theorem three_eight_pattern {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (box : HasRunBounds 3 8 xs ys) : (¬ WeakTwo xs ys) ↔ Exhibits xs ys (identityWord 22) core22 :=
  relative_pattern nx ny box (coord 3 8 22) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) core22_excluded core22_deletions

theorem four_five_pattern {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (box : HasRunBounds 4 5 xs ys) : (¬ WeakTwo xs ys) ↔ Exhibits xs ys (identityWord 18) core18 :=
  relative_pattern nx ny box (coord 4 5 18) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) core18_excluded core18_deletions

private theorem OneRound.rename {α β : Type} {xs ys : List α} (h : OneRound xs ys) (f : α → β) :
    OneRound (xs.map f) (ys.map f) := by
  induction h with
  | leaf x => exact .leaf (f x)
  | keep _ _ l r => simpa using OneRound.keep l r
  | swap _ _ l r => simpa using OneRound.swap l r

private theorem grid_upper {r c m : Nat} {p xs ys : List Nat}
    (nd : xs.Nodup) (ny : ys.Nodup) (ne : xs ≠ []) (bounds : HasRunBounds r c xs ys)
    (order : Cell → Fin r × Fin c)
    (xorder : (frameLabels (identityWord m)).map order = colCoords r c)
    (yorder : (frameLabels p).map order = rowCoords r c)
    (upper : ThreeRound (identityWord m) p) : ThreeRound xs ys := by
  obtain ⟨f,src,dst⟩ := grid_copy_orders nd ny bounds order xorder yorder
  let wt := fun k => (f k).length
  have nh : filled wt (identityWord m) ≠ [] := by
    intro h
    apply ne
    rw [← src]
    change (filled wt (identityWord m)).map _ = []
    rw [h]; rfl
  obtain ⟨a,b,l,m,r⟩ := upper.filled wt nh
  rw [← src, ← dst]
  exact ⟨_,_,l.rename _,m.rename _,r.rename _⟩

theorem three_eight_index_three {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) (ne : xs ≠ [])
    (box : HasRunBounds 3 8 xs ys) :
    (ThreeRound xs ys ∧ ¬ TwoRound xs ys) ↔ Exhibits xs ys (identityWord 22) core22 := by
  rw [← three_eight_pattern nx ny box, weak_iff_two ne]
  exact ⟨And.right, fun h => ⟨grid_upper nx ny ne box (coord 3 8 22) (by decide +kernel)
    (by decide +kernel) core22_three, h⟩⟩

theorem four_five_index_three {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) (ne : xs ≠ [])
    (box : HasRunBounds 4 5 xs ys) :
    (ThreeRound xs ys ∧ ¬ TwoRound xs ys) ↔ Exhibits xs ys (identityWord 18) core18 := by
  rw [← four_five_pattern nx ny box, weak_iff_two ne]
  exact ⟨And.right, fun h => ⟨grid_upper nx ny ne box (coord 4 5 18) (by decide +kernel)
    (by decide +kernel) core18_three, h⟩⟩

#print axioms three_eight_index_three
#print axioms four_five_index_three

theorem three_eight_classification {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (ne : xs ≠ []) (box : HasRunBounds 3 8 xs ys) :
    ThreeRound xs ys ∧ (¬ TwoRound xs ys ↔ Exhibits xs ys (identityWord 22) core22) := by
  refine ⟨grid_upper nx ny ne box (coord 3 8 22) (by decide +kernel) (by decide +kernel)
    core22_three, ?_⟩
  rw [← weak_iff_two ne]
  exact three_eight_pattern nx ny box

theorem four_five_classification {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (ne : xs ≠ []) (box : HasRunBounds 4 5 xs ys) :
    ThreeRound xs ys ∧ (¬ TwoRound xs ys ↔ Exhibits xs ys (identityWord 18) core18) := by
  refine ⟨grid_upper nx ny ne box (coord 4 5 18) (by decide +kernel) (by decide +kernel)
    core18_three, ?_⟩
  rw [← weak_iff_two ne]
  exact four_five_pattern nx ny box

end LocalFlips
