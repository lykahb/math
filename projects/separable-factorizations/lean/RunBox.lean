module

public import Round

@[expose] public section

/-! A run in either order is a consecutive block whose letters form a subword
of the opposite order. Empty blocks allow a bound on the number of runs. -/
namespace LocalFlips

def HasRunBounds (r c : Nat) (xs ys : List Nat) : Prop :=
  ∃ rows : Fin r → List Nat, ∃ cols : Fin c → List Nat,
    xs = (List.finRange c).flatMap cols ∧ ys = (List.finRange r).flatMap rows ∧
    (∀ i, (rows i).Sublist xs) ∧ ∀ j, (cols j).Sublist ys

def columnOrder {r c} (g : Fin r → Fin c → List Nat) :=
  (List.finRange c).flatMap fun j => (List.finRange r).flatMap fun i => g i j

def rowOrder {r c} (g : Fin r → Fin c → List Nat) :=
  (List.finRange r).flatMap fun i => (List.finRange c).flatMap fun j => g i j

private theorem selected_subword {a w : List Nat} (h : a.Sublist w) (nd : w.Nodup) :
    w.filter a.contains = a := by
  induction h with
  | slnil => rfl
  | @cons a w x hs ih =>
    have hx : x ∉ a := fun hm => (List.nodup_cons.mp nd).1 (hs.subset hm)
    simp [hx, ih (List.nodup_cons.mp nd).2]
  | @cons_cons a w x hs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp nd
    have rest : w.filter (x::a).contains = w.filter a.contains := by
      apply List.filter_congr
      intro z hz
      have ne : x ≠ z := fun eq => hx (eq ▸ hz)
      simp [Ne.symm ne]
    simp [rest, ih ht]

private theorem meet_of_subwords {a b w : List Nat} (ha : a.Sublist w) (hb : b.Sublist w)
    (nd : w.Nodup) : a.filter b.contains = b.filter a.contains := by
  calc
    _ = (w.filter a.contains).filter b.contains := congrArg _ (selected_subword ha nd).symm
    _ = (w.filter b.contains).filter a.contains := by simp [List.filter_filter, Bool.and_comm]
    _ = _ := congrArg _ (selected_subword hb nd)

private theorem block_in {l : List α} (f : α → List β) {a : α} (h : a ∈ l) :
    (f a).Sublist (l.flatMap f) := by
  exact (List.sublist_flatten_of_mem (L := l.map f) (List.mem_map.mpr ⟨a,h,rfl⟩))

private theorem blockwise_subword {f g : α → List β} (l : List α) (h : ∀ a, (f a).Sublist (g a)) :
    (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact .slnil
  | cons a l ih => exact (h a).append ih

/-- Reading common cell words by the two axes characterizes the two run bounds. -/
theorem run_bounds_iff_grid {r c : Nat} {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) :
    HasRunBounds r c xs ys ↔ ∃ g : Fin r → Fin c → List Nat,
      xs = columnOrder g ∧ ys = rowOrder g := by
  constructor
  · rintro ⟨rows, cols, xc, yr, hr, hc⟩
    let g := fun i j => (cols j).filter (rows i).contains
    have inX j : (cols j).Sublist xs := xc ▸ block_in cols (List.mem_finRange j)
    have rowRead i : (List.finRange c).flatMap (g i) = rows i := by
      rw [← selected_subword (hr i) nx, xc, List.filter_flatMap]
    have colRead j : (List.finRange r).flatMap (fun i => g i j) = cols j := by
      calc
        _ = (List.finRange r).flatMap (fun i => (rows i).filter (cols j).contains) := by
          congr 1; funext i; exact meet_of_subwords (inX j) (hr i) nx
        _ = (ys.filter (cols j).contains) := by rw [yr, List.filter_flatMap]
        _ = _ := selected_subword (hc j) ny
    exact ⟨g, by simpa [columnOrder, colRead] using xc, by simpa [rowOrder, rowRead] using yr⟩
  · rintro ⟨g, rfl, rfl⟩
    refine ⟨_, _, rfl, rfl, ?_, ?_⟩
    · exact fun i => blockwise_subword _ (fun j => block_in (fun t => g t j) (List.mem_finRange i))
    · exact fun j => blockwise_subword _ (fun i => block_in (g i) (List.mem_finRange j))

end LocalFlips
