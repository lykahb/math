module

public import BoundaryInflation

@[expose] public section

namespace LocalFlips

structure Filling where
  first : Nat
  inner : List Nat
  last : Nat
  deriving DecidableEq

def Filling.size (v : Filling) := v.first + v.inner.sum + v.last

def Filling.weight (v : Filling) : Cell → Nat
  | .first => v.first
  | .inner i => v.inner[i-1]?.getD 0
  | .last => v.last

def addFirst (v : Filling) : Filling := {v with first := v.first + 1}
def addInner (v : Filling) : Filling := ⟨0, (v.first+1) :: v.inner, v.last⟩

/-- All length-n fillings of m interior cells with positive interior weights. -/
def profiles : Nat → Nat → List Filling
  | n, 0 => (List.range (n+1)).map fun a => ⟨a, [], n-a⟩
  | 0, _+1 => []
  | n+1, m+1 => (profiles n (m+1)).map addFirst ++ (profiles n m).map addInner

/-- Pascal's definition of the binomial coefficient, including out-of-range indices. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binomial n (k+1) + binomial n k

private theorem binomial_one (n : Nat) : binomial n 1 = n := by
  induction n <;> simp_all [binomial]

theorem profiles_length (n m : Nat) : (profiles n m).length = binomial (n+1) (m+1) := by
  induction n generalizing m with
  | zero => cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => simp [profiles, binomial_one]
    | succ m => simp [profiles, ih, binomial]

private theorem injective_map_nodup {xs : List α} (h : xs.Nodup) {f : α → β}
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup :=
  h.map f (fun a b hne he => hne (inj a b he))

theorem profiles_nodup (n m : Nat) : (profiles n m).Nodup := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => decide
    | succ m => exact List.nodup_nil
  | succ n ih =>
    cases m with
    | zero =>
      apply injective_map_nodup List.nodup_range
      exact fun _ _ h => congrArg Filling.first h
    | succ m =>
      apply List.nodup_append.mpr
      refine ⟨injective_map_nodup (ih _) ?_, injective_map_nodup (ih _) ?_, ?_⟩
      · rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
        simpa [addFirst] using h
      · rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
        simpa [addInner, and_assoc] using h
      · intro a ha b hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
        simp [addFirst, addInner]

def valid (n m : Nat) (v : Filling) :=
  v.size = n ∧ v.inner.length = m ∧ ∀ a ∈ v.inner, a ≠ 0

private theorem endpoints_mem (n : Nat) (v : Filling) :
    v ∈ profiles n 0 ↔ valid n 0 v := by
  rcases v with ⟨a, w, z⟩
  simp [profiles, valid, Filling.size]
  constructor
  · rintro ⟨_, ha, rfl, rfl, rfl⟩
    simp
    omega
  · rintro ⟨hs, rfl, _⟩
    simp at hs
    refine ⟨a, by omega, rfl, rfl, by omega⟩

private theorem profiles_mem (n m : Nat) (v : Filling) :
    v ∈ profiles n m ↔ valid n m v := by
  induction n generalizing m v with
  | zero =>
    cases m with
    | zero => exact endpoints_mem _ _
    | succ m =>
      rcases v with ⟨a, w, z⟩
      cases w with
      | nil => simp [profiles, valid]
      | cons x xs => simp [profiles, valid, Filling.size]; omega
  | succ n ih =>
    cases m with
    | zero => exact endpoints_mem _ _
    | succ m =>
      simp only [profiles, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · unfold valid at *
          simp [addFirst, Filling.size, Nat.succ_add] at *
          exact hu
        · unfold valid at *
          simp [addInner, Filling.size, Nat.succ_add] at *
          exact hu
      · rcases v with ⟨a,w,z⟩
        rintro ⟨hs, hw, hp⟩
        cases a with
        | succ a =>
          left
          refine ⟨⟨a,w,z⟩, ⟨?_, hw, hp⟩, rfl⟩
          simp [Filling.size, Nat.succ_add] at hs ⊢
          exact hs
        | zero =>
          cases w with
          | nil => simp at hw
          | cons x xs =>
            have hx := hp x (.head _)
            cases x with
            | zero => contradiction
            | succ a =>
              right
              refine ⟨⟨a,xs,z⟩, ⟨?_, ?_, fun y hy => hp y (.tail _ hy)⟩, rfl⟩
              · simpa [Filling.size, Nat.succ_add] using hs
              · simpa using hw

theorem weight_support (v : Filling) {m : Nat} (len : v.inner.length = m) :
    (∀ a ∈ v.inner, a ≠ 0) ↔ ∀ x ∈ identityWord m, v.weight (.inner x) ≠ 0 := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have bound : i < v.inner.length := by simpa [len] using List.mem_range.mp hi
    simpa [Filling.weight, bound] using h _ (List.getElem_mem bound)
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hx : i+1 ∈ identityWord m := List.mem_map.mpr ⟨i, List.mem_range.mpr (len ▸ hi), rfl⟩
    simpa [Filling.weight, hi] using h _ hx

/-- The list counts each failing cell multiplicity vector exactly once. -/
def CountsBoundary (m : Nat) (target : List Nat) : Prop :=
  ∀ n, (profiles n m).Nodup ∧ (profiles n m).length = binomial (n+1) (m+1) ∧
    ∀ v, v ∈ profiles n m ↔ v.size = n ∧ v.inner.length = m ∧
      ¬ WeakTwo (filled v.weight (identityWord m)) (filled v.weight target)

private theorem count_from_support {m : Nat} {target : List Nat}
    (criterion : ∀ wt, (¬ WeakTwo (filled wt (identityWord m)) (filled wt target)) ↔
      ∀ x ∈ identityWord m, wt (.inner x) ≠ 0) : CountsBoundary m target := by
  intro n
  refine ⟨profiles_nodup n m, profiles_length n m, ?_⟩
  intro v
  rw [profiles_mem, criterion]
  exact ⟨fun ⟨hs,hl,hp⟩ => ⟨hs,hl,(weight_support v hl).mp hp⟩,
    fun ⟨hs,hl,hp⟩ => ⟨hs,hl,(weight_support v hl).mpr hp⟩⟩

theorem count_three_eight : CountsBoundary 22 core22 := count_from_support boundary_three_eight
theorem count_four_five : CountsBoundary 18 core18 := count_from_support boundary_four_five

end LocalFlips
