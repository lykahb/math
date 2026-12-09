module

public import BoundaryCounts

@[expose] public section

/-! Distinct failing multiplicities give distinct ordinary one-line words.
The fixed initial 0 and terminal n+1 make even the optional endpoint runs
nonempty, so the same decoding lemma applies to every block. -/
namespace LocalFlips

def start (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => start w i + w i

private theorem start_lt (hw : ∀ i, 0 < w i) {i j : Nat} (lt : i < j) :
    start w i < start w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst i; simp [start, hw]
    · have := ih (by omega)
      simp only [start]
      omega

private theorem start_ne (hw : ∀ i, 0 < w i) {i j : Nat} (ne : i ≠ j) : start w i ≠ start w j := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact Nat.ne_of_lt (start_lt hw h)
  · exact Nat.ne_of_gt (start_lt hw h)

def writeBlocks (w : Nat → Nat) (labels : List Nat) :=
  labels.flatMap (fun i => List.range' (start w i) (w i))

def prefixLength (s : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => if a = s then prefixLength (s+1) as + 1 else 0

private theorem prefix_range (k s : Nat) (z : List Nat) (stop : prefixLength (s+k) z = 0) :
    prefixLength s (List.range' s k ++ z) = k := by
  induction k generalizing s with
  | zero => simpa using stop
  | succ k ih =>
    have hz : prefixLength (s+1+k) z = 0 := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using stop
    simp [List.range'_succ, prefixLength, ih _ hz]

def separated : List Nat → Bool
  | i :: j :: rest => decide (j ≠ i+1) && separated (j :: rest)
  | _ => true

private theorem first_block (w : Nat → Nat) (hw : ∀ i, 0 < w i) (i : Nat) (rest : List Nat)
    (sep : separated (i :: rest) = true) :
    prefixLength (start w i) (writeBlocks w (i::rest)) = w i := by
  apply prefix_range
  cases rest with
  | nil => rfl
  | cons j tail =>
    have hne : j ≠ i+1 := of_decide_eq_true (Bool.and_eq_true_iff.mp sep).1
    have neq := start_ne hw hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hw j))
    change prefixLength (start w (i+1)) (writeBlocks w (j::tail)) = 0
    simp [writeBlocks, hk, List.range'_succ, prefixLength, neq]

private theorem recover_widths (u v : Nat → Nat) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (labels : List Nat) (hs : separated labels = true) (he : writeBlocks u labels = writeBlocks v labels) :
    ∀ i ∈ labels, u i = v i := by
  induction labels with
  | nil => simp
  | cons i rest ih =>
    have sameStart : start u i = start v i := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hu i))
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hv i))
      simpa [writeBlocks, hk, hl, List.range'_succ] using congrArg List.head? he
    have sameWidth := first_block u hu i rest hs
    rw [he, sameStart, first_block v hv i rest hs] at sameWidth
    have restEq : writeBlocks u rest = writeBlocks v rest := by
      change List.range' (start u i) (u i) ++ _ = List.range' (start v i) (v i) ++ _ at he
      rw [sameStart, ← sameWidth] at he
      exact List.append_cancel_left he
    have tailSep : separated rest = true := by
      cases rest with
      | nil => rfl
      | cons j xs => exact (Bool.and_eq_true_iff.mp hs).2
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact sameWidth.symm
    · exact ih tailSep restEq _ h

def widths (v : Filling) (m i : Nat) :=
  if i = 0 then v.first + 1 else if i = m+1 then v.last + 1 else v.inner[i-1]?.getD 1

def labels (m : Nat) (target : List Nat) := 0 :: (target ++ [m+1])

def paddedWord (m : Nat) (target : List Nat) (v : Filling) :=
  writeBlocks (widths v m) (labels m target)

private theorem widths_pos {v : Filling} (pos : ∀ a ∈ v.inner, a ≠ 0) (m i : Nat) :
    0 < widths v m i := by
  simp only [widths]
  split <;> first | omega | skip
  split <;> first | omega | skip
  by_cases hi : i - 1 < v.inner.length
  · simp [hi]; exact Nat.pos_of_ne_zero (pos _ (List.getElem_mem hi))
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]

private theorem padded_injective {m : Nat} {target : List Nat}
    (sep : separated (labels m target) = true) (cover : ∀ i < m, i+1 ∈ target)
    {a b : Filling} (ha : a.inner.length = m) (hb : b.inner.length = m)
    (pa : ∀ x ∈ a.inner, x ≠ 0) (pb : ∀ x ∈ b.inner, x ≠ 0)
    (eq : paddedWord m target a = paddedWord m target b) : a = b := by
  have same := recover_widths _ _ (widths_pos pa m) (widths_pos pb m) _ sep eq
  have hfirst := same 0 (by simp [labels])
  have hlast := same (m+1) (by simp [labels])
  have hin : a.inner = b.inner := by
    apply List.ext_getElem (ha.trans hb.symm)
    intro i h₁ h₂
    have hi : i < m := ha ▸ h₁
    have key := same (i+1) (by simp [labels, cover i hi])
    simpa [widths, Nat.ne_of_lt hi, h₁, h₂] using key
  simp [widths] at hfirst hlast
  cases a; cases b; simp_all

/-- A duplicate-free enumeration of the padded ordinary words of the failing profiles. -/
def distinctBoundaryWords (m : Nat) (target : List Nat) : Prop :=
  ∀ n, let words := (profiles n m).map (paddedWord m target)
    words.Nodup ∧ words.length = binomial (n+1) (m+1) ∧
    ∀ w, w ∈ words ↔ ∃ v, v.size = n ∧ v.inner.length = m ∧
      ¬ WeakTwo (filled v.weight (identityWord m)) (filled v.weight target) ∧ paddedWord m target v = w

private theorem distinct_of_count {m : Nat} {target : List Nat} (count : CountsBoundary m target)
    (sep : separated (labels m target) = true) (cover : ∀ i < m, i+1 ∈ target)
    (support : ∀ wt, (¬ WeakTwo (filled wt (identityWord m)) (filled wt target)) ↔
      ∀ x ∈ identityWord m, wt (.inner x) ≠ 0) : distinctBoundaryWords m target := by
  intro n
  obtain ⟨nd, len, mem⟩ := count n
  have inj : ∀ a ∈ profiles n m, ∀ b ∈ profiles n m, paddedWord m target a = paddedWord m target b → a = b := by
    intro a ha b hb
    obtain ⟨_, la, fa⟩ := (mem a).mp ha
    obtain ⟨_, lb, fb⟩ := (mem b).mp hb
    exact padded_injective sep cover la lb
      ((weight_support a la).mpr ((support _).mp fa)) ((weight_support b lb).mpr ((support _).mp fb))
  refine ⟨?_, by simpa using len, ?_⟩
  · apply List.pairwise_map.mpr
    exact nd.imp_of_mem (fun ha hb h he => h (inj _ ha _ hb he))
  · intro w
    simp only [List.mem_map, mem]
    constructor
    · rintro ⟨v, ⟨a,b,c⟩, d⟩; exact ⟨v,a,b,c,d⟩
    · rintro ⟨v,a,b,c,d⟩; exact ⟨v,⟨a,b,c⟩,d⟩

theorem ordinary_three_eight : distinctBoundaryWords 22 core22 :=
  distinct_of_count count_three_eight (by decide +kernel)
    (fun i hi => by have h : (List.range 22).all (fun j => core22.contains (j+1)) = true := by decide +kernel
                    exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hi)))
    boundary_three_eight

theorem ordinary_four_five : distinctBoundaryWords 18 core18 :=
  distinct_of_count count_four_five (by decide +kernel)
    (fun i hi => by have h : (List.range 18).all (fun j => core18.contains (j+1)) = true := by decide +kernel
                    exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hi)))
    boundary_four_five

end LocalFlips
