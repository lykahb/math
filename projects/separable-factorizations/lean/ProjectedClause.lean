module

public import MiddleOrders

@[expose] public section

namespace LocalFlips.Certificate

/-- The Boolean variable for the order of two distinct labels in the middle word. -/
def before (m : List Nat) (p : Nat × Nat) : Bool :=
  (m.filter (fun z => z == p.1 || z == p.2)).head? == some p.1

private theorem before_filter (m : List Nat) (s : List Nat) (p : Nat × Nat)
    (ha : p.1 ∈ s) (hb : p.2 ∈ s) : before (m.filter s.contains) p = before m p := by
  unfold before
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro z _
  by_cases h : z = p.1
  · simp [h, ha]
  by_cases h' : z = p.2
  · simp [h', hb]
  · simp [h, h']

def localTest (xs ys : List Nat) (p q r : Nat × Nat) (a b c : Bool) :=
  let s := [p.1, p.2, q.1, q.2, r.1, r.2]
  allMiddles (xs.filter s.contains) (ys.filter s.contains) fun w =>
    !(before w p == a && before w q == b && before w r == c)

/-- Check a ternary clause on the projection to its labels. Every genuine middle
order restricts to one of the enumerated projected orders. -/
theorem localClause {xs ys m : List Nat} (nd : xs.Nodup) (l : OneRound xs m)
    (rgt : OneRound m ys) (p q r : Nat × Nat) (a b c : Bool)
    (ok : localTest xs ys p q r a b c = true) :
    before m p = a → before m q = b → before m r = c → False := by
  intro hp hq hr
  let s := [p.1, p.2, q.1, q.2, r.1, r.2]
  have hit := projected_middle_passes nd l rgt s.contains _ ok
  change (!(before (m.filter s.contains) p == a && before (m.filter s.contains) q == b &&
    before (m.filter s.contains) r == c)) = true at hit
  rw [before_filter m s p (by simp [s]) (by simp [s]),
      before_filter m s q (by simp [s]) (by simp [s]),
      before_filter m s r (by simp [s]) (by simp [s]), hp, hq, hr] at hit
  simp at hit

theorem forceTrue {b : Bool} (h : b = false → False) : b = true := by cases b <;> simp_all
theorem forceFalse {b : Bool} (h : b = true → False) : b = false := by cases b <;> simp_all

end LocalFlips.Certificate
