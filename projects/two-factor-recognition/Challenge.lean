module

public import Std

@[expose] public section

namespace Recognition

/-- A component returns inverse assignments on its own letters and absolute slots. -/
structure Matching (Letter Slot : Type) where
  place : Letter → Slot
  read : Slot → Letter
  read_place : ∀ x, read (place x) = x
  place_read : ∀ m, place (read m) = m

/-- Fix the owner components after a set of cuts. Each retained task constrains
the absolute positions of its letters jointly, in its fixed exterior order.
A global feasible middle order exists exactly when every component is feasible.
Lists can overlap between tasks, and the task predicates can encode both trees. -/
theorem component_feasibility {Letter Slot Component Task : Type}
    (owner : Letter → Component) (region : Slot → Component) (part : Task → Component)
    (letters : (t : Task) → List {x // owner x = part t})
    (accepts : Task → List Slot → Prop) :
    (∃ M : Matching Letter Slot,
      (∀ x, region (M.place x) = owner x) ∧
      ∀ t, accepts t ((letters t).map fun x => M.place x.val)) ↔
    (∀ c, ∃ M : Matching {x // owner x = c} {s // region s = c},
      ∀ t (h : part t = c), accepts t ((letters t).map fun x =>
        (M.place ⟨x.val, x.property.trans h⟩).val)) := by
  sorry

/-- The separator search recurrence, including the cost of a rejected guess and
up to N sequential child calls. For N ≤ 4^h the exponent is O(2^h), so taking
the smallest such h gives O(√N). The base b exceeds the initial weight. -/
theorem separator_time_bound (b C A : Nat) (hb : 2 ≤ b) (T : Nat → Nat)
    (positive : ∀ N, 0 < T N) (base : T 0 ≤ b^A)
    (step : ∀ N, 0 < N → N < b →
      T N ≤ b^(C*(N.sqrt+1)) * (1 + N*T (2*N/3)))
    (h N : Nat) (limit : N < b) (weight : N ≤ 4^h) :
    T N ≤ b^(A + (C+1)*(16*2^h)) := by
  sorry

end Recognition
