module

public import Std

@[expose] public section

namespace SharedUnknot

/-- Pascal's binomial coefficient, including zero above the diagonal. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k+1) + choose n k

/-- With a fixed ordering of target types, a family served by a diagram
is a sublist of its ordered list of outcomes. If each diagram has at most
D outcomes, this bounds the number of distinct covered k-families. -/
theorem coverage_bound {α : Type} (diagrams families : List (List α)) (k D : Nat)
    (distinct : families.Nodup) (size : ∀ f ∈ families, f.length = k)
    (served : ∀ f ∈ families, ∃ outcomes ∈ diagrams, f.Sublist outcomes)
    (budget : ∀ outcomes ∈ diagrams, outcomes.length ≤ D)
    (diagramCount : diagrams.length ≤ 48^(D+1)) :
    families.length ≤ 48^(D+1) * choose D k := by
  sorry

/-- A quadratic obstruction for finite shared-preparation systems. Order all
outcomes by a common order on target types. From an exponentially large pool one
can select n targets that no diagram in the stated quadratic budget serves. -/
theorem quadratic_obstruction {α : Type} (n : Nat) (hn : 24 ≤ n)
    (pool : List α) (distinct : pool.Nodup) (abundant : n * 2^(n/8) ≤ pool.length)
    (diagrams : List (List α))
    (budget : ∀ xs ∈ diagrams, xs.length ≤ (n/8)^2)
    (diagramCount : diagrams.length ≤ 48^((n/8)^2+1)) :
    ∃ family : List α, family.Sublist pool ∧ family.length = n ∧
      ∀ xs ∈ diagrams, ¬ family.Sublist xs := by
  sorry

/-- A preparation serves a family if one of its switches reaches each target. -/
def serves {Target : Type} (outcomes family : List Target) : Prop := family ⊆ outcomes

/-- Quadratic shared cost in an abstract crossing-change model. The catalog counts
small preparations, and joining two preparations preserves their individual switches.
Repeated outcomes and arbitrary orderings of crossings are allowed. -/
theorem quadratic_shared_cost {Target Diagram : Type}
    (crossings : Diagram → Nat) (outcomes : Diagram → List Target)
    (onePerCrossing : ∀ d, (outcomes d).length ≤ crossings d)
    (empty : Diagram) (zero : crossings empty = 0) (join : Diagram → Diagram → Diagram)
    (joinCost : ∀ d e, crossings (join d e) ≤ crossings d + crossings e)
    (keepLeft : ∀ d e, serves (outcomes (join d e)) (outcomes d))
    (keepRight : ∀ d e, serves (outcomes (join d e)) (outcomes e))
    (n : Nat) (hn : 24 ≤ n) (pool : List Target) (distinct : pool.Nodup)
    (abundant : n * 2^(n/8) ≤ pool.length)
    (single : ∀ x ∈ pool, ∃ d, crossings d = n ∧ x ∈ outcomes d)
    (catalog : List Diagram) (small : ∀ d ∈ catalog, crossings d ≤ (n/8)^2)
    (complete : ∀ d, crossings d ≤ (n/8)^2 → d ∈ catalog)
    (count : catalog.length ≤ 48^((n/8)^2+1)) :
    ∃ f : List Target, f.Nodup ∧ f.length = n ∧ f ⊆ pool ∧
      (∀ x ∈ f, ∃ d, crossings d = n ∧ x ∈ outcomes d) ∧
      (∀ d, serves (outcomes d) f → (n/8)^2 < crossings d) ∧
      ∃ d, serves (outcomes d) f ∧ crossings d ≤ n*n := by
  sorry

end SharedUnknot
