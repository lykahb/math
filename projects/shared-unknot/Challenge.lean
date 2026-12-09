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

/-- Integer lower-rate formulation of growth at least √2. The inequalities
are strict at the rate boundary, so a subexponential prefactor is permitted. -/
def SqrtTwoLowerGrowth (N : Nat → Nat) : Prop :=
  ∀ u v : Nat, u < 2^v → ∃ n₀, ∀ n ≥ n₀, u^n ≤ (N n)^(2*v)

/-- For every rational threshold a/b below log(2)/(2 log(48)), the uniform
fraction of families covered by the counting bound tends to zero. A requested
precision t bounds that fraction by 2^(-t), eventually in n. -/
theorem sharp_counting_rate (N : Nat → Nat) (growth : SqrtTwoLowerGrowth N)
    (a b : Nat) (hb : 0 < b) (rate : 48^(2*a) < 2^b) (t : Nat) :
    ∃ n₀, ∀ n ≥ n₀, let D := a*n^2/b
      2^t * (48^(D+1) * choose D n) ≤ choose (N n) n := by
  sorry

/-- One horizontal strip of an unoriented Morse diagram. The strand counts on
each side of the event specify its horizontal position. At a crossing the bit
chooses the overpass. -/
inductive Strip : Nat → Nat → Type where
  | cup (l r : Nat) : Strip (l+r) (l+2+r)
  | cap (l r : Nat) : Strip (l+2+r) (l+r)
  | crossing (l r : Nat) (over : Bool) : Strip (l+2+r) (l+2+r)

inductive Movie : Nat → Nat → Type where
  | id : Movie a a
  | step : Strip a b → Movie b c → Movie a c

namespace Movie

def append : Movie a b → Movie b c → Movie a c
  | .id, q => q
  | .step e tail, q => .step e (tail.append q)

def turn : Strip a b → List (Strip a b)
  | .cup .. | .cap .. => []
  | .crossing l r over => [.crossing l r (!over)]

def crossings : Movie a b → Nat
  | .id => 0
  | .step e tail => (match e with | .crossing .. => 1 | _ => 0) + tail.crossings

/-- One alternative for each crossing, in traversal order. Equal targets
arising at different crossings are allowed. -/
def switches : Movie a b → List (Movie a b)
  | .id => []
  | .step e tail => (turn e).map (fun f => .step f tail) ++ tail.switches.map (.step e)

/-- Insert any specified local diagram move in a surrounding diagram and take
the equivalence closure. The choice of move presentation is a parameter. -/
inductive Isotopy (Move : {a b : Nat} → Movie a b → Movie a b → Prop) :
    {a b : Nat} → Movie a b → Movie a b → Prop where
  | ofMove {p q : Movie a b} : Move p q → Isotopy Move p q
  | refl (p : Movie a b) : Isotopy Move p p
  | symm {p q : Movie a b} : Isotopy Move p q → Isotopy Move q p
  | trans {p q r : Movie a b} : Isotopy Move p q → Isotopy Move q r → Isotopy Move p r
  | stack {p p' : Movie a b} {q q' : Movie b c} :
      Isotopy Move p p' → Isotopy Move q q' → Isotopy Move (p.append q) (p'.append q')

variable (Move : {a b : Nat} → Movie a b → Movie a b → Prop)

/-- Based long diagram classes. Taking a quotient only for targets retains
the individual crossing sites in each preparation. -/
def Class := Quot (fun p q : Movie 1 1 => Isotopy Move p q)
def classOf (p : Movie 1 1) : Class Move := Quot.mk _ p
def Preparation := {p : Movie 1 1 // Isotopy Move p .id}

def outcomes (p : Preparation Move) : List (Class Move) := p.val.switches.map (classOf Move)

end Movie

def selections {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x :: xs => selections (k+1) xs ++ (selections k xs).map (x :: ·)

/-- Project long-diagram classes to the target convention, e.g. by forgetting
orientation. The crossings stay in the preparation. -/
def targetOutcomes {Target : Type} (Move : {a b : Nat} → Movie a b → Movie a b → Prop)
    (project : Movie.Class Move → Target) (p : Movie.Preparation Move) : List Target :=
  (Movie.outcomes Move p).map project

/-- Each sublist of a duplicate-free pool is its unique representative in pool
order. The existential test refers to *all* preparations within the budget. -/
noncomputable def cheapFamilyCount {Target : Type}
    (Move : {a b : Nat} → Movie a b → Movie a b → Prop) (project : Movie.Class Move → Target)
    (pool : List Target) (k D : Nat) : Nat := by
  classical
  exact ((selections k pool).filter (fun f => decide (∃ p : Movie.Preparation Move,
    p.val.crossings ≤ D ∧ serves (targetOutcomes Move project p) f))).length

/-- The sharp shared-diagram bound, relative to the published inputs. The
hypotheses specify pool growth, an unknotting crossing on each target diagram,
and planar-diagram representatives up to equality or inclusion of outcomes.
Local moves and projection specify how diagrams represent knot types. -/
theorem shared_diagram_threshold {Target : Type}
    (Move : {a b : Nat} → Movie a b → Movie a b → Prop) (project : Movie.Class Move → Target)
    (pool : Nat → List Target) (distinct : ∀ n, (pool n).Nodup)
    (growth : SqrtTwoLowerGrowth (fun n => (pool n).length))
    (unknotting : ∀ n x, x ∈ pool n → ∃ d : Movie 1 1, d.crossings = n ∧
      project (Movie.classOf Move d) = x ∧ ∃ u ∈ d.switches, Movie.Isotopy Move u .id)
    (diagramCount : ∀ D, ∃ reps : List (Movie 1 1), reps.length ≤ 48^(D+1) ∧
      (∀ d ∈ reps, d.crossings ≤ D) ∧
      ∀ p : Movie.Preparation Move, p.val.crossings ≤ D → ∃ d ∈ reps,
        targetOutcomes Move project p ⊆ d.switches.map (fun s => project (Movie.classOf Move s)))
    (a b : Nat) (hb : 0 < b) (rate : 48^(2*a) < 2^b) (t : Nat) :
    ∃ n₀, ∀ n ≥ n₀, n ≤ (pool n).length ∧
      (∀ x ∈ pool n, ∃ p : Movie.Preparation Move, p.val.crossings = n ∧
        x ∈ targetOutcomes Move project p) ∧
      (∀ f : List Target, f.Sublist (pool n) → f.length = n →
        ∃ p : Movie.Preparation Move, serves (targetOutcomes Move project p) f ∧ p.val.crossings = n*n) ∧
      2^t * cheapFamilyCount Move project (pool n) n (a*n^2/b) ≤ choose (pool n).length n := by
  sorry

end SharedUnknot
