module

public import Std

@[expose] public section
namespace SharedUnknot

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

@[simp] theorem append_id (p : Movie a b) : p.append .id = p := by
  induction p <;> simp_all [append]

@[simp] theorem append_assoc (p : Movie a b) (q : Movie b c) (r : Movie c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p <;> simp_all [append]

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

@[simp] theorem length_switches (p : Movie a b) : p.switches.length = p.crossings := by
  induction p with
  | id => rfl
  | step e _ ih => cases e <;> simp [switches, crossings, turn, ih, Nat.add_comm]

theorem switch_reverse {p q : Movie a b} (h : q ∈ p.switches) :
    p ∈ q.switches ∧ q.crossings = p.crossings := by
  induction p with
  | id => contradiction
  | step e tail ih =>
    rcases List.mem_append.mp h with first | later
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp first
      cases e with
      | cup | cap => contradiction
      | crossing l r bit =>
        obtain rfl := List.mem_singleton.mp hf
        simp [turn, switches, crossings]
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp later
      obtain ⟨back, cost⟩ := ih hs
      refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_, back, rfl⟩), ?_⟩
      cases e <;> simp [crossings, cost]

@[simp] theorem crossings_append (p : Movie a b) (q : Movie b c) :
    (p.append q).crossings = p.crossings + q.crossings := by
  induction p with
  | id => simp [append, crossings]
  | step e _ ih => cases e <;> simp [append, crossings, ih, Nat.add_assoc]

theorem switches_append (p : Movie a b) (q : Movie b c) :
    (p.append q).switches = p.switches.map (fun s => s.append q) ++
      q.switches.map (fun s => p.append s) := by
  induction p with
  | id => simp [append, switches]
  | step e t ih => simp [append, switches, ih, List.map_map, Function.comp_def, List.append_assoc]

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

def straight : Preparation Move := ⟨.id, .refl _⟩

def join (p q : Preparation Move) : Preparation Move :=
  ⟨p.val.append q.val, .stack p.property q.property⟩

theorem outcomes_join (p q : Preparation Move) :
    outcomes Move (join Move p q) = outcomes Move p ++ outcomes Move q := by
  simp only [outcomes, join, switches_append, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro s _
    apply Quot.sound
    simpa using Isotopy.stack (Isotopy.refl (Move := Move) s) q.property
  · apply List.map_congr_left
    intro s _
    exact Quot.sound (Isotopy.stack p.property (.refl s))

end Movie
end SharedUnknot
