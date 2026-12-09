module

public import Std

@[expose] public section

namespace Recognition

/-- A slot has agreeing component owners if its owner cell contains a letter
    and every letter joins tasks in the same component. Nonempty-cell support
    is the consequence of the cardinality test used in this step. -/
theorem slot_component {Letter Slot Left Right Component : Type}
    (letterLeft : Letter → Left) (letterRight : Letter → Right)
    (slotLeft : Slot → Left) (slotRight : Slot → Right)
    (left : Left → Component) (right : Right → Component)
    (edge : ∀ x, left (letterLeft x) = right (letterRight x))
    (support : ∀ m, ∃ x, letterLeft x = slotLeft m ∧ letterRight x = slotRight m)
    (m : Slot) : left (slotLeft m) = right (slotRight m) := by
  obtain ⟨x, hl, hr⟩ := support m
  simpa only [hl, hr] using edge x

/-- A component returns inverse assignments on its own letters and absolute slots. -/
structure Matching (Letter Slot : Type) where
  place : Letter → Slot
  read : Slot → Letter
  read_place : ∀ x, read (place x) = x
  place_read : ∀ m, place (read m) = m

def untag {A B C : Type} {f : A → C} {g : B → C}
    (k : ∀ c, {a // f a = c} → {b // g b = c}) (a : A) : B :=
  (k (f a) ⟨a, rfl⟩).val

private theorem untag_val {A B C : Type} {f : A → C} {g : B → C}
    (k : ∀ c, {a // f a = c} → {b // g b = c}) (c : C) (a : {x // f x = c}) :
    untag k a.val = (k c a).val := by
  rcases a with ⟨x, rfl⟩
  rfl

/-- Classifying each letter and absolute slot by component permits independent solving.
    Both inverse laws survive forgetting the component tags. -/
def glue {Letter Slot Component : Type}
    (owner : Letter → Component) (region : Slot → Component)
    (localMatch : ∀ c, Matching {x // owner x = c} {m // region m = c}) :
    Matching Letter Slot where
  place := untag (fun c => (localMatch c).place)
  read := untag (fun c => (localMatch c).read)
  read_place x := by
    unfold untag
    exact (untag_val (fun c => (localMatch c).read) _ _).trans
      (congrArg Subtype.val ((localMatch (owner x)).read_place ⟨x, rfl⟩))
  place_read m := by
    unfold untag
    exact (untag_val (fun c => (localMatch c).place) _ _).trans
      (congrArg Subtype.val ((localMatch (region m)).place_read ⟨m, rfl⟩))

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
  constructor
  · rintro ⟨M, preserves, valid⟩ c
    let restricted : Matching {x // owner x = c} {s // region s = c} := {
      place := fun x => ⟨M.place x, (preserves x).trans x.property⟩
      read := fun s => ⟨M.read s, by rw [← preserves, M.place_read]; exact s.property⟩
      read_place := fun x => Subtype.ext (M.read_place x)
      place_read := fun s => Subtype.ext (M.place_read s) }
    exact ⟨restricted, fun t _ => valid t⟩
  · intro components
    classical
    let M := fun c => Classical.choose (components c)
    refine ⟨glue owner region M, fun x => (M (owner x) |>.place ⟨x, rfl⟩).property, ?_⟩
    intro t
    have eq : ((letters t).map fun x => (glue owner region M).place x.val) =
        ((letters t).map fun x => ((M (part t)).place x).val) :=
      List.map_congr_left fun x _ => untag_val (fun c => (M c).place) _ x
    rw [eq]
    exact Classical.choose_spec (components (part t)) t rfl

end Recognition
