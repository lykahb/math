import Std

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

private def untag {A B C : Type} {f : A → C} {g : B → C}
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

end Recognition
