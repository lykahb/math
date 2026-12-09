module

public import Round

@[expose] public section

/-! Positive certificates for the two maximal run rectangles in Corollary 6. -/
namespace LocalFlips

/-- Read the cells by rows, numbering their values down successive columns from 1. -/
def rectangle (rows cols : Nat) : List Nat :=
  (List.range rows).flatMap fun i => (List.range cols).map fun j => j * rows + i + 1

-- In the four supplied trees a numeral denotes a leaf, ◇ keeps the two
-- blocks in order, and ⋈ exchanges them. Their shared middle orders are
-- the two positive entries in data/run-grid.json.
local instance (n : Nat) : OfNat Tree n where ofNat := .leaf n
local infixr:65 " ◇ " => Tree.join false
local infixr:65 " ⋈ " => Tree.join true

theorem rectangle_three_seven : TwoRound (identityWord (3 * 7)) (rectangle 3 7) := by
  let first : Tree :=
    (1 ◇ 2) ◇ (((3 ◇ 4) ⋈ (5 ◇ ((6 ⋈ ((7 ⋈ 8) ◇ (9 ⋈ (10 ◇
      ((11 ◇ 12) ⋈ (13 ◇ (14 ⋈ (((15 ⋈ 16) ◇ (17 ⋈ 18)) ⋈ 19)))))))) ◇ 20))) ◇ 21)
  let second : Tree :=
    1 ◇ (((((2 ◇ (5 ◇ 8)) ⋈ ((7 ◇ 10) ◇ (13 ◇ (19 ⋈ 16)))) ◇
      ((15 ◇ 18) ⋈ ((17 ⋈ (14 ⋈ 11)) ◇ ((12 ⋈ 9) ⋈ (6 ⋈ (20 ◇ 3)))))) ⋈ 4) ◇ 21)
  exact ⟨first.target, first.realizes, second.realizes⟩

theorem rectangle_four_four : TwoRound (identityWord (4 * 4)) (rectangle 4 4) := by
  let first : Tree :=
    (1 ◇ (2 ◇ 3)) ◇ (((4 ◇ 5) ⋈ (6 ◇ (((7 ◇ 8) ⋈
      (((9 ⋈ 10) ◇ (11 ⋈ (12 ⋈ 13))) ⋈ 14)) ◇ 15))) ◇ 16)
  let second : Tree :=
    1 ◇ (((((2 ◇ (3 ⋈ (6 ◇ (14 ⋈ 10)))) ⋈ (9 ◇ 13)) ◇
      (12 ⋈ ((11 ⋈ 7) ◇ (8 ⋈ (15 ◇ 4))))) ⋈ 5) ◇ 16)
  exact ⟨first.target, first.realizes, second.realizes⟩

#print axioms rectangle_three_seven
#print axioms rectangle_four_four

end LocalFlips
