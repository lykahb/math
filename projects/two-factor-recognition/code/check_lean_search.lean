module

public import SearchBounds
meta import SearchBounds

@[expose] public section

open Recognition Recognition.CutTask

/-- Exercise the recursive path and compare it to whole-word or whole-task
enumeration. The tests include holes with no ordinary letters to assign. -/
def checkSearch : IO Unit := do
  let letters : List (Fin 3) := [0,1,2]
  let mut checks := 0
  for a in letters do
    for b in letters.erase a do
      let xs := a :: b :: ((letters.erase a).erase b)
      unless recognize letters xs == commonMiddle letters xs do
        throw (IO.userError s!"disagreement on {xs}")
      checks := checks + 1
  let small : List (CutTask (Fin 3)) := [
    ⟨[.atom 1], [.atom 0]⟩,
    ⟨[.atom 2], [.atom 0]⟩,
    ⟨[.hole 0,.hole 1,.hole 2,.hole 3], [.hole 1,.hole 3,.hole 0,.hole 2]⟩,
    ⟨[.hole 0,.hole 1,.hole 2,.hole 3], [.hole 2,.hole 3,.hole 1,.hole 0]⟩]
  for x in small do
    for y in small do
      let ts := [x,y]
      unless search (totalWeight ts+1) ts == direct ts do
        throw (IO.userError s!"disagreement on {repr ts}")
      checks := checks + 1
  let xs : List (Fin 4) := [0,1,2,3]
  let ys := [2,0,3,1]
  unless recognize xs ys && commonMiddle xs ys do
    throw (IO.userError "lost the four-letter common middle order")
  IO.println s!"{checks+1} Lean separator checks passed"
#eval checkSearch
