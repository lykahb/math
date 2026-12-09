module

public import Core12Certificate

@[expose] public section

namespace LocalFlips

def modThirteen : List Nat := (identityWord 12).map fun i => (5 * i) % 13

theorem modThirteen_excluded : ¬ TwoRound (identityWord 12) modThirteen :=
  Certificate.Core12.excluded

#print axioms modThirteen_excluded

end LocalFlips
