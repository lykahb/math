module

import all Std.Sat.CNF.Sat
public import Obstruction
public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser

@[expose] public section

/-! Validate an UNSAT certificate against the actual round relation. Every input
clause is tested on the projection onto its own labels. The clause generator
can therefore be untrusted, and can discard any clauses before solving. -/
namespace LocalFlips
open Std.Sat Std.Tactic.BVDecide

def assignment (pairs : Array (Nat × Nat)) (m : List Nat) (v : Nat) : Bool :=
  let pair := pairs[v]?.getD (0, 0)
  (m.filter (fun z => z == pair.1 || z == pair.2)).head? == some pair.1

def support (pairs : Array (Nat × Nat)) (c : CNF.Clause Nat) : List Nat :=
  c.literals.flatMap fun lit =>
    let pair := pairs[lit.1]?.getD (0, 0)
    [pair.1, pair.2]

private theorem assignment_restrict (pairs : Array (Nat × Nat)) (m : List Nat)
    (c : CNF.Clause Nat) (lit : Literal Nat) (hl : lit ∈ c.literals) :
    assignment pairs (m.filter (support pairs c).contains) lit.1 =
    assignment pairs m lit.1 := by
  let pair := pairs[lit.1]?.getD (0, 0)
  have ha : pair.1 ∈ support pairs c := List.mem_flatMap.mpr ⟨lit, hl, by simp [pair]⟩
  have hb : pair.2 ∈ support pairs c := List.mem_flatMap.mpr ⟨lit, hl, by simp [pair]⟩
  have filters : ((m.filter (support pairs c).contains).filter
      (fun z => z == pair.1 || z == pair.2)) = m.filter (fun z => z == pair.1 || z == pair.2) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    by_cases za : z = pair.1
    · subst z
      simp [ha]
    by_cases zb : z = pair.2
    · subst z
      simp [hb]
    · simp [za, zb]
  exact congrArg (fun w : List Nat => w.head? == some pair.1) filters

def pairsOf (n : Nat) : Array (Nat × Nat) :=
  ((identityWord n).flatMap fun a =>
    ((identityWord n).filter (a < ·)).map (a, ·)).toArray

def clauseCheck (xs ys : List Nat) (pairs : Array (Nat × Nat)) (c : CNF.Clause Nat) :=
  let select := (support pairs c).contains
  allMiddles (xs.filter select) (ys.filter select) fun m => c.eval (assignment pairs m)

private theorem eval_of_check {xs ys m : List Nat} (nd : xs.Nodup)
    (l : OneRound xs m) (r : OneRound m ys) (pairs : Array (Nat × Nat)) (c : CNF.Clause Nat)
    (chk : clauseCheck xs ys pairs c = true) : c.eval (assignment pairs m) = true := by
  have h := projected_middle_passes nd l r (support pairs c).contains _ chk
  obtain ⟨lit, hl, hit⟩ := List.any_eq_true.mp (show c.eval _ = true from h)
  apply List.any_eq_true.mpr
  exact ⟨lit, hl, by simpa only [assignment_restrict pairs m c lit hl] using hit⟩

/-- The reader only constructs data. Both semantic validity and UNSAT are checked
on the very same resulting formula. Variables in DIMACS are one-based. -/
def readFormula (s : String) : CNF Nat := Id.run do
  let mut clauses := #[]
  for line in s.splitOn "\n" do
    if line.startsWith "p " || line.isEmpty then continue
    let lits := (line.splitOn " ").filterMap fun word => do
      let i ← word.toInt?
      if i == 0 then none else some (i.natAbs - 1, decide (i > 0))
    clauses := clauses.push (.ofLiterals lits)
  return ⟨clauses⟩

def checkRefutation (xs ys : List Nat) (dimacs trace : String) : Bool :=
  let f := readFormula dimacs
  f.clauses.all (clauseCheck xs ys (pairsOf xs.length)) &&
    match LRAT.parseLRATProof trace.toByteArray with
    | .ok actions => LRAT.check actions f
    | .error _ => false

theorem checkRefutation_sound {xs ys : List Nat} {dimacs trace : String} (nd : xs.Nodup)
    (h : checkRefutation xs ys dimacs trace = true) : ¬ TwoRound xs ys := by
  obtain ⟨hm, ht⟩ := Bool.and_eq_true_iff.mp h
  cases parsed : LRAT.parseLRATProof trace.toByteArray with
  | error _ => simp [parsed] at ht
  | ok actions =>
    have unsat := LRAT.check_sound actions (readFormula dimacs) (by simpa [parsed] using ht)
    rintro ⟨m, l, r⟩
    have yes : (readFormula dimacs).eval (assignment (pairsOf xs.length) m) = true :=
      Array.all_eq_true.mpr fun i hi => eval_of_check nd l r _ _ (Array.all_eq_true.mp hm i hi)
    rw [unsat] at yes
    contradiction

end LocalFlips
