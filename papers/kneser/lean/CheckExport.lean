import Lake.Check.Compare
import Lake.Check.Axioms
import Lean.Data.Json

/-!
# Compare a Mathlib-only statement export with the full proof export

Run with Lean 4.35.0. No project or Mathlib modules are imported here.
For each pair we check the closed theorem's literal type. Then use
Lake's comparator on the proposition definitions themselves, with
no definition holes. The independent input needs no dummy proofs.
The separate kernel replay is essential.
-/

open Lean Lake.Check

set_option autoImplicit false

private def allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

private def primitives : Array Name := #[
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod, ``Nat.beq,
  ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
  ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String, ``String.mk,
  ``Char, ``optParam, ``autoParam, ``semiOutParam, ``outParam,
  ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind
]

private def compareExports (q p : LeanExport.ExportedEnv)
    (pairs : Array (Name × Name)) (targets : Array Name) : Except String Unit := do
  if targets.isEmpty || pairs.isEmpty then throw "Empty target list"
  for name in targets do
    let some (.thmInfo _) := p.constMap[name]?
      | throw s!"Missing theorem {name}"
  for (proof, statement) in pairs do
    if !(targets.contains proof) then throw s!"Theorem {proof} is not a target"
    if q.constMap.contains proof then throw s!"The independent input contains proof {proof}"
    let some (.defnInfo s) := q.constMap[statement]?
      | throw s!"Missing proposition definition {statement}"
    unless s.levelParams.isEmpty && s.type == .sort .zero && s.safety == .safe do
      throw s!"Expected a safe, closed proposition at {statement}"
    let some (.thmInfo t) := p.constMap[proof]? | throw s!"Missing theorem {proof}"
    unless t.levelParams.isEmpty && t.type == .const statement [] do
      throw s!"Theorem {proof} does not have literal type {statement}"
  let roots := primitives ++ allowed ++ pairs.map Prod.snd
  compareAt q p #[] #[] roots
  for name in p.constOrder do
    if let some (.axiomInfo _) := p.constMap[name]? then
      if !(allowed.contains name) then throw s!"Prohibited axiom declaration {name}"
  checkAxioms p targets #[] allowed

private def readExport (path : String) : IO LeanExport.ExportedEnv := do
  let stream ← IO.FS.Handle.mk path .read
  LeanExport.parseStream (.ofHandle stream)

def main (args : List String) : IO Unit := do
  let [statements, proof, jsonfile, targetsfile] := args
    | throw <| IO.userError "Expected the statement export, proof export, pair JSON and targets text"
  let obj ← IO.ofExcept ((Json.parse (← IO.FS.readFile jsonfile)) >>= Json.getObj?)
  let mut pairs := #[]
  for (k, v) in obj.toList do
    let v ← IO.ofExcept v.getStr?
    pairs := pairs.push (k.toName, v.toName)
  let lines ← IO.FS.lines targetsfile
  let targets := (lines.filter (!·.isEmpty)).map (fun s => s.trimAscii.toString.toName)
  let q ← readExport statements
  let p ← readExport proof
  IO.ofExcept (compareExports q p pairs targets)
  IO.println s!"Lake comparison passed for {pairs.size} literal closed types and all primitives."
  IO.println s!"Lake axiom traversal passed for {targets.size} theorems."
  IO.println s!"Declarations in independent input {q.constMap.size}, in proof {p.constMap.size}."
