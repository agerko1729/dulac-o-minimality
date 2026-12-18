import Lake.Check.Compare
import Lean.Data.Json

/-! Positive and negative controls on the independent mathematical statement.
The root is a definition with no comparison holes. -/
open Lean Lake.Check
private def readExport (path : String) : IO LeanExport.ExportedEnv := do
  let stream ← IO.FS.Handle.mk path .read
  LeanExport.parseStream (.ofHandle stream)

def main (args : List String) : IO Unit := do
  let [original, shift, functions] := args
    | throw <| IO.userError "Expected the reference, shift mutation, and language mutation."
  let ref ← readExport original
  let cmp := fun other => compareAt ref other #[] #[] #["KneserChallenge.Statement".toName]
  IO.ofExcept (cmp ref)
  IO.println "Accepted the unmodified challenge."
  for (path, symbol) in [(shift, "KneserChallenge.Coordinate"),
                         (functions, "KneserChallenge.expansion")] do
    let other ← readExport path
    let .error msg := cmp other | throw <| IO.userError "Accepted a changed definition."
    IO.println msg
    let .error inner := compareAt ref other #[] #[] #[symbol.toName]
      | throw <| IO.userError s!"Accepted the mutated definition of {symbol}."
    IO.println inner
