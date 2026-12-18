import Lake.Check.Compare
open Lean Lake.Check
set_option autoImplicit false

private def readExport (path : String) : IO LeanExport.ExportedEnv := do
  let stream ← IO.FS.Handle.mk path .read
  LeanExport.parseStream (.ofHandle stream)

def main (args : List String) : IO Unit := do
  let [orig, compact, a, b, c, u, v, w] := args
    | throw <| IO.userError "Expected eight inputs."
  let names : List Name := [`Speissegger.GlobalSections.Spherical,
    `Speissegger.Square.Claim, `Speissegger.Cubic.hit,
    `Speissegger.AlgebraicSections.Spherical, `Speissegger.Puiseux.Steps,
    `Speissegger.Strata.Claims]
  let q ← readExport orig
  let small ← readExport compact
  for nm in names do
    IO.ofExcept (compareAt q small #[] #[] #[nm])
    IO.println s!"Accepted original {nm}"
  for (nm, f) in names.zip [a, b, c, u, v, w] do
    let s ← readExport f
    if !s.constMap.contains nm then
      throw <| IO.userError s!"Invalid input: {nm}"
    match compareAt q s #[] #[] #[nm] with
    | .ok _ => throw <| IO.userError s!"Accepted change to {nm}"
    | .error msg =>
      if !(msg.contains nm.toString) then throw <| IO.userError msg
      IO.println s!"Rejected modification of {nm}: {msg}"
