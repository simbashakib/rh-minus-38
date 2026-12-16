import Lean

/- Replay the binder substitution using Lean's own expression operations.
Closed subterms are opaque atoms with their original IDs. This checks the
shape of the substitution. The separate kernel replay checks the actual terms. -/
open Lean

def main : IO Unit := do
  let mut nodes : Std.HashMap Nat Expr := {}
  for line in (← IO.FS.lines "verification/beta.trace") do
    let get := fun (s : String) => nodes[s.toNat!]!
    let i :: tag :: xs := line.splitOn " " | throw (IO.userError line)
    let e ← match tag, xs with
      | "atom", [] => pure (mkConst (.num .anonymous i.toNat!))
      | "bvar", [j] => pure (mkBVar j.toNat!)
      | "app", [f,a] => pure (mkApp (get f) (get a))
      | "lam", [t,b] => pure (mkLambda `x .default (get t) (get b))
      | "forallE", [t,b] => pure (mkForall `x .default (get t) (get b))
      | "letE", [t,v,b] => pure (mkLet `x (get t) (get v) (get b))
      | "proj", [s] => pure (Expr.proj `P 0 (get s))
      | _, _ => throw (IO.userError line)
    nodes := nodes.insert i.toNat! e
  let general := nodes[93308899]!
  let args := #[nodes[976]!, nodes[44734]!, nodes[6356837]!]
  let specialised := (mkAppN general args).headBeta
  unless specialised == nodes[93309845]! do
    throw (IO.userError "Modulus-one specialisation differs")
  let original := (mkApp nodes[6357026]! general).headBeta
  let partialApp := mkAppN general args
  let reduced := original.replace fun e => if e == partialApp then some specialised else none
  unless reduced == nodes[93309855]! && !reduced.hasLooseBVars do
    throw (IO.userError "Final proof differs or is open")
  IO.println "Lean.Expr checked both substitutions. The resulting proof is closed."
