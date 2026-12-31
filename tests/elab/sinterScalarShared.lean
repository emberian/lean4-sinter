import Lean

/-! A tagged immediate has no reference-count header. Exercise IsShared in
the interpreter before the metaprogram JIT reaches its call threshold. -/

open Lean

private unsafe def checkScalar : CoreM Unit := do
  let body := IR.FnBody.vdecl ⟨1⟩ .tobject (.lit (.num 17))
    (.vdecl ⟨2⟩ .uint8 (.isShared ⟨1⟩) (.ret (.var ⟨2⟩)))
  IR.addDecl (.fdecl `scalarSharedProbe #[] .uint8 body {maxVar := 2, maxJp := 0})
  let result ← IO.ofExcept <| (← getEnv).evalConst UInt8 {} `scalarSharedProbe false
  unless result == 1 do throwError "a tagged immediate cannot be reused"

#eval checkScalar
