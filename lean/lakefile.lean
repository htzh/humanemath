import Lake
open Lake DSL

package humanemath where
  leanOptions := #[⟨`maxHeartbeats, (200000 : Nat)⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.37.1"

require subverso from git
  "https://github.com/leanprover/subverso" @ "main"

@[default_target]
lean_lib ComplexModular where
  globs := #[.submodules `ComplexModular]

@[default_target]
lean_lib FLTForHuman where
  globs := #[.submodules `FLTForHuman]

@[default_target]
lean_lib RiemannFlow where
  globs := #[.submodules `RiemannFlow]
