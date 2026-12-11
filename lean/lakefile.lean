import Lake
open Lake DSL

package PaperBGeometryPort

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib PaperBGeometryPort where
  roots := #[`Chain3D, `PaperBCompletion, `PaperBSplitWheel, `PaperBUniform]
  globs := #[.submodules `Chain3D, .submodules `PaperBCompletion,
             .submodules `PaperBSplitWheel, .submodules `PaperBUniform]
