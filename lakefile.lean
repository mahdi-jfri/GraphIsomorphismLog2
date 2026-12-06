import Lake
open Lake DSL

package «graphIsomorphismLog2» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

-- Pinned to the revisions that AxiomMath/CFSG uses, so that `TauCeti.ClassificationStatement`
-- here is the statement CFSG proves, and so that CFSG's published build files apply.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
require TauCeti from git
  "https://github.com/TauCetiProject/TauCeti" @ "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"

-- The proofs of the classification of finite simple groups and of Maróti's theorem on the orders
-- of primitive groups. `Workspace/Cited/Facts.lean` imports them.
require cfsg from git
  "https://github.com/AxiomMath/CFSG" @ "b78a4e29973b8eaa19bd9f951f597338d80ff356"
require MarotiOrdersOfPrimitiveGroups from git
  "https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups.git" @ "024b9e6b063e6f74f60025cf52f70a0578f1eca0"

/-- The formalization. -/
@[default_target]
lean_lib «Workspace» where
  globs := #[.andSubmodules `Workspace]

/-- The statements of the two theorems for Turing machines, with `sorry`, for comparator. -/
@[default_target]
lean_lib «Challenge»

/-- The two theorems for Turing machines, proved. -/
@[default_target]
lean_lib «Solution»
