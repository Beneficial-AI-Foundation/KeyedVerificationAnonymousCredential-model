/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Construction

/-!
# The crs that the setup of μCMZ returns

`mem_support_setup` at the setup field of `μCMZBaseMACSyntax`, for `Anonymity/Bridge.lean`.
The statement is elaborated here, under the light import of `Construction.lean`: under the
imports of the anonymity modules, elaborating `mem_support_setup` at a group given by
`SampleableGroup F G` does not finish, while applying this theorem there needs no instance
search beyond the section variables.
-/

open OracleComp KVAC.Core

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]

/-- The crs that the setup of `μCMZBaseMACSyntax` can return are the nonzero elements of
`G`. -/
theorem mem_support_μCMZBaseMACSyntax_setup (gen : G) {secParam n : ℕ} (H : G) :
    H ∈ support ((μCMZBaseMACSyntax F gen).setup secParam n) ↔ H ≠ 0 :=
  mem_support_setup secParam n H

end KVAC.Schemes.MicroCMZ
