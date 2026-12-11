-- Excerpt of grh-compact New/Seesaw/BesselGeneric.lean:27 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.BesselGeneric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

variable {P} (D : Data P) {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η}
  [Frame 𝔰 ε] (h : S.Fits V l kw Y η)

/-- The isomorphism that translates a column on X₀ by the central element `Data.latticeScale` 0,
then takes its values at the class representatives in the coordinates of
`Filling.Fits.columnCoords`. -/
noncomputable def Data.excerpt_columnCoords :=
  .ofBijective _ (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.columnCoords
