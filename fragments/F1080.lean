-- Excerpt of grh-compact New/Selmer/LevelPlacesChosen.lean:40 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LevelPlacesChosen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight
variable {P} (D : Data P) (ℓ) [ThePrime ℓ]
variable {D ℓ}

@[simp, grind =] lemma excerpt_star_mem_placesAboveG {v} : star v ∈ placesAboveG D ↔
  v ∈ placesAboveG D := by simp [placesAboveG]
