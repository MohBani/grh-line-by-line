-- Excerpt of grh-compact New/Selmer/LevelPlacesChosen.lean:34 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LevelPlacesChosen

open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight
variable {P} (D : Data P) (ℓ) [ThePrime ℓ]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
@[grind .] theorem excerpt_placesDividing_union_subset_badPlaces w : w ∈ placesDividing _ ℓ ∪ placesAboveG D →
  w ∈ badPlaces D ℓ := by
  simp_all [badPlaces, placesAboveG, placesDividing, Data.gProd, w.2.mul_mem_iff_mem_or_mem, or_imp]

