-- Excerpt of grh-compact New/Selmer/LevelPlacesChosen.lean:86 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LevelPlacesChosen

open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight
variable {P} (D : Data P) (ℓ) [ThePrime ℓ]
variable {D ℓ}
variable [PadicIso ℓ] {a : AutChar D.E} {e ψ} (h : a.HasWeight e ψ) (k j : ℤ)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_isChosen_chosenPlace {P} {D : Data P} {ϑ L} (h : L = D.levelPlaces ϑ) i :
  D.IsChosen (L.chosenPlace i) ∧ ϑ.ψ (L.chosenPlace i) = 1 ∧
  L.chosenPlace i ∈ placesAboveG D := by rcases L, h with ⟨⟨⟩, ⟨⟩⟩; grind [Data.chosen,
  placesAboveG, → D.levelNorm_mem_and_notMem_of_mem_Q, Data.IsChosen, ϑ.5]

