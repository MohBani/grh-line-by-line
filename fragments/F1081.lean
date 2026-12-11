-- Excerpt of grh-compact New/Selmer/LevelPlacesChosen.lean:48 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LevelPlacesChosen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight
variable {P} (D : Data P) (ℓ) [ThePrime ℓ]
variable {D ℓ}

@[fun_prop] lemma excerpt_continuous_cycInv : Continuous (cycInv ℓ D.E (PadicAlgCl ℓ)) :=
  continuous_coe_inv.comp continuous_cycCharIn
