-- Excerpt of grh-compact New/Selmer/ValueFamilies.lean:92 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.ValueFamilies

open AutChar AlgHeckeChar Complex Data Finset HeckeChar Matrix
variable {P} {D : Data P} {ℓ} [ThePrime ℓ]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_invAvatar_eq_of_artinMap_eq [PadicIso ℓ] {τ : D.TameChar} {x} {g : AbsGal D} (H :
  artinMap (AbsGal D) x = g) : τ.invAvatar g = ιℓ
  (τ.toAutChar.baseChange.finPart x)⁻¹ := ((exists_avatar.choose_spec _).2 x g H).trans
  (by simp [HasWeight.toAlgebraic, IsHeckeOfType.toAlgebraic])

