-- Excerpt of grh-compact New/Selmer/RankOneDenominator.lean:20 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.RankOneDenominator

variable {P} {D : Data P} {n} [Fintype n] (Y : LValueData D.E n) (z)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem LValueData.excerpt_inner_twistedCentralOp x y : inner ℂ x (Y.twistedCentralOp z y) =
  inner ℂ (Y.twistedCentralOp z⁻¹ x) y := by with_unfolding_all simpa [twistedCentralOp,
  ← Circle.coe_inv_eq_conj, ← MonoidHom.inr_apply, field] using!
  (congr(_ * $(smoothPairing_formTranslation _ _ (Y.centralRep z⁻¹ x).toSmoothForm
  y.toSmoothForm)) : (Y.centralRep z (Y.centralRep z⁻¹ x)).innerAt 1 (Y.centralRep z y) = _)

