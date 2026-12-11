-- Excerpt of grh-compact New/Selmer/RankOneDenominator.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.RankOneDenominator

variable {P} {D : Data P} {n} [Fintype n] (Y : LValueData D.E n) (z)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a lift datum Y and z in U(1)(𝔸_f), the operator `LValueData.twistedCentralOp` at z⁻¹ carries
the kernel form `LValueData.kernelForm` at g to the kernel form at gz. -/
theorem LValueData.excerpt_twistedCentralOp_kernelForm g : Y.twistedCentralOp z⁻¹ (Y.kernelForm g) =
  Y.kernelForm (g * z) := Subtype.ext
  (by ext k : 2; let ν := U.det (by simp) z⁻¹; simpa [kernelValue, ← mul_apply_eq_comp, ← map_mul,
  eq_inv_smul_iff₀, show scalarFin _ ν = z⁻¹ by ext; simp [ν, Gf.atPlace, scalarFin, U.det]] using!
  congr(Y.kernelValue 1 ($(pairWeilFinite_scalarFin Y.auxPair.a Y.auxPair.b ν ν) _).1 (g * z) k))

