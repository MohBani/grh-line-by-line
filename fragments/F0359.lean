-- Excerpt of grh-compact New/Columns/SizeEstimates.lean:50 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.SizeEstimates

open Nat ArithmeticFunction Finset NeZero NumberField Real Space Subgroup
namespace Data
variable {P} (D : Data P) (σ : ℂ ≃+* ℂ) {n : Type} [Fintype n] {K : Subgroup (Gf D.E n)}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma excerpt_norm_map_star_piG_sq : ‖σ (star (D.piG : P.K).1)‖ ^ 2 = D.gProd := by
  simpa [-RingHom.coe_comp, gProd, sq] using! congr(‖σ.toRingHom.comp (star P.K.val.1) $D.norm_piG‖)

end Data
