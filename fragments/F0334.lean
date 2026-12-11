-- Excerpt of grh-compact New/Columns/TwistedHeckeType.lean:31 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.TwistedHeckeType

open Ideal IsSplitLevel QuadField Matrix NumberField Parameters Real Ideal.Quotient Data Finset
  Space
variable {P} (D : Data P) (ϑ) [PadicPlace D.N] [l : IsSplitLevel D.nonInducedPlaces D.N]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma Data.excerpt_norm_detCharAt_diagN_le {i} (hi : i ≤ 2 * D.m) k j S : ‖ιₚ (detCharAt
  (D.chainChar ϑ i).baseChange k (l.diagN (D.InitIndex j) S))‖ ≤ D.N ^ (2 * D.f * D.b) := by
  grw [norm_detCharAt_diagN_anti (n' := InitIndex _ j) bot_le, ← atPlaces_embedGL (diagN ..)]
  simp [detCharAt, -atPlaces_embedGL]
  erw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ (unitary _).one_mem.2,
    ← G.det_of_supportedOn (s := 1) disjoint_star
    (embedGL_mem_supportedOn _), mul_right_comm, rpow_mul_natCast (by simp), ← Finset.prod_const]
  gcongr
  erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
    ← U.inv_val_eq_conjTranspose, RingHom.map_det, congr($(adeleExtension_map_diagN ..)⁻¹.1.det)]
  split <;> grw [← D.w_le_two_mul_b hi τ] <;> simp [norm_p_eq_inv, NeZero.one_le, one_le_pow₀]
