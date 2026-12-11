-- Excerpt of grh-compact New/RealPlace/LocalTheorem.lean:178 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.LocalTheorem

noncomputable section
open Matrix MeasureTheory Measure ENNReal Fintype ComplexConjugate InnerProductSpace Level Finset
  Function RCLike Place
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] {ι}
  [Fintype ι] {m} {𝔰 : Shape} (j : ℕ) {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} (p q : ℕ → Aˣ)
  {ξ : Aˣ} {I : Type} [Fintype I] (W W' : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ Γ' : Gauge F)
attribute [local simp] mul_assoc div_eq_mul_inv formIntegrand formIntegrandOne
  Fin.prod_univ_castSucc floorModulus floorForm lintegral_prod lintegral_mconv_symm
  ENNReal.inv_mul_cancel_left ENNReal.mul_inv_cancel prod_range coe_weylRatio weylRatio_inv
variable {j p q W W' x} (hk : F.IsCut W) (hk' : IsBessel W' F.g⁻¹) (hj : j ≤ 𝔰.ϱ) (hp :
  Γ.IsHead j p) (hx : x ∈ F.positions)

lemma Level.excerpt_enorm_floorForm_le ω : ‖F.floorForm j p q W ω‖ₑ ≤ F.headDensity j p q * ∫⁻ x,
  F.formModulus j p q W x ω ∂F.groupMeasure := by
  grw [floorForm, enorm_mul, enorm_integral_le_lintegral_enorm, lintegral_prod_le, ← ofReal_norm]
  simp [formModulus]; grw [ofReal_toReal_le]

end
