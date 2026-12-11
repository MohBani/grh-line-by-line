-- Excerpt of grh-compact New/Filling/LatticeChart.lean:19 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LatticeChart

namespace Filling
section
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} [σ : Side] {γ}

lemma excerpt_enorm_besselKernel y : ‖S.besselKernel γ y‖ₑ =
  (∏ v, ‖(S.besselSys v).W σ (y v)‖ₑ) * ∏ v, ‖(S.besselSys v).W σ (((S.ratToInf γ)⁻¹ * y) v)‖ₑ := by
  simp [enorm]; norm_cast; simp [← sq_eq_sq₀, PiLp.nnnorm_eq_of_L2, besselKernel, besselFn,
    mul_pow, ← Finset.prod_pow, Fintype.sum_prod_type, Fintype.prod_sum, Fintype.sum_mul_sum]

end
end Filling
