-- Excerpt of grh-compact New/RealPlace/VolumeKernel.lean:158 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.VolumeKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Fin ENNReal Finset MatMul Matrix Pointwise Submodule
open Fintype MeasureTheory Real ComplexOrder Norms.L2Operator IsHermInvolution
variable {𝔰 : Shape} (γ : 𝔰.G₁)
attribute [local simp] Matrix.mul_apply inclMatrix_gram_mul_eq_zero frameVolume castLE_injective
  ne_of_gt abs_of_pos frameGram
  inclMatrix_gram_mul_eq_self inclMatrix_gram_eq_zero forall_fin_succ' frameX₀Part
attribute [local simp ←] conjTranspose_submatrix

@[fun_prop] lemma excerpt_continuous_frameVolume : Continuous (@frameVolume 𝔰) := by fun_prop [frameVolume]

end
