-- Excerpt of grh-compact New/RealPlace/ComplexGauge.lean:154 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.ComplexGauge

open Fin Sum Complex ComplexOrder ENNReal EuclideanSpace Filling Fintype Level Matrix MeasureTheory
  Metric ProbabilityTheory Real Set Shape Size WithLp Fin.NatCast MeasureTheory.Measure
  Norms.L2Operator
variable {𝔰 ρ s b} (hF : RealPlaceSizes 𝔰 ρ s b) {L : ℝ}
attribute [local simp ←] ofReal_coe_nnreal ENNReal.ofReal_mul ENNReal.ofReal_pow dotProduct_mulVec
attribute [local simp] star_mulVec MeasureTheory.volume_pi_closedBall Size.vecsOfSize inclMatrix
  pi_norm_le_iff_of_nonneg

lemma RealPlaceSizes.excerpt_ten_le (hF : RealPlaceSizes 𝔰 ρ s b) : 4 ≤ ρ :=
  hF.eight_mul_r_le_rho.trans' (by simp; bound)
