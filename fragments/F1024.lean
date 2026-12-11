-- Excerpt of grh-compact New/Filling/DegreeBounds.lean:61 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.DegreeBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

attribute [-simp] Fintype.card_pi
open Space Fintype Matrix Grading ProbabilityTheory
open Nat Finset Real
namespace Data
variable {P} (D : Data P)
local grind_pattern rowParameter_sub_mem => D.rowParameter v i, D.rowParameter v l

/-- With deg the degree `Filling.besselDegree` of `Data.filling` and w = `Data.nominalWeight`, the
number log deg + f Σ_{k−1 ≤ l < r} log l! lies between m(k−1) Σ_v log w(v) and mr Σ_v (log w(v) +
1/x), v over the f infinite places. -/
lemma excerpt_log_filling_besselDegree_mem_Icc : log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r,
  .log l ! ∈ Set.Icc (∑ v, D.m * ((D.k - 1) * log (D.nominalWeight v))) (∑ v,
  D.m * (D.r * (log (D.nominalWeight v) + D.x⁻¹))) := by
  rw [(?_ : D.filling.besselDegree = exp (∑ v, ∑ l ∈ Ico (D.k - 1) D.r,
    (∑ i ∈ range l, log (D.rowParameter v i - D.rowParameter v l) - .log l !)))]
  · simp; constructor <;> gcongr
    grw [← @range_mono (D.k - 1),
      ← (D.nominalWeight_le_w_sub 0 ‹_›).trans (c := _ - _)] <;> norm_cast
    any_goals grw [(rowParameter_sub_mem ..).2, @range_mono _ D.r, log_w_le]
    any_goals simp [(by grind : D.r - (D.k - 1) = D.m), HasLogBound.pos D]
    all_goals grind [log_nonneg, rowParameter]
  push_cast [Filling.besselDegree, (D.filling_fits.1 _).1, ↓card_rowIndex, exp_sum, exp_sub,
    weylDimensionPoly, ↓paramW_lt_iff, paramW]; congr!
  simp [prod_comm, prod_filter, reindex_equiv D.basisNumber.symm, prod_fin_eq_prod_range,
    ← mem_range, ← prod_div_distrib]
  apply prod_congr_of_eq_on_inter
  field_simp; norm_cast; simp [← prod_range_add_one_eq_factorial]
  all_goals grind [rowParameter, prod_range_reflect, Finset.prod_congr, exp_log, cast_pos]

end Data
