-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:171 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
open Finset Fint

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let χ^{M_ω} = 1 and l ≠ 0. A pure tensor over the chosen places above g with one factor ∑
χ(det h)⁻¹h, summed over the invertible h = 1 + u l, has product zero with the good
idempotent e₀. -/
theorem Data.excerpt_reflectionSum_mul_e₀ {P} (D : Data P) {x} i {χ l} (hχ : χ ^ P.Mω D.s = 1) (hl : l ≠ 0)
    (e : x i = reflectionSum χ l) : piTensorElem x * D.e₀ = 0 := by erw [mul_sum, sum_map,
  sum_eq_zero fun _ o ↦ piTensorElem_mul_eq_zero i (e ▸ reflectionSum_mul_labelIdem
  (((mem_filter.1 (Fintype.mem_piFinset.1 o _)).2.1 _).2 _ (charName_pow_eq_one hχ)) hl)]

end
