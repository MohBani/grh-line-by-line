-- Excerpt of grh-compact New/Seesaw/AdmissibleComb.lean:32 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.AdmissibleComb

open Finsupp Function
variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)
namespace IsAdmissibleComb
variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)
attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk
include h

lemma excerpt_bind {e C} d' B' (H : ∀ x ∈ A, IsAdmissibleComb v' A' n d' p B' (v x)) (hd :
  d * d' ∣ e := by simp) (hB : p → B * |B'| ≤ C := by simp) : IsAdmissibleComb v' A' n e p C z := by
  obtain ⟨⟨c, hc, ⟨⟩⟩, ⟨⟩⟩ := h, hd; choose! r hr e using H
  use c.support.sum (⇑c • r), ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [↓← @linearCombination_apply α',
    sum, hc.1, Finset.mul_sum] <;> (try apply sum_mem) <;> try grind [IsAdmissibleCoeffs,
    Finset.sum_eq_zero, mul_mem, natCast_mem, mul_comm, mul_assoc]
  grw [← hB, ← hc.3 ⟨⟩, sum_mul, sum, ← le_abs_self, norm_sum_le, Finset.sum_comm, norm_mul_le]
  gcongr
  grw [← (hr _ (hc.1 _ ‹_›)).3 ⟨⟩, mul_sum, ← Finset.sum_filter_ne_zero, sum]; gcongr; aesop_cat

end IsAdmissibleComb
