-- Excerpt of grh-compact New/Seesaw/AdmissibleComb.lean:79 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.AdmissibleComb

open Finsupp Function
variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)
namespace IsAdmissibleComb
variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)
attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk
include h
omit h

lemma excerpt_normUnit_smul {C : ℂ} a (hd : d ≠ 0) : IsAdmissibleComb (C • v ·) A n d p B z →
  IsAdmissibleComb v A n 1 p (d * B) ((normUnit (a * C / d)).1 • a • z) := by
  rintro ⟨r, ⟨⟩, ⟨⟩⟩; convert smul_of_eq_zero_or_isOfFinOrder (ζ := normalize (a * C / d)) ⟨d • r,
    _, rfl⟩ _ using 1 <;> simp_all
    [sum_smul_index', ← mul_sum, hd.pos, or_iff_not_imp_left, normalize]; field_simp

end IsAdmissibleComb
