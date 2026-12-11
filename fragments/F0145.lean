-- Excerpt of grh-compact New/Seesaw/AdmissibleComb.lean:48 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.AdmissibleComb

open Finsupp Function
variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)
namespace IsAdmissibleComb
variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)
attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk
include h

lemma excerpt_smul_of_eq_zero_or_isOfFinOrder {ζ : ℂ} (o : ζ = 0 ∨ IsOfFinOrder ζ) : IsAdmissibleComb v A n
  d p B (ζ • z) := have {R} [NormedField R] (f : ℂ →+* R) := o.elim (by aesop) (f.1.isOfFinOrder ·
    |>.norm_eq_one.le); h.smul (by tauto) fun _ σ ↦ this σ.toRingHom

end IsAdmissibleComb
