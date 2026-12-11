-- Excerpt of grh-compact New/Seesaw/AdmissibleComb.lean:52 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.AdmissibleComb

open Finsupp Function
variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)
namespace IsAdmissibleComb
variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)
attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk
include h

lemma excerpt_of_eq_isOfFinOrder_smul : (∀ x ∈ A, ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ y ∈ A', v x = ζ • v' y) →
    IsAdmissibleComb v' A' n d p B z :=
  (h.bind 1 1 ·) ∘ by grind [smul_of_eq_zero_or_isOfFinOrder, single]

end IsAdmissibleComb
