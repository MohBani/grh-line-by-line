-- Excerpt of grh-compact New/Seesaw/AdmissibleComb.lean:44 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.AdmissibleComb

open Finsupp Function
variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)
namespace IsAdmissibleComb
variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)
attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk
include h

lemma excerpt_smul {c} (hc : c ∈ integralAway n) (hc' : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) :
  IsAdmissibleComb v A n d p B (c • z) := (h.map (c • 1)).bind 1 1
  (fun _ ↦ ⟨.single · c, by simp_all [apply_ite]⟩)

end IsAdmissibleComb
