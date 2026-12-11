-- Excerpt of grh-compact New/Seesaw/AdmissibleComb.lean:56 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.AdmissibleComb

open Finsupp Function
variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)
namespace IsAdmissibleComb
variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)
attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk
include h

lemma excerpt_map_bilinear {W} [AddCommGroup W] [Module ℂ W] (b : Z →ₗ[ℂ] Z' →ₗ[ℂ] W) (g :
  IsAdmissibleComb v' A' n d' p B'
  z') : IsAdmissibleComb (fun x ↦ b (v x.1) (v' x.2)) (A ×ˢ A') n (d * d') p (B * |B'|) (b z z') :=
  (h.map (b.flip _)).bind d' B' fun _ a ↦ (g.map _).bind 1 1 fun _ ↦ (single (_, _) ⟨a, ·⟩)

end IsAdmissibleComb
