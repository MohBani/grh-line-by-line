-- Excerpt of grh-compact New/Rows/RowVolume.lean:75 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.RowVolume

open Finset Fint LinearMap Module
variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For 1 ≤ j ≤ m, a subspace N that contains θ_{j,ϑ}^* y for every good form y on U(W_j) with a
Hecke eigensystem whose lift lies in the image of the idempotent of one good tuple contains all
lifts of good forms (the range of `Data.goodLift`). -/
theorem Data.excerpt_range_goodLift_le {ϑ} {j : D.LiftIndex} {N} (h : ∀ p, ∀ y ∈ D.goodForms _ ⊓ D.eigenPart _
  p, ∀ c ∈ D.goodTupleFamilies, D.auxLift ϑ j y ∈ (AuxPair.groupAlgAction _ (tupleIdem _ c)).range →
  D.auxLift ϑ j y ∈ N) : (D.goodLift ϑ j).range ≤ N := by
  erw [range_domRestrict, ← range_comp, range_le_iff_comap, eq_top_iff, ← iSup_eigenPart,
    iSup_le_iff]
  simp_intro p y a [e₀]
  exact sum_mem fun c k ↦ h p _ ⟨D.range_tupleIdem_le k ⟨y, rfl⟩,
    principalRep_mem_eigenPart _ _ a _⟩ c k ⟨_, (D.groupAlgAction_auxLift y).symm⟩

