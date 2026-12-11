-- Excerpt of grh-compact New/TwistedHecke/InterlacingCone.lean:40 at commit 72fead1, modified as described in REFERENCE.md.
import New.TwistedHecke.InterlacingCone

open Fin Finset Set ENNReal Equiv Fintype LinearMap Matrix MeasureTheory Tuple
variable {k m : ℕ} {T : Type} [Add T] [One T] (v : T → Bool) (P : ℝ) (k' : ℕ)
omit [Add T] [One T] in

lemma excerpt_isBounded_inter_slab [Fintype T] (D : T → ℝ) Y :
    Bornology.IsBounded (Y ∩ slab k D) := (Metric.isBounded_Icc ..).subset fun _ ⟨_, h, g⟩ ↦
    ⟨h, fun x ↦ (single_le_sum (fun b _ ↦ h (b, _)) (by simp)).trans (g _).2⟩
