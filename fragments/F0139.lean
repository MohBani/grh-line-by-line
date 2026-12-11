-- Excerpt of grh-compact New/Rows/Carrier.lean:42 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.Carrier

open Subgroup Fintype IsLevel MatMul Matrix MeasureTheory Space WeilData Ideal.Quotient
variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype b] {𝔪}

lemma excerpt_isRapid_modKernel {s t} (S : Space E n s) (V : Space E b t) a β (h𝔪 : Nonempty 𝔪.places) {Ψ}
    (hΨ : ∀ y, Ψ y ≠ 0 → HasLeftInv y) P h : S.IsRapid (modKernel S V a β 𝔪 Ψ P · h)
  | B => let ⟨_, _, _, c⟩ :=
      pairTheta_modDatum_decay S V a β h𝔪 hΨ B; ⟨_, (c _ h · (weightedNorm_polyVector_ne_top _ P))⟩
