-- Excerpt of grh-compact New/Columns/ChainValuation.lean:94 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ChainValuation

open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued
variable {E : Type} (n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] (α : AutChar E) (c :
  NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
variable {n α c 𝔪 ψ}
variable {E n : Type} [Field E] [CMType E] [Fintype n] {κ} {e :
  InfinitePlace E → ℤ} {P} (D : Data P) {j : ℕ} (w :
  D.piPlaces) {K} [IsLevel (E := E) (n := n) K] (ϑ)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma excerpt_sub_translate {B k} {φ : AlgForm n κ e} (h : IsShort B φ) (hk : k ∈ Kf ..) : IsShort
  (4 * B) (φ - algFormRep _ _ k φ) := ⟨fun p _ _ ↦ ((integralFormsAt ⊤ 1).sub_mem ⟨⟨⟩, h.1 p⟩
  ⟨⟨⟩, fun g ↦ by simpa [weylGauge_mul, Kf_le_localLevel hk] using h.1 p (g * k)⟩).2, fun σ g ↦ by
  have := weylNormSq_nonneg (σ ∘ (φ.1 g + φ.1 (g * k)))
  simp [weylNormSq, mulVec_sub] at *
  linarith! [h.2 σ g, h.2 σ (g * k)]⟩
