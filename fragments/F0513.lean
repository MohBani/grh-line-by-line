-- Excerpt of grh-compact New/Selmer/RibetElement.lean:42 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.RibetElement

open Module CoeffRing ENNReal Filter Finset Fintype Function Lift Matrix NeZero NumberField
  Polynomial Matrix.Module
attribute [-instance] NormedAlgebra.toAlgebra Subalgebra.isScalarTower_left
attribute [-simp] IsUnit.dvd length_eq_zero
variable {ℓ} [ThePrime ℓ] {P} {D : Data P} {K Y n r : Type} [Fintype n] [Fintype r]
  {t ν : ℕ} {w} {τ φ : K → AbsGal D} {u : Y → GalRep ℓ D.E n} {O : CoeffRing ℓ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem obeyingCocycles.excerpt_mem_selmerModule [Fintype Y] {u : Y → AbsGal D →* Matrix n n O} (hc : ∀ x,
  Continuous (u x)) {S} (hS : ∀ g ∈ inertiaAbove Sᶜ, ∀ x, u x g = 1) {ρ : _ →* Matrix r r O} {b c L}
  (h : c ∈ obeyingCocycles u ρ b) [NeZero b] (l : c ∈ obeying L _) : c ∈ selmerModule ρ S L _ := by
  choose k _ p H using exists_graph_subrepresentation u _ h
  refine mem_selmerModule_iff.2 ⟨mem_obeying_cocycleRels.1 h.1, fun g k ↦ congr($(@p ⟨_, H g 0⟩ 0
    (by ext; simp [*])).1.2), l, (IsLocallyConstant.iff_exists_open _).2 fun g ↦ ⟨_, (continuous_pi
    (hc · |>.matrix_map (Ideal.span {b ^ k}).continuous_mkQ)).1 {_} (by simp), rfl, fun h K ↦ ?_⟩⟩
  choose w hw using (Ideal.mk_span_eq_iff_dvd_sub.1 congr($K · · ·))
  exact congr($(@p ⟨_, H h 0⟩ ⟨_, H g (of ∘ w)⟩ (by ext; simp [← hw])).1.2)

