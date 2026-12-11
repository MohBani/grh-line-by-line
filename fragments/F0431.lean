-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:188 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.HodgeExpansion

noncomputable section
namespace Lift.KummerChart.JumpLattice
open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)
variable {p : _} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O : _} {L A C :
  Lift.KummerChart.JumpLattice O} (b
  : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier) {x : L.Ambient} {y : A.Ambient}
variable {b} {i : Letter} {n : ℤ} {μ : L.Functional} {l : ℕ} {c : ℕ → ℤ → ℤ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Exponents add: for an equivariant O-bilinear b: A × L → C, if y, x have exponents c', c at
the letter i and c''_a(v) ≤ c'_a(u) + c_a(u') for allowed jumps with u + u' ≤ v, then b(y,
x) has exponents c''. -/
lemma excerpt_wittPairing_mem_withExponents {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}
  {y : A.Ambient} (hb : ∀ g y x, b (A.ρ g y) (L.ρ g x) = C.ρ g (b y x)) {c' c''} (hy :
  y ∈ A.withExponents i c') (hx : x ∈ L.withExponents i c) (H : ∀ a, ∀ u ∈ A.U (i.stepBack a),
  ∀ u' ∈ L.U (i.stepBack a), ∀ v ∈ C.U (i.stepBack a), u + u' ≤ v → c'' a v ≤ c a u' + c' a u) :
  wittPairing b y x ∈ C.withExponents i c'' := have F {μ x y n m} hx (hμ : μ ∈ C.forms) i u (H : ∀ᵉ
    (κ) (ν ∈ L.formsOfType i κ) (σ ∈ A.forms), (μ ∈ C.formsOfType i u → σ ∈ A.formsOfType i
    (u - κ)) → σ (m • y) * ν (m • x) ∈ hodgeFil n) : μ (m • wittPairing b y x) ∈ hodgeFil n :=
    (μ.congr_arg (baseChangePairing_map _ (hb _) ..)).subst (L.mem_hodgeFil_of_hodge_basis
    (smul_mem_fracSpan m hx) fun _ _ e D f d ↦ (fun I ↦ H _ _ e
    (D.restrictScalars _ ∘ₗ ((wittPairing b).restrictScalars₁₂ ..).compr₂ μ) I fun h ↦ ⟨I, fun t ↦
    hodgeFil_anti (by omega) (f _ (-u) (by simp [wittPairing_letterProj_left, h.2]))⟩) fun t ↦
    (d _ _ · (by simp [hb, hμ _])))
  ⟨⟨wittPairing_mem_saturateBy hy.1.1 hx.1.1 fun c d ↦ ⟨wittPairing_mem_saturateBy c.1 d.1
    (LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ ((wittPairing b).restrictScalars₁₂ ..) (by
    simp [mk_one_mem_ainfLattice]) _ _), fun n μ ↦ (F (kisinAinf_le_fracSpan d) · i 0 fun _ _ e _ f
  _ ↦ (mul_mem_hodgeFil (c.2 n _ f) (d.2 n _ e.1) :))⟩, mem_letterPart_iff_letterProj.1 hy.1.2 ▸
    wittPairing_letterProj_left x y ▸ letterProj_mem_letterPart⟩, fun a u _ μ t ↦
  F (kisinLocAinf_le_fracSpan hx.1.1) t.1 _ u fun _ _ e _ _ m ↦ valueAt_mem_of_hodgeFil_le
    ((hodgeFil ..).comap (.mulRight ..)) hy (m t) fun w s d z g ↦ valueAt_mem_of_hodgeFil_le (comap
    (.mulLeft _ z) _) hx e fun v r l _ f ↦ hodgeFil_anti (by grind) (mul_mem_hodgeFil g f)⟩

end Lift.KummerChart.JumpLattice
end
