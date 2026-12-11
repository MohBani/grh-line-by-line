-- Excerpt of grh-compact New/Curve/ConjugatesOfJets.lean:112 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.ConjugatesOfJets

open CMLattice Fintype Function stdLattice LinearMap Matrix MvPowerSeries NeZero Real Space
  Submodule Subtype
variable {P s n n'} [Fintype n] [Fintype n'] {κ e ea eb c K} {a b : AutChar (Parameters.E P s)} {ψ
  ψ'} {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'} {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ :
  IsLiftWeight n n' κ eb e} {S} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S) {ε :
  n → ℤˣ} (V : Space (Parameters.E P s) n ε)
namespace Parameters

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For characters a, b with given weights and tame parts, the action ω of a pair (g,h) of
finite points integral above p preserves the set Std_δ of data on Hom(I_n, I_{n'}) at ι. -/
theorem excerpt_pairWeil_mem_standardData {δ f} (ha : a.HasWeight e ψ) (hb : b.HasWeight ea ψ') (hf :
  f ∈ standardData _ δ) {g h} (hg : g ∈ integralAbove n p) (hh : h ∈ integralAbove n' p) :
  pairWeil (stdSpace ..) (stdSpace ..) a b ((1, g), 1, h) f ∈ standardData _
  δ := (standardData ..).smul_mem ⟨_, show ‖_‖ ≤ 1 by simp [AutChar.HasWeight.norm_padic_det, *]⟩
  (G.onHom_fin g h ▸ omega_mem_standardData (by simp_all [localLevel]) hf)

end Parameters
