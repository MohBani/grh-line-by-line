-- Excerpt of grh-compact New/Lift/LongGap.lean:430 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.LongGap

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice
namespace Lift.KummerChart
variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L : JumpLattice O} {x :
  L.Ambient} {l A : ℕ} {i : Letter} {o : ℤ → ℤ} {S : PairingSide O} (hl : 0 < l) (l : ℕ)
open algebraMap

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let l > 0, s = w(s) + E·t(s) on S, w(s) ∈ Λ. Let v_a, c lie in Cs, the x in 𝒩 at i with
exponents `Lift.KummerChart.stdExponent` l and all gx − x of exponents sd l A
(`Lift.KummerChart.JumpLattice.shiftedStd`). If ∑ s_a v_a − f(E)c has exponents sd l o, o ≤ A, then
∑ w(tⁿs_a)v_a − f_n c lies in Cs, with exponents sd l o', o'(u) = A if o(u) > n, else 0. -/
lemma JumpLattice.excerpt_coeff_mem_constantsModE {l A : ℕ} {i : Letter} {o : ℤ → ℤ} (hl : 0 < l) {w : _ →
  WittFq k.f} {t} (e : ∀ s, s - w s = k.E * t s) {m} {v : Fin m → _} (hv : ∀ a,
  v a ∈ L.constantsModE l A i) {c} (hc : c ∈ L.constantsModE l A i) n (s : _ → _) (f : ℤ[X]) (ho :
  ∀ u, o u ≤ A) (H : ∑ a, s a • v a - aeval k.E f • c ∈ withExponents i (shiftedStd l o)) :
  let d := ∑ a, (w (t^[n] (s a)) : k.S) • v a - f.coeff n • c
  d ∈ L.constantsModE l A i ∧ d ∈ withExponents i (shiftedStd l (if o · ≤ n then 0 else A)) := by
  induction' n using Nat.caseStrongRecOn with n ih generalizing s f o <;> have K := by simpa [
    add_smul, mul_smul, ← smul_sum, add_sub_add_comm, ← smul_sub, Int.cast_smul_eq_zsmul] using
    (funext (eq_add_of_sub_eq <| e <| s ·) ▸ f.X_mul_divX_add ▸ H :)
  refine ⟨?a, mem_withExponents_of_le (mem_withExponents_of_deep (lo := shiftedStd l (1 ⊓ o ·))
    ((add_mem_cancel_left (by simpa using! (frobEUnit_zpow_mem_withExponents 0 1
    (sub_mem (sum_smul_mem _ _ fun a _ ↦ (hv a).1.2) (smul_mem _ _ hc.1.2))))).1
    (mem_withExponents_of_le K)) ?a.2)⟩
  exact sub_mem (sum_mem fun a _ ↦
    ⟨smul_mem (locLetterPart ..) _ (hv a).1, fun ⟨_, γ, rfl⟩ ↦ by simpa [fixes,
    S_smul, frobGroup_smul_smul, smul_sub] using (smul_mem _ _ ((hv a).2 ⟨_, γ, rfl⟩))⟩) (by bound)
  simpa using ih _ .refl _ f.divX ((sub_one_lt _).le.trans <| ho ·) (Eq.subst (by
    simp [inv_smul_eq_iff]; rfl) (frobEUnit_zpow_mem_withExponents 0 (-1)
    (sub_mem K (mem_withExponents_of_le (ih 0 bot_le _ _ ho H).2))))

end Lift.KummerChart
