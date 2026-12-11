-- Excerpt of grh-compact New/Lift/LongGap.lean:132 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.LongGap

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice
namespace Lift.KummerChart.PairingSide
attribute [-simp] Equiv.Perm.coe_inv map_mul map_one smul_right_inj
variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} {c : S.C} {i : Letter} (S : PairingSide O) (i : Letter) (S' : PairingSide O) (c' :
  S.C) (i' : Letter) (e : ℕ) (o₁ o' : ℕ → ℤ → ℤ)
variable {S S' : PairingSide O} {c : S.C} {i : Letter} {c' :
  S'.C} {l κ s e e' : ℕ} {o} {o' o₁ : ℕ → ℤ → ℤ} {o₂ o₃ x w y} {P : S.SidePairing S'} {n} (hK :
  n ∈ P.thirdSide.pointsOver 1 (i.stepBack l) κ o₂ o₃ ∧ ∀ a, Antitone (o₂ a)) (hx :
  x ∈ S.pointsOver c i e o₁ o) (hw : w ∈ S.kerWithExponents i o) (hy :
  y ∈ S'.kerWithExponents i o') (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ u' ∈ S'.U (i.stepBack a), 0 <
  frobExponent l 0 o₂ a (-u - u' - 1) + o a u + o' a u') (g : galMonoid) (I : Finset ((_ : ℕ) × ℤ))

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Strictness: a vector w of the extension with exponents o at the letter i and image 0 in
W(C^♭) ⊗ C comes from a vector y of the sublattice with exponents o, and y lies in 𝒩 if w
does. -/
lemma excerpt_exists_inclKer_eq_of_projTriv_eq_zero (hw : w ∈ S.kerWithExponents i o) : ∃ y ∈
  S.withExponents i o, S.inclKer.wittMap y = w ∧ (w ∈ S.extLattice.kisinLoc → y ∈ S.kisinLoc) := by
  obtain ⟨y, rfl⟩ : w ∈ S.inclKer.wittMap.range :=
    (lTensor_exact _ .inl_snd snd_surjective _).1 hw.2
  have l := mem_letterPart_iff_letterProj.2
    (by simpa [← Hom.wittMap_letterProj]
    using congr(wittFst _ $(mem_letterPart_iff_letterProj.1 hw.1.1.2)))
  use y, ⟨⟨?y, l⟩, fun a u hu μ hμ ↦ ?_⟩, rfl, fun m ↦
    (wittFst_inclKer y).1 ▸ coordRetract_of_mem_kisinLoc m hw.1.1.1 ▸ S.inclKer.map_coordRetract
    ⟨y, ?y⟩ ⟨_, _⟩ rfl ▸ by simp
  exact hw.1.1.1.imp fun _ ↦ .imp_right (.imp (.imp fun _ ↦ .imp_right (by
    simpa using wittMap_mem_ainfLattice (.fst ..) ·)) fun e a μ m ↦
    (exists_extend_form ⊤ m (by simp)).elim (by simp_all [eq_comm]))
  obtain ⟨ν, e, f, g⟩ := exists_extend_form _ (comp_letterProj_mem_forms hμ.1) hμ.2
  simpa [↓← valueAt_comp_wittMap, JumpLattice.valueAt, mem_letterPart_iff_letterProj.1,
    ← phi_pow_smul_mem_letterPart_iff, *] using hw.1.2 a u hu ν ⟨e,
    (f <| letterProj_mk_mem_ainfLattice ·)⟩

end Lift.KummerChart.PairingSide
