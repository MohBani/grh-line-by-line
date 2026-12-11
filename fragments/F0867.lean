-- Excerpt of grh-compact New/Filling/SchurTest.lean:121 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.SchurTest

open Subgroup ComplexOrder ENNReal Finset MeasureTheory Real
namespace Filling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type _} {S : Filling E 𝔰}
  [NormedAddCommGroup V] (A : S.Classes → S.GRes → S.Classes → V) (Ω : Set _) (T : Set ↥(S.G E))
  (Ω' : Set _)
variable [StablyUnram E] [S.IsAdmissible] (U : Set ↥(S.G E)) {ε : ℝ}
  {A B : S.Classes → S.GRes → S.Classes → V} {Ω : Set _}
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) (c : S.Classes)
  (γ : ↥(S.G E)) (c' : S.Classes) (γ' : ↥(S.G E))
attribute [local instance] Side.cut
variable [StablyUnram E] {S : Filling E 𝔰} {c c' : S.Classes} {γ : ↥(S.G E)} {X : Type _}
  [MeasurableSpace X]
omit [StablyUnram E] in

lemma excerpt_inCut_of_besselKernel_ne_zero {y} (h : S.besselKernel γ y ≠ 0) v : InCut (y v) S.b ∧
  InCut (((S.ratToInf γ)⁻¹ * y) v)
  S.b := by simp_all [← enorm_pos, enorm_besselKernel, (S.besselSys v).tail.inCut_of_ne_zero]

end Filling
