-- Excerpt of grh-compact New/Filling/SchurTest.lean:35 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.SchurTest

open Subgroup ComplexOrder ENNReal Finset MeasureTheory Real
namespace Filling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type _} {S : Filling E 𝔰}
  [NormedAddCommGroup V] (A : S.Classes → S.GRes → S.Classes → V) (Ω : Set _) (T : Set ↥(S.G E))
  (Ω' : Set _)
variable [StablyUnram E] [S.IsAdmissible] (U : Set ↥(S.G E)) {ε : ℝ}
  {A B : S.Classes → S.GRes → S.Classes → V} {Ω : Set _}
omit [StablyUnram E] [S.IsAdmissible] in

lemma excerpt_energy_add_le (hε : 0 < ε) : energy (A + B) Ω ≤
  (1 + ε) * energy A Ω + (1 + ε⁻¹) * energy B Ω := by
  simp [energy, mul_sum, ← sum_add_distrib]
  gcongr; grw [norm_add_le, add_sq, two_mul_le_add_mul_sq hε]; grind

end Filling
