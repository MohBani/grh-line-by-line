-- Excerpt of grh-compact New/Filling/TopFloor.lean:102 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.TopFloor

noncomputable section
open Finset Subgroup ENNReal InnerProductSpace Level Matrix MeasureTheory IntegralPlace Place
  QuotientGroup SemilocalField Set Size MeasureTheory.Measure Measure ComplexOrder Function Filter
attribute [local simp] div_eq_top mul_eq_top mul_mem indicator Units.smul_def weylRatio intVectors
  le_of_lt mul_assoc mul_pow genIndex_pos prod_mem
variable {A ι} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P :
  IntegralPlace A] [Fintype ι] {m} {T : 𝔰.Form A}
  [IsHermUnit T.splitGram] {F : Level ι T (m + 1)} {x y u k : T.G} {g : Aˣ} {u' : T.G} {g' : Aˣ}

lemma Level.excerpt_exob (Z : F.IntermediateGroup) (e : ⟪Z.besselVector x,
  Z.besselVector y⟫_ℂ ≠ 0) : ∃ u ∈ besselU, ∃ v ∈ besselU, u * x ∈ unitaryLevel R 1 _ ∧
  (u * x)⁻¹ * (v * y) ∈ F.congGroup := have ⟨c, _, f⟩ := exists_ne_zero_of_sum_ne_zero e
  have ⟨⟨v, q, f⟩, u, p, g⟩ := (mul_ne_zero_iff.1 f).imp exists_besselU_of_phase_ne_zero
    (exists_besselU_of_phase_ne_zero ∘ star_ne_zero.1)
  ⟨_, inv_mem p, _,
    inv_mem q, by simpa using mul_mem (unitaryLevel_le_unitaryLevel_one g) (Z.2.2 c.out.2),
    by simpa using unitaryLevel_one_le_normalizer (Z.2.2 c.out⁻¹.2) (mul_mem (inv_mem g) f)⟩

end
