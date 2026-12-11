-- Excerpt of grh-compact New/RealPlace/LocalTheorem.lean:209 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.LocalTheorem

noncomputable section
open Matrix MeasureTheory Measure ENNReal Fintype ComplexConjugate InnerProductSpace Level Finset
  Function RCLike Place
variable {A} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A] {ι}
  [Fintype ι] {m} {𝔰 : Shape} (j : ℕ) {T : 𝔰.Form A} [IsHermUnit T.splitGram] {F :
  Level ι T m} (p q : ℕ → Aˣ)
  {ξ : Aˣ} {I : Type} [Fintype I] (W W' : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ Γ' : Gauge F)
attribute [local simp] mul_assoc div_eq_mul_inv formIntegrand formIntegrandOne
  Fin.prod_univ_castSucc floorModulus floorForm lintegral_prod lintegral_mconv_symm
  ENNReal.inv_mul_cancel_left ENNReal.mul_inv_cancel prod_range coe_weylRatio weylRatio_inv
variable {j p q W W' x} (hk : F.IsCut W) (hk' : IsBessel W' F.g⁻¹) (hj : j ≤ 𝔰.ϱ) (hp :
  Γ.IsHead j p) (hx : x ∈ F.positions)
include hk
include Γ

lemma Gauge.excerpt_hasMatSize_of_ne_zero {y} (hp : Γ.IsHead 𝔰.ϱ p) (t : x ∈ GT 𝔰.ϱ) (h : W y ≠ 0) (n :
  W ((weylElem 𝔰.ϱ p * x)⁻¹ * y) ≠ 0) : Γ.HasMatSize (60 * 𝔰.n ^ 2) y.1.1 :=
  (hk.2 h).elim fun u ⟨hu, v⟩ ↦ (Size.hasMatSize_of_isHead Γ.hasMatSize_box .refl
  (IsNear.of_floorGroup_mul (by simpa using hk.isNear_of_ne_zero n) (inv_mem t))
  ⟨mem_unitriGroup_of_mem_besselU hu, v⟩ hp ((unipotentBelow_eq_besselU .refl).ge hu)).1

end
