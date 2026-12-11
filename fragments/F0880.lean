-- Excerpt of grh-compact New/Filling/StandardLevel.lean:218 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.StandardLevel

open Filter Fintype Level MatMul Matrix MeasureTheory NNReal Place Pointwise SemilocalField Sum
  Topology MeasureTheory.Measure
attribute [local simp] HyperbolicBasis.floorBasis Finset.mul_sum IsIntMatrix mul_mem
  IntegralPlace.data_mem flatChart IsStarStable.star_mem Size.HasMatSize Size.vecsOfSize
  ascConv funext_iff inclMatrix intVectors ite_mem mul_add mul_assoc sub_mem sum_mem
variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Fintype ι] {m : ℕ} {π : Aˣ} {N : A} [P : Place A] {t : A} {x : 𝔰.κ → A}
variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {T :
  𝔰.Form A} [IsHermUnit T.splitGram] (F : Level ι T m)
variable {g : Aˣ} {F : Level ι T (m + 1)} [h : P.IsStdLevel F]
namespace IntegralPlace.IsStdLevel

lemma excerpt_ascConv_unitaryLevel (hg : g.1 ∈ R ∧ star g.1 = g) j : j ≤ 𝔰.ϱ →
  ascConv heisenbergMeasure j (SetLike.coe (unitaryLevel R g T.splitGram)) = ∏ l ∈ .range j,
  F.floorModulus l g := j.rec (by simp) fun j i a ↦ by rw [Finset.prod_range_succ, ← i (by lia),
  ← heisenbergMeasure_eq_floorModulus hg ⟨j, a⟩ le_rfl, ← ascConv_mconv_unfolding]; simp

end IntegralPlace.IsStdLevel
