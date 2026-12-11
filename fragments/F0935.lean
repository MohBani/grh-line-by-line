-- Excerpt of grh-compact New/RealPlace/FloorKernels.lean:23 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FloorKernels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
lemma excerpt_lintegral_upperPairing_sq_le (hl : l ≤ 𝔰.ϱ) : ∫⁻ σ, ‖F.upperPairing (l + 1) k (σ * g)
  (σ * (g * x))‖ₑ ^ 2 ∂F.floorMeasure l ≤ F.weightedSquareSum k x l g
  / F.floorWeight l g x := by rw [weightedSquareSum]; simp_all [← lintegral_const_mul',
  ENNReal.le_div_iff_mul_le, mul_comm, lintegral_mono_fn', weightedSquare]
end Level
end

section
namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk
lemma excerpt_upperPairing_invariant (hl : j ≤ l) (hs : s ∈ unitriGroup l ⊓ GT j) :
  F.upperPairing l k (s * g) (s * y) = F.upperPairing l k g y := by
  induction' e : 𝔰.ϱ + 2 - l generalizing l s g y
  have := @hk.law 𝔰.n s s; simp_all [upperPairing, descConv, unipotentBelow_eq_besselU,
    hk.conj_eq_self, unitriGroup_top_eq_besselU.le (unitriGroup_anti (by lia) hs.1)]
  repeat rw [hk.upperPairing_eq_integral_succ.2]
  apply IdentDistrib.integral_eq ⟨_, _, ext_of_lintegral _ fun _ _ ↦ by rw [lintegral_map, eq_comm,
    lintegral_map, ← lintegral_floorMeasure_mul_right (floorGroup_anti hl) _ hs] <;> first
    | fun_prop | grind [mul_assoc]⟩ <;> fun_prop
end IsPairingKernel
end Level
end

section
namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk
lemma excerpt_weightedSquare_invariant_support : (unitriGroup (j + 1)).FixesLeft (F.weightedSquare j k x) ∧
  ∀ g, ¬F.IsNear (j + 1) g → F.weightedSquare j k x g = 0 :=
  ⟨fun s h ↦ (exists_floorGroup_mul_unipotentBelow (unitriGroup_anti le_self_add h)).elim fun _ ⟨_,
  _, b, _⟩ ↦ by simp_all [weightedSquare,
  hk.upperPairing_invariant, mul_mem_cancel_right, unipotentBelow_le_unitriGroup b, hk.law,
  ← ofReal_norm], by simp; grind [isNear_of_upperPairing_ne_zero]⟩
end IsPairingKernel
end Level
end

section
namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk
lemma excerpt_weightedSquareSum_invariant_support x : (unitriGroup j).FixesLeft
  (F.weightedSquareSum k x j) ∧ ∀ g, ¬F.IsNear j g → F.weightedSquareSum k x j g = 0 := by
  fun_induction F.weightedSquareSum k x j 1 <;> simp <;> unfold weightedSquareSum <;> simp_all
  use fun s h g ↦ .trans (by simp) (lintegral_floorMeasure_mul_right le_top
    (by simp_all [hk.weightedSquare_invariant_support, hk.mono]) ⟨h, ⟨⟩⟩)
  grind [exists_ne_zero_of_ae F.ae_floorMeasure_mem, hk.weightedSquare_invariant_support.2, mono,
    add_zero, IsNear.of_floorGroup_mul]
end IsPairingKernel
end Level
end

section
namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk
lemma excerpt_pivotModulus_sq_le {u v} (hK : F.FloorMassLe l K u) (h :
  ∀ σ ∈ GT l, ‖F.upperPairing (l + 1) k (σ * g) (σ * y)‖ₑ ^ 2 ≤ u (σ
  * g) * v σ := by exact fun _ _ ↦ (one_mul _).ge) (hu : Measurable u := by fun_prop) (hv :
  Measurable v := by fun_prop) : F.pivotModulus l k g y ^ 2 ≤ K * ∫⁻ σ, v σ ∂F.floorMeasure l := by
  nth_grw 1 [pivotModulus, ← lintegral_floorMeasure_congr rfl eqOn_indicator,
    ← setLIntegral_eq_of_support_subset, sq_lintegral_le, hK g, restrict_le_self]
  repeat first | fun_prop | simp [indicator, subset_def]; grind [isNear_of_upperPairing_ne_zero,
    zero_le]
end IsPairingKernel
end Level
end

section
namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk
lemma excerpt_selfNorm_eq_add_succ (hl : l ≤ 𝔰.ϱ) : F.selfNorm l k x = ∫⁻ g, F.weightedSquare l k x
  g ∂descConv F.floorMeasure 0 (l + 1) + F.selfNorm (l + 1) k x := by erw [← lintegral_add_left,
  descConv_succ, lintegral_mconv_symm] <;> first | fun_prop | grind [weightedSquareSum, selfNorm]
end IsPairingKernel
end Level
end

