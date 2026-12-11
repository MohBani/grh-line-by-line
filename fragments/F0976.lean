-- Excerpt of grh-compact New/Exchange/TriangleLevelExponent.lean:25 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.TriangleLevelExponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
def Data.TameChar.excerpt_IsIntegralMeasure (F : D.TameChar → ℂ) :=
  ∃ (α : Type) (_ : Fintype α) (u c : α → _),
  (∀ a, c a ∈ integralAway ϑ.levelNorm) ∧ ∀ ϑ', ϑ'.Q = ϑ.Q → F ϑ' = ∑ a, c a * ϑ'.toAutChar.1 (u a)
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
lemma Data.TameChar.IsIntegralMeasure.excerpt_norm_sq {F} : ϑ.IsIntegralMeasure F →
  ϑ.IsIntegralMeasure (‖F ·‖ ^ 2) := fun ⟨α, _, u, c, a, b⟩ ↦ ⟨_,
  inferInstance, fun (x, y) ↦ u x * (u y)⁻¹, _, fun x ↦ mul_mem (a x.1) fun l ↦ (a x.2 l · <| ·.comp
  _), fun _ e ↦ by simp [*, ← mul_conj', univ.sum_mul_sum, sum_prod_type, ↓coe_inv_eq_conj]; ac_rfl⟩
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
lemma Data.TameChar.IsIntegralMeasure.excerpt_norm_apply_one_le {F l} [Fact l.Prime]
  (ι : ℂ ≃+* PadicAlgCl l) : (@one P D).IsIntegralMeasure F → ‖ι (F one)‖ ≤ 1 := fun ⟨_, _, _, _, a,
  b⟩ ↦ by simpa [b, twist_one_spec, ← map_sum] using!
    ((@embValRing l _ ⟨complexToCp ι⟩).sum_mem fun _ _ ↦
  a _ l (by simp [levelNorm, twist_one_spec]) (complexToCp ι))
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
noncomputable def excerpt_pointDatum := P.vacuumScale D.s ^ card (n × Unit) • vacuumDatum (stdSpace ..)
  (stdSpace ..) _ (lValueData H ϑ).auxPair.levelIndicator
end Data.Pair
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
noncomputable abbrev excerpt_pointKernel :=
  (lValueData H ϑ).kernelValue (star ↑D.piG * P.jetScale D.s) (pointDatum H ϑ)
end Data.Pair
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
lemma excerpt_trivialLift_apply h : trivialLift H ϑ h = ∑ c : StdClasses (n :=
  Unit) D.chosenLevel × TwistGL _ Unit, pointKernel H ϑ (c.1.out * (D.levelPlaces ϑ).twistLift c.2)
  h := by erw [apply_eq_evalForm, map_smul, map_classSum, classSum,
  funext (D.classAut_eq_bot_of_le_chosenLevel
  le_rfl (by simpa using D.nat_le_of_hasLogBound))]; simp [smul_sum, kernelValue, pointDatum,
  schurJet_jetSeries_eq_smul (isLiftWeight _) (_ * _), sum_prod_type, smul_smul, rep_apply_apply,
  kernelForm, Matrix.sum_mulVec, boxes, AuxPair.upsilon_eq_sum,
  ↓← apply_eq_evalForm]; simp [AuxPair.κ, mixedWeight, (lValueData H ϑ).one_lt_card]; rfl
end Data.Pair
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
lemma excerpt_weylGauge_pointKernel_le_one {l} [Fact l.Prime] {j : PadicPlace l} g h (hl :
  l.Coprime ϑ.levelNorm) : weylGauge _ 0 h ((p.denomBound : ℂ)
  • pointKernel H ϑ g h) ≤ 1 := by simpa +contextual [weylGauge, weylRep, schur_eq_one] using!
  (mem_raises_of_dvd (pointDatum H ϑ) (hκ := isLiftWeight _) (ha := a_hasWeight _) (hb :=
  b_hasWeight _) (K := ⊤) (smul_vacuumDatum_mem_standardData norm_mul_gProd_pow_mem_modulus
  (by grind [AuxPair.levelIndicator, one_mem, zero_mem]) hl) norm_star_piG_le_one
  (by simp [denomBound, boxes, AuxPair.κ, mixedWeight, (lValueData H ϑ).one_lt_card, ← H.1]) _ _ 1)
end Data.Pair
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
lemma excerpt_isIntegralMeasure_intAlgPart : ϑ.IsIntegralMeasure (intAlgPart H) := let g (a : StdClasses
    (n := Unit) D.chosenLevel × TwistGL _ Unit) := a.1.out * (D.levelPlaces ϑ).twistLift a.2
  ⟨_ × _, _, fun x ↦ G.det (s := 1) ((1, g x.2) / (1, g x.1)), _, fun x l _ hl j ↦
    (@embValRing _ _ ⟨j⟩).1.mul_mem (smul_classSum_mem _ (D.card_classAut_dvd_chosenGroupOrder (K :=
    (lValueData H ϑ).auxPair.levelGroup) (H.1.trans_le D.nat_le_of_hasLogBound) levelOf_le_Kf)
    (gramForm_mem_embValRing _ (weylGauge_pointKernel_le_one H (ϑ.pow 0) (g x.2) _ hl) <|
    weylGauge_pointKernel_le_one H _ (g x.1) · hl))
    (by simp [hl.norm_natCast_eq_one, -Nat.cast_prod] : ‖j (ϑ.levelNorm ^ (card n - 1))⁻¹‖ ≤ 1), by
  rintro ⟨⟩ rfl
  rw [sum_prod_type]; simp [intAlgPart, ← coe_algebraMap, ← inner_self_eq_norm_sq_to_K, inner,
    LevelForm.innerAt_eq_stdClassSum, mul_sum, sum_div, classSum_sum, ← coe_inv_eq_conj,
    ← mul_classSum, trivialLift_apply, TameChar.pow, kernelValue, pairWeil_apply,
    rankTwist, ↓map_div]
  congr with; congr with; ring!⟩
end Data.Pair
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
attribute [local simp] intAlgPart denomBound finite_isChosen twist_one_spec Finset.prod_eq_zero_iff
  NeZero.ne mul_div_mul_left
lemma excerpt_intAlgPart_eq_mul_L : ∃ A ≠ 0, ∀ ϑ, intAlgPart H ϑ =
  A * (p.ν * ϑ.toAutChar)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z := by
  have h ϑ := (lValueData H ϑ).inner_trivialLift_self_eq_L H.1.symm H.2
  refine ⟨_, ?_,
    fun ϑ ↦ by simp_all [trivialLift, norm_smul, div_eq_iff, mul_pow, range_chosen, levelPlaces,
    ← ϑ.Q.prod_coe_sort, ← mul_assoc, -Fintype.card_pi]; dsimp +instances [levelPlaces, AuxPair.κ]⟩
  simpa [ne_of_gt, -Fintype.card_pi, H] using (h .one).1
end Data.Pair
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
attribute [local simp] intAlgPart denomBound finite_isChosen twist_one_spec Finset.prod_eq_zero_iff
  NeZero.ne mul_div_mul_left
lemma excerpt_ratio_ne_zero_and_real : let r := p.ratio ϑ s; r ≠ 0 ∧ star r =
    r := by simp (disch := simp [funext_iff] <;> grind [p.8 1, Pair]) [ratio,
  ((ϑ.4.zpow s).inv.mul p.hasWeight.inv).L_ne_zero, p.hasWeight.inv.L_ne_zero]
end Data.Pair
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
attribute [local simp] intAlgPart denomBound finite_isChosen twist_one_spec Finset.prod_eq_zero_iff
  NeZero.ne mul_div_mul_left
lemma excerpt_ratio_eq_intAlgPart_div : p.ratio ϑ = intAlgPart H ϑ / intAlgPart H .one :=
  (intAlgPart_eq_mul_L H).elim fun _ ⟨_, h⟩ ↦ by
    simpa [*, ratio] using congr((‖$(h ϑ) / $(h .one)‖ : ℂ)).symm
end Data.Pair
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data
lemma IsFitFamily.excerpt_heightLe_of_eq_zpow_mul {c c' y y' θ} (o : D.IsFitFamily θ) (h :
  HeightLe c y) (hc : c ≤ c') (hy : ∀ ι, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (θ ι).levelNorm ^ k * y ι) :
  HeightLe c' y' := h.mono hc fun ι ↦
  (not_or_of_imp (hy ι)).elim (by aesop) (by simp_all [(o.1 ι).norm_natCast_eq_one, -Nat.cast_prod])
end Data
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data
variable (p)
def Pair.excerpt_lowerPoint z :=
  {p with z := 1 ⊔ z ⊓ p.z, z_mem := by grind [Pair], le_c := by grind [Pair, le_c]}
end Data
end

section
open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data
variable (p)
lemma Pair.excerpt_lValueProd_eq (s : ℤˣ) (ϑ : D.TameChar) :
  lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.ν * ϑ.toAutChar ^ s.1)⁻¹ p.z = ϑ.levelNorm ^ p.z ^ 2 *
  (lValueProd {w | D.IsChosen w} p.ν⁻¹ p.z * ∏ z ∈ .Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) :=
  by rw [lValueProd, lValueProd, finprod_mem_union, finprod_mem_coe_finset, Nat.mul_comm]
     push_cast [mul_pow, mul_assoc, ← prod_mul_distrib]; congr!
     cases (p.lowerPoint ‹_›).ratio_ne_zero_and_real ϑ s
     repeat simp_all [ratio, lowerPoint, field, Set.disjoint_right, IsChosen,
       levelNorm_mem_and_notMem_of_mem_Q _ ϑ, ↓finite_isChosen]
end Data
end

