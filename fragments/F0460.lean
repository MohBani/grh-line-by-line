-- Excerpt of grh-compact New/Patching/OnePrimeTie.lean:190 at commit 72fead1, modified as described in REFERENCE.md.
import New.Patching.OnePrimeTie

open Function Nat Algebra ComplexOrder Fint Fintype Group Module MonoidHom Pi Polynomial Submodule
attribute [-instance] LinearMap.instLoewnerPartialOrder SetLike.GradeZero.instCommRing
  Subalgebra.normedCommRing SubfieldClass.toSubringClass
attribute [-simp] _root_.mul_apply
variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  [Algebra E Ω] {n} [Fintype n] [Nonempty n] {V κ J} [Fintype J] {ν c}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (hQ : ∀ j, D.IsOffLevel ![] (Q.w j))
  {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E] {a :
  _ →* EllAdicIntegers} (hN : ∀ x g, (N x g).1 = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) •
  (x.galRep g).1) (ha : ∀ j, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
include hN
include hQ ha
attribute [-instance] Ideal.Quotient.isScalarTower IsScalarTower.to_smulCommClass
  Module.End.instDivisionRing Subalgebra.seminormedCommRing Subalgebra.smulCommClass_left
attribute [-simp] CompTriple.comp_eq map_pow map_smul _root_.mul_eq_zero smul_eq_zero

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Given the string condition, the divisibility of ℓ^ν and Ribet's element with v(md) ≤ γ, some
eigenvalues s have v(m s(π)) ≤ γ and make c·s(y) integral for base forms y supported on 𝓧 agreeing
with an integral base form where p(b) ≠ 0.

Deformed trace at one auxiliary level bounds the denominator. -/
lemma BaseLevel.excerpt_exists_diagOp_mem_ellIntegralForms (b : D.Eigensystem Q.w → PadicAlgCl ℓ) (p :
  EllAdicIntegers[X]) (𝓧 : Set (D.Eigensystem Q.w)) (π : 𝓧) e {t} (ht : t ≠ 0) (he :
  ∀ j (x : D.Eigensystem Q.w), x.1 ∈ D.Eigensystem ![] → aeval (b x) p ≠ 0 → (∀ u : D.heckeAlgebra
  Q.w, u.1 x = 0 → ‖u.1 π‖ < 1) → HasRootString (x.1.heckePolyAt (Q.w j)) ((e j).map (algebraMap
  EllAdicIntegers ℂ)) (Q.w j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t) (hν :
  (2 * (card n)! : ℕ) * (p.coeff 0 * c ^ 2) ^ (card J + 1) ∣ ℓ ^ ν) {m γ} (rib : ∀ S 𝒥,
  IsTraceIdeal (S := S) (Y := D.Eigensystem Q.w) 𝒥 (N ·.1 · |>.1) (ℓ ^ ν : EllAdicIntegers)
  (Q.frobData · |>.isPlaceOver.tameGenerator) (Q.frobData · |>.frob) (·) e → ∃ d,
  IsRibetElement 𝒥 b π d ∧ ellVal (m * d) ≤ γ) : ∃ s, ellVal (m * s π.1) ≤
  γ ∧ ∀ l ∈ D.formsOfLevel ![], ∀ d : ℕ, d • l ∈ ellIntegralForms → ∀ y ∈ D.formsOfLevel ![],
  (∀ s, (∀ x ∈ 𝓧, s x = 0) → diagOp s y = 0) → (∀ s, (∀ x, aeval (b x) p = 0 → s x = 0) →
  diagOp s l = diagOp s y) → d • c • diagOp s y ∈ ellIntegralForms := by
  choose u u₀ u₁ using @Subtype.prop _ (∃ u : heckeAlgebra _, u.1 · = 0 ∧ 1 ≤ ‖u.1 π.1‖)
  set k := _ + 1; let ψ := AlgHom.pi fun x : Eigensystem _ ↦ MvPolynomial.mapAlgHom (σ := J)
    ((evalAlgHom _ _ x).comp (D.heckeAlgebra Q.w).val)
  obtain ⟨_, ⟨⟨β, hβ⟩, ⟨_, f, rfl⟩, ⟨F, hI, hf⟩, h₅, rfl⟩, hP⟩ := rib ψ.range ⟨(span _ {z :
    MvPolynomial J (D.heckeAlgebra Q.w) | ∃ g, z = ℓ ^ ν • .C (traceElem hN 1 1 g) ∨ ∃ j, z =
    .C (traceElem hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g) - .X j * .C
    (traceElem hN ((X - 1) * e j) (Q.frobData j).frob g)}).1.map ψ, by
    rintro ⟨_, a, rfl⟩ _ ⟨b, h, rfl⟩; use a * b, smul_mem _ a h, map_mul ..⟩ (by refine ⟨(⟨.X ·,
    ?_⟩), (⟨.C ⟨_, charpoly_mem_heckeAlgebra hN · ·⟩, ?_⟩), fun g ↦
    ⟨⟨_, subset_span ⟨g, .inl rfl⟩, ?_⟩, (⟨_, subset_span ⟨g, .inr ⟨·, rfl⟩⟩, ?_⟩)⟩⟩ <;> simp [ψ,
    traceElem, map_pow, Algebra.smul_def, funext_iff])
  lift b to D.heckeAlgebra Q.w using (funext
    (by simpa [ψ] using congr($hβ · |>.constantCoeff))).subst β.constantCoeff.2
  obtain rfl : F = .C b * f := by ext; simpa [ψ, mul_comm (f.map _)] using! congr(($hf _).coeff _)
  set o : J →₀ ℕ := Finset.sum ..
  let A := ∏ x, u x; let T := A * aeval b p; let P := c ^ 2 • T
  refine ⟨(A ^ k * f.coeff o :), (ellVal_le_ellVal (by
    simp [A]; grw [← u₁]; simp; rfl)).trans hP, fun l hl d il y hy m ey ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, ⟨Ψ, hΨ⟩, v, hv⟩ := hν, exists_higman_operator hQ (.id _) injective_id,
    (Ideal.Quotient.eq_zero_iff_dvd b (P ^ k - (p.coeff 0 * c ^ 2) ^ k • A ^ k)).1 (by
    simp [P, T, map_pow, aeval_def, hom_eval₂, Algebra.smul_def]
    ring)
  lift l to D.formsOfLevel Q.w using formsOfLevel_base_le _ hl; lift y to D.formsOfLevel Q.w using
    formsOfLevel_base_le _ hy
  -- the module that l spans over the integral operators, modulo ℓ ^ ν
  obtain ⟨B, σ, z, hm, ker⟩ : ∃ (B : ModuleCat EllAdicIntegers) (σ : _ →ₐ[EllAdicIntegers] End
    EllAdicIntegers B), ∃ z, ((ℓ ^ ν : ℕ) : End EllAdicIntegers B) = 0 ∧ ∀ s, T ∣ s →
    (σ (heckeAction s) (σ (∑ g, D.residueRep Q g) z) = 0 ↔ ∃ V : integralEnd _, ℓ ^ ν • V.1 l =
    c • (heckeAction s).1 y) := let := Module.compHom (D.formsOfLevel Q.w) (D.integralEnd Q.w).val.1
    let e := LinearMap.toSpanSingleton ..
    ⟨.of EllAdicIntegers (_ ⧸ (ℓ ^ ν • e).range.comap e), lsmul .., mkQ _ Ψ, LinearMap.ext
      (Quot.ind ((Quotient.mk_eq_zero _).2 ⟨·, rfl⟩)), fun s ⟨_, h⟩ ↦ (Quotient.mk_eq_zero _).trans
      (exists_congr fun _ ↦ Eq.congr_right ((congrArg (heckeAction s).1 (by
      simpa [← Equiv.sum_comp (.inv _) (D.residueRep Q), mem_baseLevel_iff_residueRep_fixed.1 hl]
        using congr(($hΨ).1 l) : _ = c • l)).trans ((map_nsmul ..).trans
      (congrArg _ (Subtype.ext (ey _ (by simp +contextual [h, T, aeval_eq_sum_range])))))))⟩
  choose F hF h hu using fun j ↦ exists_tie Q hQ hN ha j ht T (fun x h ↦ by
    simpa [T, A, _root_.mul_eq_zero, Finset.prod_eq_zero_iff, aeval_eq_sum_range, -not_exists,
      -Subtype.exists] using fun e f ↦ he j x h f fun v a ↦ not_le.1 (e ⟨_, u₀ ⟨x, v, a, ·⟩⟩)) σ hm
  generalize 2 * _ = κ at hw hu
  -- Θ d is the coefficient complementary to d of the family ∏ (M j + α j F j)
  let Φ := noncommPiCoprod (fun j ↦ (σ.comp (D.localOps Q j).val).toMonoidHom) fun i j h ⟨_, p,
    a⟩ ⟨_, q, b⟩ ↦ .map (by
    ext y : 3; simpa [*] using congr($(commute_of_mem_adjoin_of_forall_mem_commute q.2 fun _
      ⟨_, m, e⟩ ↦ e ▸ (commute_of_mem_localGroupAlgebra p.2 (by simp [Gf.mem_supportedOn.1 m,
      Q.apart.1.ne h, Q.apart.2])).symm) y)) σ
  have U j x : Φ x = _ * σ (x j) :=
    (by simpa [Φ, ← Pi.mulSingle.eq_1] using congr(Φ $(update_mul x 1 j 1 (x j))))
  let M j : D.localOps Q j := ∑ g, ⟨_, residueRep_mem_localOps hQ g⟩
  let S (d : J →₀ ℕ) j := [⟨_, hF j⟩, M j].getD (d j) 0
  let Θ := Φ ∘ S
  have cm t d z := by simpa using congr($(Commute.eq (b := Θ d) (commute_noncommPiCoprod _
    (fun _ ⟨_, x⟩ ↦ (localOps.commute_heckeAction x t).map σ) _)) z)
  have top : Θ o = ∑ g, σ (D.residueRep Q g) := by
    refine .trans congr(Φ $(by simp [o, M])) (((MultilinearMap.mk' (R :=
      EllAdicIntegers) Φ ?_ ?_).map_sum fun _ g ↦ ⟨_,
      residueRep_mem_localOps hQ g⟩).trans congr(∑ g, $(noncommPiCoprodEquiv.4 (σ.toMonoidHom.comp
      (D.residueRep Q))) g)) <;> intro _ i _ _ <;> simp [U i, mul_add, σ.map_smul_of_tower]
  have zero d (hd : ¬d ≤ o) : Θ d = 0 := (not_forall.1 hd).rec (by simp +contextual [Θ, U ·, S, o])
  have step {j t r d} : σ (F j) * t = σ (M j) * r → σ (M j) * t = 0 → Θ d * t = Θ (d + .single j
      1) * r := by rcases h : d j with _ | _ | n <;> simp +contextual +unfoldPartialApp
      [Θ, S, U j, Function.update, mul_assoc, h]
  -- the lifts do not move (kernel form)
  have F2 n d z (e : k ≤ d.degree + n) (H : Θ o (σ (heckeAction T) z) = 0) :
    σ (heckeAction (P ^ n)) (Θ d z) = 0 := by
    induction' n with n ih generalizing d z
    · simp [zero d (mt (Finsupp.degree_mono ·) (by simpa [o]))]
    let W := σ (heckeAction (P ^ n)) * Θ d * c
    have inv g : _ = _ := Submonoid.pi_mem_of_mulSingle_mem (H :=
      Submonoid.mk ⟨{g | W * σ (D.residueRep
      Q g) = W}, by simp +contextual [← mul_assoc]⟩ (by simp)) g fun j ↦ sub_eq_zero.1 (by
      obtain ⟨Z, k, l⟩ := h j (g j)
      rw [← _root_.mul_sub_one, mul_assoc, mul_assoc, step (by simpa [M, ← nsmul_eq_mul] using k)
        (by simp [M, mul_sub, Finset.sum_mul, ← map_mul, ← mulSingle_mul, ↓← nsmul_eq_mul,
        (mulRight_bijective _).sum_comp fun g ↦ σ (D.residueRep Q _)])]
      ext; exact ih _ _ (by simpa [add_right_comm]) (by simpa [← top, cm] using congr(σ $l _)))
    simpa [W, H, P, pow_succ, cm] using congr($(show W * σ c = W * σ Ψ * Θ o by
      simp [← hΨ, *, Finset.mul_sum, ← mul_assoc]) (σ (heckeAction T) z))
  let L := ∑ d ≤ o,
    Θ d • (σ.comp heckeAction).toAddMonoidHom.comp (MvPolynomial.coeffAddMonoidHom d)
  have Lm e s : L (.monomial e s) =
    Θ e * σ (heckeAction s) := by simp +contextual [L, apply_ite, zero]
  -- the family kills the ideal
  simp [sub_mul] at hu
  have K := closure_induction (p := fun F _ ↦ κ • L F = 0) (by simp) (by simp +contextual)
    (·.induction_on' (by
    rintro e s _ ⟨g, rfl | ⟨j, rfl⟩⟩ <;> simp [← MvPolynomial.monomial_zero', mul_sub, hm, Lm,
      MvPolynomial.X, mul_assoc, mul_comm s, sub_mul, ↓nsmul_eq_mul' (_ : End ..), -nsmul_eq_mul]
    apply step <;> simp [M, ↓hu, ← κ.cast_comm, ↓←
      mul_assoc]) (by simp +contextual [add_mul, -Set.mem_ofPred_eq])) (smul_mem _ (.C v) hI)
  have mx s h : (heckeAction s).1 y = 0 := Subtype.ext (m s h)
  obtain ⟨V, e⟩ := (ker (P ^ k * w • κ • _) (.mul_right (by simp [P, dvd_pow]) _)).1 (by
    simpa [↓L, ↓← top, ↓cm, ↓by simpa [cm] using
      (Finset.sum_eq_single_of_mem o (Finset.mem_Iic.2 le_rfl) fun d h e ↦
      F2 k d _ le_add_self (by simpa [← top, cm] using (ker _ ⟨f.coeff d, rfl⟩).2 ⟨0, by
      simp [mx (f.coeff d) (h₅ ⟨·, ·⟩ |>.2 d ((Finset.mem_Iic.1 h).lt_of_ne e))]⟩)), ↓← mul_assoc v,
      ↓mul_comm v b, ↓← hv, ↓← Finset.smul_sum, smul_sub, AlgHom.map_smul_of_tower, by
      simpa [hw, mul_comm _ w, ← cast_smul_eq_nsmul EllAdicIntegers, ↓End.natCast_apply] using
        (congr($hm ·)), smul_smul, ← cast_smul_eq_nsmul EllAdicIntegers] using congr(w • $K z))
  simpa [-map_mul, show _ = c • (heckeAction (A ^ k * f.coeff o)).1 y from smul_right_injective _
    NeZero.out (e.trans (by simp [eq_add_of_sub_eq hv, add_mul, mul_rotate b, mx _ (h₅ ⟨·, ·⟩ |>.1),
    AlgHom.map_smul_of_tower, ↓← cast_smul_eq_nsmul EllAdicIntegers, hw]; module))] using!
    V.2 (d • l) il
