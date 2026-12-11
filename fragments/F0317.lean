-- Excerpt of grh-compact New/Patching/OnePrimeTie.lean:96 at commit 72fead1, modified as described in REFERENCE.md.
import New.Patching.OnePrimeTie

open Function Nat Algebra ComplexOrder Fint Fintype Group Module MonoidHom Pi Polynomial Submodule
variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  [Algebra E Ω] {n} [Fintype n] [Nonempty n] {V κ J} [Fintype J] {ν c}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (hQ : ∀ j, D.IsOffLevel ![] (Q.w j))
  {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E] {a :
  _ →* EllAdicIntegers} (hN : ∀ x g, (N x g).1 = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) •
  (x.galRep g).1) (ha : ∀ j, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
include hN
include hQ ha

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
seal weightedSum in
attribute [-instance] Subalgebra.toCommRing in
/-- Modulo ℓ^ν (after σ), with N the sum over GL_n(k_{w_j}), k = 2·n!, and e containing the Hecke
polynomials off the string where T ≠ 0: some F at w_j has cF(g − 1) = NZ, T·(full sum)·Z = 0; and
r = tr((τ_j − 1)g) has Nr = 0, kFr = kN·tr((φ_j − 1)e(φ_j)g).

Ties hold on forms and weak lifts do not move. -/
lemma BaseLevel.excerpt_exists_tie j {e t} (ht : t ≠ 0) T (H : ∀ x, x.1 ∈ D.Eigensystem ![] → T.1
    x ≠ 0 → HasRootString (x.1.heckePolyAt (Q.w j)) (e.map (algebraMap EllAdicIntegers ℂ)) (Q.w j).q
  (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t) {R} [Ring R] (σ : _ →+* R) (hm :
  ((ℓ ^ ν : ℕ) : R) = 0) : let ρ := (D.residueRep Q).comp (.mulSingle _ j); let N := ∑ g, ρ g; ∃ F ∈
      D.localOps Q j, (∀ g, ∃ Z, σ (c • (F * (ρ g - 1))) = σ (N * Z) ∧ heckeAction T * (∑ g,
      D.residueRep Q g) * Z = 0) ∧ ∀ g, let r := σ (heckeAction (traceElem hN (X - 1) (Q.frobData
        j).isPlaceOver.tameGenerator g)); σ N * r = 0 ∧ (2 * (card n)!) • (σ F * r) = (2 * (card
        n)!) • (σ N * σ (heckeAction (traceElem hN ((X - 1) * e) (Q.frobData j).frob g))) := by
  intro ρ
  set θ := Q.frobData j
  obtain ⟨⟨ε, _, q, A, U⟩, ⟨_, _, l, W⟩, ϖ, vϖ, s⟩ :=
    θ.isPlaceOver.exists_localArtin_eq_tameGenerator, hQ j,
    θ.isPlaceOver.exists_localArtin_eq θ.isFrob 1
  let p := X * e - (Q.w j).q ^ t.pred • e
  choose K b lg d γ hK hu hγ bu using exists_line_stabilizer_log (card n) (Q.dvd_q_sub_one j) A
  let π := localFormRep V κ (Q.apart.2 j j); let ρ' := ρ.comp K.subtype; let G :=
    p.comp (C (a θ.frob) * X)
  have act {k} (m : k ∈ blockParahoric _) y : π k _ = (ρ' ⟨_, (hK ⟨k, m.1⟩).1.2 m⟩).1 y :=
    (residueRep_mulSingle hQ ⟨k, _⟩ y).symm
  have k0 y (h : ∀ p, b p = 1 → b.transfer p = 1 → (ρ' p).1 y = y) :
    ↑y ∈ levelSpace π.ρ proIwahori :=
    fun g ↦ by simp [act (proIwahori_le_blockParahoric (by omega) g.2), h, (hK _).2.2.2]
  have k1 f y := k0 _ fun p h _ ↦ congr($(mul_weightedSum ρ' b f p).1 y).trans (by simp [h])
  choose B hB eB using (exists_localOps_aeval_hecke hQ (by simp [weightedSum, ρ', ρ, sum_mem,
    mul_mem, residueRep_mem_localOps hQ]) (diagGL (Pi.mulSingle 0 ϖ)) G <| k1 ·)
  refine (one_prime_first_order ρ σ hm b (.mk' B fun _ _ ↦ by ext; simp [eB]) (fun _ p ↦ by
    ext; simpa [eB, weightedSum, -zsmul_eq_mul] using sum_equiv (.mulRight p) _ _ (by simp [ρ']))
    (D.localOps Q j).toSubring (residueRep_mem_localOps hQ) hB localOps.commute_heckeAction
    (exists_higman_operator hQ (.comp (.mulSingle _ j) K.subtype)
    fun _ ↦ by simp).choose_spec (reduceGL_surjective.forall.2 fun k m ↦ by
    ext y : 3; simpa [eB, ρ, residueRep_mulSingle hQ k] using! (aeval_apply_smul_mem_of_le_comap (by
      use k1 1 y, fun c m ↦ by simpa [act m] using! congr($(mul_weightedSum ρ' b 1 _).1 y)) (G.map
      (algebraMap ..)) _ (heckeCoset_mem_parahoricEigenspace π vϖ (χ := 1))).2 _ ((hK _).1.1 m)) ?_
    (by simp [ρ, mul_assoc,
    ← map_mul, Finset.sum_mul, (mulRight_bijective _).sum_comp]) (fun _ _ h ↦ Subtype.ext
    (smul_right_injective _ card_ne_zero congr($h))) bu).imp fun F ↦ .imp_right (.imp_right ?_)
  · -- `u = T N B y = N B T y` (with `N = ∑ g, residueRep g`) is a sum of base-level eigenforms `w`
    obtain ⟨F, hF, hF'⟩ := V.exists_isUnitary_formTranslation κ; ext y : 3
    refine by_contra (hF _ · |>.ne' (congr(F _ ($((Commute.sum_right _ _ _ fun g _ ↦
      Submonoid.pi_mem_of_mulSingle_mem (H := (Submonoid.centralizer {_}).comap _) g (fun
      _ ↦ forall_eq.2 (localOps.commute_heckeAction (residueRep_mem_localOps hQ _) T)) _
      rfl).mul_right (localOps.commute_heckeAction (hB _) _)).1
      y).1).trans (formsOfLevel_le_of_eigensystem (N := (F.flip _ ∘ₛₗ diagOp _).ker) (fun x w m ↦
      by_contra fun h ↦ ?_) (mem_baseLevel_iff_residueRep_fixed.2
      fun g ↦ by simpa using sum_equiv (.mulLeft g) _ _ (by simp)))))
    let ξ : Eigensystem Q.w := ⟨x.1, x.2.imp fun _ ↦
      .imp_left (.imp_right (formsOfLevel_base_le _ ·))⟩
    simp [diagOp_apply _ ξ m.1, ← Finset.mul_sum] at h
    obtain ⟨hK, _, i, o⟩ :=
      hasHeckePolyAt_iff_localFormRep.1 (hasHeckePolyAt_of_mem_eigenformsAt (W _ x.2 m) _)
    -- `w` is orthogonal to the image of `B` by the chain lemma, hence to `u`
    refine h.2 (sum_eq_zero _ fun g ↦ congr(F $(mem_baseLevel_iff_residueRep_fixed (y := ⟨_,
      formsOfLevel_base_le _ m.2⟩).1 m.2 g).1 _).symm.trans ((hF' ..).trans ?_))
    erw [coe_subtype, eB, ← aeval_map_algebraMap ℂ]
    simpa [G, p, e.map_comp] using (chain_lemma ⟨hF, by tauto⟩ hK (h.2 <| by simp [·]) i o vϖ).2 _
      (((isUnit _).map a).map _).ne_zero _ _ (succ_pred ht ▸ H ξ x.2 h.1 :) _ (k1 1 _)
  intro h g u
  let P g : _ →+ D.heckeAlgebra Q.w := .mk' (traceElem hN · θ.frob g) (by simp [traceElem, add_mul,
    add_def])
  let r := P (θ.isPlaceOver.tameGenerator * g) - P g
  rw [(congr(σ (heckeAction $(by ext; simp [r, P, traceElem, sub_mul]))) : u =
    σ (heckeAction (r 1)))]
  -- where `GL n` acts through `det`, the tame generator is the diamond operator
  have hS p f : weightedSum ρ b.transfer f * heckeAction (r p) =
    (ρ γ - 1) * _ * heckeAction (P g p) := weightedSum_ext Q 0 0
    ((formsOfLevel _).subtype ∘ₗ (ρ γ - 1).1) (residueRep_mem_localOps hQ) (by tauto) (f ·) fun x ψ
    z m h o _ ↦ by simp [h, r, P, traceElem, hN _ θ.isPlaceOver.tameGenerator, ha,
    hγ, by simpa [← Units.coe_prod] using ((galRep_of_parahoric_type
    θ.isPlaceOver vϖ s θ.isFrob U q (by simp) l m o 0 ⟨k0 z (by simp +contextual [h, ρ']), fun k m ↦
    by simpa [hK] using (residueRep_mulSingle hQ ⟨k, m.1⟩ _).symm.trans congr($(h _))⟩ (by simp)).1
    (X - ιℓ (ψ (d ε).toAdd) • 1) :)]; module
  exact ⟨by simpa [↓sub_mul, ↓mul_weightedSum, weightedSum] using congr(σ $(hS 1 1)), (h (fun f ↦
    .symm (weightedSum_ext Q (card n)! 1 (ρ :=
    ρ') (.domRestrict ..) (residueRep_mem_localOps hQ ·.1) (eB _) (f ·) fun x ψ z m h _ o ↦ by
    simpa [r, P, traceElem, G, ha, hN _ θ.isPlaceOver.tameGenerator, hN _ θ.frob, mul_sub, sub_mul,
      mul_assoc, aeval_comp, ← Algebra.smul_def, map_map, (RingHom.ext iota_ell_algebraMap :
      ιℓ.toRingHom.comp _ = _),
    -RingEquiv.toRingHom_eq_coe] using (hecke_eq_frob_on_parahoricEigenspace θ.isPlaceOver vϖ s
      θ.isFrob U q (by simp) l m (ψ <| lg · |>.toAdd) (ψ.val_isUnit _).ne_zero (by simp [*,
      ← ψ.map_nsmul_eq_pow]) (G.map (algebraMap ..)) ⟨k0 z (by simp +contextual [h]), fun k o ↦
      (act o z).trans (by simp [h, hK])⟩).symm)) (hS p)).trans congr(_ • (_ * $(show _ =
    σ (heckeAction (P g _)) by simp [↓p, ↓sub_mul, -nsmul_eq_mul, ↓nsmul_eq_mul _
    (σ _), -map_smul, by simpa using hm.symm.dvd.trans (Q.dvd_q_sub_one j).natCast])))⟩
