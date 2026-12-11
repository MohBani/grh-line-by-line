-- Excerpt of grh-compact New/Patching/OnePrimeTie.lean:44 at commit 72fead1, modified as described in REFERENCE.md.
import New.Patching.OnePrimeTie

open Function Nat Algebra ComplexOrder Fint Fintype Group Module MonoidHom Pi Polynomial Submodule
variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  [Algebra E Ω] {n} [Fintype n] [Nonempty n] {V κ J} [Fintype J] {ν c}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (hQ : ∀ j, D.IsOffLevel ![] (Q.w j))
  {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E] {a :
  _ →* EllAdicIntegers} (hN : ∀ x g, (N x g).1 = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) •
  (x.galRep g).1) (ha : ∀ j, a (Q.frobData j).isPlaceOver.tameGenerator = 1)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
omit [Nonempty n] [V.IsStd] [WeilData E] in
/-- Testing on eigenvectors. Let ρ(Γ) consist of operators at w, g = f(· − k) − i·f, W = ∑_γ
g(c(γ))ρ(γ), b = B∘W. If r(x)z = s(x)Bz via ι for all nonzero z of a system x on which Γ
acts by ψ∘c, ψ(k) ≠ i, then W·r = b·s. -/
theorem BaseLevel.excerpt_weightedSum_ext {j} {r s : D.heckeAlgebra Q.w} {Γ} [Group Γ] [Fintype Γ] {ρ :
  Γ →* D.integralEnd Q.w} {c g b} k i (B : _ →ₗ[ℂ] _) (hρ : ∀ g, ρ g ∈ D.localOps Q j) (hb : ∀ y,
  b.1 y = B ((weightedSum ρ c g).1 y)) (f : ZMod (ℓ ^ ν) → ℂ) (h : ∀ x (ψ : AddChar _ ℂ) z,
  z.1 ∈ x.1.1 → (∀ g, (ρ g).1 z = ψ (c g).toAdd • z) → z.1 ≠ 0 → ψ k ≠ i → ιℓ.symm (r.1 x) • z.1 =
  ιℓ.symm (s.1 x) • B z) (e : ∀ x, f (x - k) - i * f x = g x := by simp) :
  weightedSum ρ c g * heckeAction r = b * heckeAction s := Subtype.ext (formEnd_ext fun x y hy ↦ by
  let T := ∑ g, (.proj ((c g).toAdd - k) - i • .proj (c g).toAdd : (_ → ℂ) →ₗ[ℂ] ℂ).smulRight
    ((ρ g).1 y); ext1
  simpa [T, hb, weightedSum, e, Int.cast_smul_eq_zsmul, heckeAction, systemAction,
    diagOp_apply _ x hy, ← SetLike.mk_smul_mk, LinearMap.restrict_apply]
    using congr($(((AddChar.complexBasis _).ext fun ψ ↦ dite _ _root_.id fun o ↦ h x ψ⁻¹ _
    (by choose a q using hρ; simp [T, q, sum_mem, smul_mem, Isotypic.map_mem (a _).2 hy]) (fun
    g ↦ by simpa [T, Finset.smul_sum] using sum_equiv (.mulLeft g) _ _ (by simp [← ψ.map_add_eq_mul,
    smul_smul, mul_left_comm, mul_sub, add_sub])) (o ∘ by simp +contextual) (o <| by simp [← ·, T,
    sub_eq_neg_add, ψ.map_add_eq_mul]) : ιℓ.symm _ • (formsOfLevel _).subtype ∘ₗ T =
    ιℓ.symm _ • B ∘ₗ T)) f))

