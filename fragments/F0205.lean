-- Excerpt of grh-compact New/Patching/OnePrimeTie.lean:66 at commit 72fead1, modified as described in REFERENCE.md.
import New.Patching.OnePrimeTie

open Function Nat Algebra ComplexOrder Fint Fintype Group Module MonoidHom Pi Polynomial Submodule
variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  [Algebra E Ω] {n} [Fintype n] [Nonempty n] {V κ J} [Fintype J] {ν c}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (hQ : ∀ j, D.IsOffLevel ![] (Q.w j))
  {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E] {a :
  _ →* EllAdicIntegers} (hN : ∀ x g, (N x g).1 = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) •
  (x.galRep g).1) (ha : ∀ j, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
include hN

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let N_x(g) be a(g) times the Galois representation of x, for a character a with values in O.
Each coefficient of the characteristic polynomial of N_x(g), as a function of the system x,
lies in the Hecke algebra of level L. -/
theorem BaseLevel.excerpt_charpoly_mem_heckeAlgebra g i :
  (N ·.1 g |>.1.charpoly.coeff i) ∈ D.heckeAlgebra L := by
  simp_rw [hN, charpoly_smul_coeff]
  refine mul_mem (pow_mem (algebraMap_mem _ (a g)) _) (isClosed_heckeAlgebra.mem_of_tendsto
    (tendsto_pi_nhds.2 (·.2.elim fun _ ⟨m, h⟩ ↦ (Isotypic.attached_galRep m.1
    h).tendsto_charpoly_coeff ..)) (Filter.mem_inf_of_left (eventually_mostFrobenii
    (D.eventually_isOffLevel (L := L)) fun w ⟨_, _, k, h⟩ ↦ ?_)))
  simp [-Int.cast_ite]
  exact mul_mem (intCast_mem ..) fun y e ↦ (formsOfLevel_le_of_eigensystem (N :=
    (heckeSplit (V.formTranslation κ) (isSplit_of_q_prime w.prime_q) _).eqLocus (diagOp _))
    (fun x f m ↦ by simp [diagOp_apply _ x m.1, by simpa [eigenformsAt] using h _ x.2 m]; rfl)
    y.2).subst (localGroupAlgebra_le_endPreserving k (heckeFun_mem_localGroupAlgebra _ (.id _)) _ e)

