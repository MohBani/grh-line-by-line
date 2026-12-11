-- Excerpt of grh-compact New/RealPlace/Size.lean:15 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.Size

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
structure excerpt_Size where
  ofSize : ℕ → Set A
  mul_mem_ofSize {i j x y} : x ∈ ofSize i → y ∈ ofSize j → x * y ∈ ofSize (i + j)
  sum_mem_ofSize {i} {n : Type} [Fintype n] {f : n → A} :
    card n ≤ 𝔰.r + 1 → (∀ a, f a ∈ ofSize i) → ∑ a, f a ∈ ofSize (i + 1)
  neg_star_mem_ofSize {i x} : (-x ∈ ofSize i ↔ x ∈ ofSize i) ∧ (star x ∈ ofSize i ↔ x ∈ ofSize i)
  zero_one_mem_ofSize i : 0 ∈ ofSize i ∧ 1 ∈ ofSize i
  gram_mem_ofSize : (∀ i j, T.splitGram i j ∈ ofSize 1) ∧ ∀ i j, T.splitGram⁻¹ i j ∈ ofSize 1
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
noncomputable def excerpt_weylRatio j p q := (weylElem j q)⁻¹ * (weylElem j p : T.G)
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
lemma excerpt_coe_weylRatio : (weylRatio j p q : T.G).1.1 = diagonal fun i ↦ ite (floorOf i < j ⊓ 𝔰.ϱ) (ite
    (level i < 𝔰.ϱ) (p (floorOf i) / q (floorOf i)).1 (star (q (floorOf i) / p (floorOf i)).1))
  1 := by ext; simp [weylRatio, weylElem, mul_apply, diagonal, weylOn,
  division_def]; grind [oppositeIndex_spec]
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
lemma excerpt_card_succ_le_floorOf : card {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} = 𝔰.k + 1 + 2 *
  (𝔰.ϱ - (a + 1)) := by simp [card_congr .subtypeSum, Fintype.card_subtype, filter_lt_eq_Ioi]; lia
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
def excerpt_vecsOfSize i := {v : n → A | ∀ a, v a ∈ S.ofSize i}
end Size
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
def excerpt_HasMatSize i (X : Matrix l n A) := ∀ a b, X a b ∈ S.ofSize i
end Size
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
def excerpt_IsHead j (p : ℕ → Aˣ) := ∀ l ≤ j, (∏ a ∈ .range l, p a)⁻¹.1 ∈ S.ofSize 1
end Size
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le
lemma excerpt_row_mem_ofSize_of_dual_frame m (h : ∀ a, a.1 < j → ∃ w,
  (∀ b ≤ a, w (eStar b) = ite (b = a) 1 0) ∧ w ∈ S.vecsOfSize c ∧ X *ᵥ w ∈ S.vecsOfSize d) (z : ∀ k,
  j ≤ floorOf k ∨ level k ≤ 𝔰.ϱ → X m k ∈ S.ofSize d) i : ∀ k, j ≤ floorOf k + i ∨ level k ≤ 𝔰.ϱ →
  X m k ∈ S.ofSize (d + (c + 3) * i) := i.rec z fun i ih k l ↦ by_cases (mem_ofSize_mono <|
  ih k ·) fun _ ↦ (h ⟨floorOf k, by grind⟩ (by lia)).rec fun w ⟨_, hw, e⟩ ↦ mem_ofSize_mono
  (by simpa [entrywise] using sub_mem_ofSize (mem_ofSize_mono (e m)) (dotProduct_mem_ofSize
  (fun k l ↦ ih k (by grind [level_le_or_exists_dual, Matrix.one_apply, -Sum])) fun l ↦
  sub_mem_ofSize (hw l) (HasMatSize.one l k)))
end Size
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le
lemma excerpt_hasMatSize_one_sub_inv [IsHermUnit T.splitGram]
    (hu : u ∈ unipotentBelow j) (hr : star r.1 = r ∧ ↑r ∈ S.ofSize 1) (h :
  ∀ a : Fin 𝔰.ϱ, a.1 < j → ∃ w, (∀ b ≤ a, w (eStar b) = ite (b = a) 1 0) ∧ w ∈ S.vecsOfSize c ∧
  (r⁻¹.1 • (1 - u.1.1)) *ᵥ w ∈ S.vecsOfSize c) : S.HasMatSize (c + 4 + (2 * c + 8) * j) (r⁻¹.1 •
  (1 - u⁻¹.1.1)) := fun i k ↦ mem_ofSize_mono (row_mem_ofSize_of_dual_frame i (h · · |>.elim
  fun w ⟨e, m, n⟩ ↦ ⟨u *ᵥ w, by grind [unitriGroup_mulVec_dual (unipotentBelow_le_unitriGroup hu)
  .refl], fun k ↦ by simpa using (sub_mem_ofSize (mem_ofSize_mono (m k)) (S.2 hr.2 (n k))),
  (mem_ofSize_mono <| by simpa using S.4.1.2 <| n ·)⟩) (fun k e ↦ adjoint_apply_mem_ofSize
  (by simp [*, ← inverse_star_unit, ← U.form_mul_inv_eq]) i k fun n l ↦
  (row_mem_ofSize_of_dual_frame n h (fun m _ ↦ by simp [mem_unipotentBelow.1 hu n m (by grind
  [splitGram_eq_ite_oppositeIndex, oppositeIndex_spec, -Sum])]) j · (by lia))) j k (by lia))
end Size
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le
variable {K : Set (U _)} (o : ∀ ⦃x⦄, x ∈ K → S.HasMatSize 1 x.1.1) (hj : j ≤ 𝔰.ϱ)
  (h' : ∃ η ∈ unitriGroup j, η * ((weylElem j p)⁻¹ * g) ∈ K) (h : s ∈ unitriGroup j ∧ s * g ∈ K)
include o hj h' h
lemma excerpt_minor_mul_dual_mem_ofSize [IsHermUnit T.splitGram]
    (ha : a < j) i : (∏ b ∈ .range (a + 1), p b).1 * s.1.1 i (eStar a) ∈
    S.ofSize (9 * 𝔰.n) := h'.rec fun η ⟨r, h'⟩ ↦ mem_ofSize_mono (by
  have y m d l := inv_mem r m (inl (.castLE a.2 d)) ⟨l, by simp [ha]⟩
  convert det_mem_ofSize _ a.2 fun b d ↦ (o h.2).mul (o h').inv (ite (b = .last _) i
    (eStar (b.castLE a.2))) (inl (d.castLE a.2))
  simp [-coe_units_inv]
  erw [← mul_assoc, det_eq_of_eq_mul_det_one _ (det_eq_one_of_unitriangular fun _ ↦
    (y _ · · |>.trans (by simp))) (ext fun b d ↦ .symm (sum_of_injective _
    (inl_injective.comp (castLE_injective a.2)) _ _ (fun m _ ↦ by dsimp; erw [y] <;> revert m <;>
    simp [Fin.exists_iff] <;> grind) fun _ ↦ rfl)), det_of_isLowerTriangular _ fun b
    d ↦ by simp [mul_apply, *]; grind [unitriGroup_dual_row, one_apply_ne]]
  simp +contextual [prod_univ_castSucc, prod_range, unitriGroup_dual_row h.1, ha.le, mul_apply, *]
  ac_rfl)
end Size
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le
variable {K : Set (U _)} (o : ∀ ⦃x⦄, x ∈ K → S.HasMatSize 1 x.1.1) (hj : j ≤ 𝔰.ϱ)
  (h' : ∃ η ∈ unitriGroup j, η * ((weylElem j p)⁻¹ * g) ∈ K) (h : s ∈ unitriGroup j ∧ s * g ∈ K)
include o hj h' h
lemma excerpt_minors_mem_ofSize [IsHermUnit T.splitGram] :
    ∀ l ≤ j, (∏ a ∈ .range l, p a).1 ∈ S.ofSize (9 * 𝔰.n) := by
  rintro (_ | l) e; simp; lift l to Fin 𝔰.ϱ using by lia
  simpa +contextual [unitriGroup_dual_row h.1 e] using
    minor_mul_dual_mem_ofSize o hj h' h e (eStar l)
end Size
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le
variable {K : Set (U _)} (o : ∀ ⦃x⦄, x ∈ K → S.HasMatSize 1 x.1.1) (hj : j ≤ 𝔰.ϱ)
  (h' : ∃ η ∈ unitriGroup j, η * ((weylElem j p)⁻¹ * g) ∈ K) (h : s ∈ unitriGroup j ∧ s * g ∈ K)
include o hj h' h
lemma excerpt_head_entries_mem_ofSize [IsHermUnit T.splitGram]
    (hp : S.IsHead j p) (ha : a < j) : let N := S.ofSize (10 * 𝔰.n)
  (p a).1 ∈ N ∧ (p a)⁻¹.1 ∈ N ∧ ∀ i, s.1.1 i (eStar a) ∈ N := by
  obtain _ := S.mul_mem_ofSize (hp _ ha.le) (minors_mem_ofSize o hj h' h _ ha),
    S.mul_mem_ofSize (hp _ ha) (minors_mem_ofSize o hj h' h _ ha.le),
    (S.mul_mem_ofSize (hp _ ha) <| minor_mul_dual_mem_ofSize o hj h' h ha ·)
  simp [prod_range_succ, mul_assoc, -Units.coe_prod] at *; grind [mem_ofSize_mono]
end Size
end

section
open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le
variable {K : Set (U _)} (o : ∀ ⦃x⦄, x ∈ K → S.HasMatSize 1 x.1.1) (hj : j ≤ 𝔰.ϱ)
  (h' : ∃ η ∈ unitriGroup j, η * ((weylElem j p)⁻¹ * g) ∈ K) (h : s ∈ unitriGroup j ∧ s * g ∈ K)
include o hj h' h
lemma excerpt_hasMatSize_of_isHead [IsHermUnit T.splitGram]
    (hp : S.IsHead j p) (hν : s ∈ unipotentBelow j) :
  S.HasMatSize (60 * 𝔰.n ^ 2) g.1.1 ∧ S.HasMatSize (99 * 𝔰.n ^ 2) ((weylElem j p)⁻¹ * g).1.1 :=
  (fun a ↦ ⟨a, .mono (.mul (i := 10 * 𝔰.n) (by simp_all [head_entries_mem_ofSize o _ h' h])
  a)⟩) (.mono (by simpa using (HasMatSize.one.sub (hasMatSize_one_sub_inv (r := 1) hν (by simp)
  fun a e ↦ ⟨Pi.single (eStar a) 1, by simpa [-Sum.forall, vecsOfSize] using (sub_mem_ofSize
  (by simp) <| (head_entries_mem_ofSize o hj h' h hp e).2.2 ·)⟩)).mul (o h.2)) (by nlinarith))
end Size
end

