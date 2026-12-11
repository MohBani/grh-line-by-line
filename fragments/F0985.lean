-- Excerpt of grh-compact New/Exchange/GridParameters.lean:18 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
protected def excerpt_GridIndex j := BlockIndex (BlockIndex (BlockIndex D.RowIndex Unit z.toNat)
  (Fin (D.t + z.toNat)) i) (Fin (D.t - z.toNat)) j deriving Fintype
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
def excerpt_gridNumber : BlockIndex D.RowIndex Unit z.toNat ≃ Fin (D.r + z.toNat) :=
  z.rec D.basisNumber ((D.basisNumber.sumCongr finOneEquiv.symm).trans finSumFinEquiv)
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
def excerpt_gridBlockEquiv {z i} := show D.GridIndex z i j ≃ _ from equivSum (equivSum (D.gridNumber z) i) j
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
def excerpt_gridSigns j (x : D.GridIndex z i j) :=
  (D.gridBlockEquiv x).elim (Sum.elim (entrySign o j <| ·.1 + 1 - D.k) 1) 1
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
def excerpt_gridParam j (τ : D.Φ) : HCParam (D.gridSigns z o i j) := fun x ↦
  let y := (D.gridBlockEquiv x).elim (Sum.elim (2 * D.rowParameter τ ·.1) fun (l, b) ↦ 2 * D.w
    (l + 1) τ + D.t - 1 - 2 * b) fun (l, b) ↦ D.t - 1 - 2 * (D.w (l + 1 + o) τ + z.toNat) - 2 * b
  bif z then y + 1 else ite ((j + i) % 2 = 1) (y - 1) y
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
def excerpt_signsY j : D.Y j → ℤˣ := D.gridSigns false 0 0 j
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
def excerpt_paramY j : D.Φ → D.Y j → ℤ := D.gridParam false 0 0 j
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
def excerpt_gridWeight c l (n : Type) [Fintype n] τ := (((card n + (!c).toNat) / 2 :) - D.w (l + 1) τ : ℤ)
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
def excerpt_gridHarmonic o d c l z a b i j := jointHarmonic (D.gridWeight c l (D.GridIndex z a b))
  (D.gridWeight c l (D.GridIndex z i j)) (negIf d (D.gridParam z o a b))
  (negIf d (D.gridParam z o i j)) (D.gridSigns z o a b) (D.gridSigns z o i j)
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
lemma excerpt_card_neg_gridSigns_eq_sum : negCount (D.gridSigns z o i j) = ∑ n ∈ range (D.r + z.toNat), ite
  (entrySign o j (n + 1 - D.k) = -1) 1 0 := by simp [negCount, ↓Fintype.card_subtype, ↓card_filter,
  reindex_equiv D.gridBlockEquiv.symm, gridSigns, sum_range, -sum_boole]; rfl
end Data
end
end

section
noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ
def excerpt_gridDiagEquiv : ∀ j, D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j
  | 0 => .refl _ | j + 1 => (exists_equiv_of_card_neg (b := Sum.elim _ fun _ ↦ (-1) ^ min (j + 1)
    D.m) (by simp [card_gridIndex]; zify [D.t_odd.pos]; lia) (by
    rw [negCount_sumElim, card_neg_gridSigns, card_neg_gridSigns, negCount, neg_one_pow_eq_ite]
    split <;> simp <;> grind)).choose.symm
end Data
end
end

