-- Excerpt of grh-compact New/Exchange/GridMove.lean:113 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.PairTensorData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).

This file: Tuples of matrices, tidy data on paths, and the periods of the staircase. Weights,
levels, kernels and final period along the definite edges of the grids. -/

noncomputable section

open BigOperators Finset Fintype Function Matrix

variable {P} {D' : Data P} (ϑ : D'.MFoldTwist) {ϑ' : D'.MFoldTwist} (g :
  ∀ p, GL (D'.NodeIndex p) (Data.gridModulus ϑ').ResRing) (n : ℕ)

namespace Data

/-- Tuples: for each ordered pair of nodes (P, P′), a matrix over the residue ring of
`Data.gridModulus`, columns indexed by the basis of P, rows by that of P′. -/
abbrev EdgeTuple := ∀ e : _ × _,
  Matrix (D'.NodeIndex e.2) (D'.NodeIndex e.1) (gridModulus ϑ).ResRing

/-- Data: complex linear functionals on the space of complex functions of tuples of matrices
(`Data.EdgeTuple`). -/
abbrev GridDatum := (EdgeTuple ϑ → ℂ) →ₗ[ℂ] ℂ

/-- The μ-edges from p to q (those whose character `Data.edgeChar` carries the twist): the first
index changes if p lies in the grid Z, and stays if p lies in the grid V. -/
abbrev IsMuEdge (p q : Node) := p.1 ↔ p.2.1 ≠ q.2.1

/-- The character modulo 𝔪 of an edge: local components (ω_wϑ_w)^l on μ-edges (`Data.IsMuEdge`),
else ω_w^l; l − 1 is the source's second index if the first indices agree, else its first. -/
def edgeChar (e : _ × _) := (gridModulus ϑ).charOfTamePart
  (gridTamePart ϑ (IsMuEdge e.1 e.2) (ite (e.1.2.1 = e.2.2.1) e.1.2.2 e.1.2.1))

/-- The family g lies in the level `Data.nodeLevel` at the node (0, m) of both grids, and at (a, a)
its value in Z is its value in V extended by 1. -/
def IsAdmissibleFamily {D : Data P} {ϑ : D.MFoldTwist} (g :
  ∀ p, GL (D.NodeIndex p) (gridModulus ϑ).ResRing) := (∀ z, g (z, 0, D.m) ∈ nodeLevel ..) ∧
  ∀ a, g (_, a, a) = blockInlGL (D.gridDiagEquiv a) (g (_, a, a))

/-- The tuple S moved by g: on an edge from P to P′ the matrix x becomes g_{P′}⁻¹ x g_P. -/
def tupleAction (S : EdgeTuple ϑ') (e : Node × Node) := (g e.2)⁻¹.1 * S e * (g e.1).1

/-- The product over the edges e in w of the character `Data.edgeChar` of e at det g(target)/det
g(source). -/
def edgeCharProd (w : Finset (Node × Node)) : ℂ := ∏ e ∈ w,
  (edgeChar ϑ' e).toUnitHom ((g e.2).det / (g e.1).det)

/-- The number |R|^((2n_m)²), R the residue ring of `Data.gridModulus`; used as a bound for the
number of matrices on an edge. -/
abbrev tupleBound := card (D'.gridModulus ϑ).ResRing ^ (2 * D'.n D'.m) ^ 2

/-- For every pair of nodes in w that is a μ-edge (`Data.IsMuEdge`), the matrix of the tuple S at
that pair has a left inverse over O_E/𝔪. -/
abbrev LeftInvOnMuEdges (S : EdgeTuple ϑ') (w : Finset (Node × Node)) := ∀ e ∈ w, IsMuEdge e.1 e.2 →
  HasLeftInv (S e)

/-- Λ is a combination of at most `Data.tupleBound`^n point evaluations, each non-zero coefficient a
root of unity at a tuple with left invertible matrices on the μ-edges in w. -/
def IsShortSum (w : Finset (Node × Node)) (Λ : GridDatum ϑ') := ∃ X : Type, ∃ W,
  ∃ (c : X → ℂ) (s : X → _), #W ≤ tupleBound ϑ' ^ n ∧
  (∀ x, c x ≠ 0 → IsOfFinOrder (c x) ∧ LeftInvOnMuEdges (s x) w) ∧ ∀ f, Λ f = ∑ x ∈ W, c x * f (s x)

/-- The datum f ↦ Λ(S ↦ ∑_x κ(S, x) f(t(S, x))): each tuple S is replaced by the tuples t(S, x)
with weights κ(S, x). -/
abbrev GridDatum.bind {D : Data P} {ϑ : D.MFoldTwist} (Λ : GridDatum ϑ) {X : Type} [Fintype X] (κ :
  _ → X → ℂ) (t : _ → X → _) := (Λ ∘ₗ .pi fun S ↦ ∑ x, κ S x • .proj (t S x) : GridDatum ϑ)

/-- Tidy data of order n for the edges w: admissible families g (`Data.IsAdmissibleFamily`) multiply
Λ by `Data.edgeCharProd` g w, and Λ is a short sum (`Data.IsShortSum`). -/
structure IsTidy {D : Data P} {ϑ : D.MFoldTwist} (n : ℕ) (w : Finset (Node × Node)) (Λ :
  GridDatum ϑ) where
  equivariant g : IsAdmissibleFamily g → ∀ f, Λ (f <| tupleAction g ·) = edgeCharProd g w * Λ f
  isShortSum : IsShortSum n w Λ

/-- Λ is a short sum (`Data.IsShortSum`), and each family g lying in the levels at the nodes (0,
i), i ≤ m, of both grids multiplies Λ by `Data.edgeCharProd` g w. -/
def IsLevelTidy (w : Finset (Node × Node)) (Λ : GridDatum ϑ') := IsShortSum n w Λ ∧ ∀ g, (∀ z, ∀ i ≤
  D'.m, g (z, 0, i) ∈ nodeLevel ..) → ∀ f, Λ (f <| tupleAction g ·) = edgeCharProd g w * Λ f

/-- The edge of grid z from the node (a, b) to the node (a, b+1), as an ordered pair of nodes. -/
abbrev verticalEdge (z : Bool) (a b : ℕ) := ((z, a, b), z, a, b + 1)

/-- The ordered pair of grid nodes (`Data.Node`) from (z, a, b) to (z, a + 1, b): the edge
that raises the index a by one. -/
abbrev rowEdge (z : Bool) (a b : ℕ) := ((z, a, b), z, a + 1, b)

/-- The set of edges from (0, i) to (0, i + 1) in grid z, for b ≤ i < m. -/
def legEdges (z : Bool) (b : ℕ) := (Ico b D'.m).image (verticalEdge z 0)

/-- The edges of a path in grid z: (0, j) → (0, j+1) for b ≤ j < m, and (i, b) → (i+1, b) for i
< a. -/
def gridPath (z : Bool) (a b : ℕ) := (range a).image (rowEdge z · b) ∪ D'.legEdges z b

/-- The edges of the path of stage n: in both grids, those from (0, n) to (n, n) and those from (0,
n) to (0, m). -/
abbrev path := D'.gridPath false n n ∪ D'.gridPath true n n

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) (z : Bool) (b : ℕ) in
/-- The composite of the descents `Data.descentMove` from node (0, m) to node (0, b) of grid z, each
with the matrix that S puts on its edge; zero for b > m. -/
def legDescents b : D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z 0 b := if b < D.m then descentMove (S
  (verticalEdge ..)) ∘ₗ legDescents _ else
  Pi.single (M := (D.GridForm .. →ₗ[ℂ] D.GridForm z 0 ·)) _ .id b

variable {D : Data P} {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) (z : Bool) {j} (ϑ₁ : D.MFoldTwist) (w :
  Finset (Node × Node))

/-- The map on forms from node (0, m) to node (a, b) of grid z: descend to (0, b), then lift a
times, using the matrices S puts on the edges. -/
def gridPathMap : ∀ a b, D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z a b
  | 0, _ => legDescents S .. | _ + 1, _ => liftMove (S (rowEdge ..)) ∘ₗ gridPathMap ..

end Data
end
