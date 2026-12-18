module

public import SharpLN.CompactBoxes
public import SharpLN.CompactIntersections
public import SharpLN.CompactSigns
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Graph products on compact supports (§§6.1 and 7.1–2)

This specializes the compact operations to sources formed from
independent graph blocks and a compact base specified by polynomial
sign tests. Each block includes its ambient domain. The estimates
only require the component hypothesis on such compact sources.
The empty collection of blocks needs no component hypothesis.
-/

namespace SharpLN.Presentation

open LN Filtration FiberDescent Set TopologicalSpace MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n m F D d : ℕ}

/-- Record the ambient set, graph, format and degree of each
available block. Geometry and differential equations enter through
the separate component estimate. -/
abbrev Blocks :=
  (n : ℕ) → Set (RealSpace n) → Set (RealSpace n) → ℕ → ℕ → Prop

def joinSet (S : Set (RealSpace n)) (T : Set (RealSpace m)) : Set (RealSpace (n+m)) :=
  project (left n m) ⁻¹' S ∩ project (right n m) ⁻¹' T

/-- Treelike independent products with any number of free coordinates.
The three indices charge block count, maximal format and summed degree. -/
inductive BlockProduct (R : Blocks) :
    (n : ℕ) → Set (RealSpace n) → Set (RealSpace n) → ℕ → ℕ → ℕ → Prop where
  | free (n : ℕ) : BlockProduct R n univ univ 0 n 0
  | block {n f d : ℕ} {W H : Set (RealSpace n)} :
      R n W H f d → BlockProduct R n W H 1 (max n f) (max 1 d)
  | prod {n m b₁ b₂ f₁ f₂ d₁ d₂ : ℕ} {W₁ H₁ : Set (RealSpace n)} {W₂ H₂ : Set (RealSpace m)} :
      BlockProduct R n W₁ H₁ b₁ f₁ d₁ → BlockProduct R m W₂ H₂ b₂ f₂ d₂ →
        BlockProduct R (n+m) (joinSet W₁ W₂) (joinSet H₁ H₂) (b₁+b₂) (max f₁ f₂) (d₁+d₂)

/-- A compact base support inside the ambient set of the blocks.
Primitive presentations only use compact intersections. -/
def sources (R : Blocks) : Assignment :=
  fun n X F D => n ≤ F ∧ ∃ (W H : Set (RealSpace n)) (b f d c : ℕ) (S : Compact n),
    BlockProduct R n W H b f d ∧ b ≤ F ∧ f ≤ F ∧ d + c ≤ D ∧ 0 < c ∧
    (S : Set (RealSpace n)) ⊆ W ∧ Signs (S : Set (RealSpace n)) c ∧
    X = (S : Set (RealSpace n)) ∩ H

/-- Component hypothesis for products with polynomial base constraints. -/
def SourceEstimate (R : Blocks) (E : ℕ → ℕ) : Prop :=
  ∀ n X F D, sources R n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)

variable {R : Blocks} {E : ℕ → ℕ} {X : Set (RealSpace n)}

theorem sources_mono {G c : ℕ} (h : sources R n X F D) (hf : F ≤ G) (hd : D ≤ c) :
    sources R n X G c := by
  obtain ⟨hn, W, H, b, f, d, a, S, hp, hb, hg, he, ht⟩ := h
  exact ⟨hn.trans hf, W, H, b, f, d, a, S, hp, hb.trans hf, hg.trans hf, he.trans hd, ht⟩

theorem sources_product : ProductBounds (sources R) F D (F+F) (D+D) := by
  intro n m hn hm S T F₁ F₂ d₁ d₂ hf hf' hd hd' hS hT
  obtain ⟨_, W, H, b, f, d, c, K, hp, hb, hg, he, hc, hw, hs, hks⟩ := hS
  obtain ⟨_, V, J, b', f', d', c', L, hp', hb', hg', he', hc', hv, ht, hlt⟩ := hT
  refine ⟨by omega, joinSet W V, joinSet H J, b+b', max f f', d+d', c+c', product K L,
    hp.prod hp', by omega, by omega, by omega, by omega, ?_, hs.product ht, ?_⟩
  · intro z hz
    obtain ⟨hz, hz'⟩ := (mem_product K L z).mp hz
    exact ⟨hw hz, hv hz'⟩
  · have h₁ : (product S T : Set (RealSpace (n+m))) = joinSet (S : Set (RealSpace n)) T :=
      Set.ext (mem_product S T)
    have h₂ : (product K L : Set (RealSpace (n+m))) = joinSet (K : Set (RealSpace n)) L :=
      Set.ext (mem_product K L)
    rw [h₁, h₂, hks, hlt]
    ext z
    exact and_and_and_comm

theorem sources_cut (h : sources R n X F D) {Z : Set (RealSpace n)}
    (hZ : IsClosed Z) (hs : Signs Z d) : sources R n (X ∩ Z) F (D+d) := by
  obtain ⟨hn, W, H, b, f, a, c, S, hp, hb, hg, he, hc, hw, ht, rfl⟩ := h
  let T : Compact n := ⟨(S : Set (RealSpace n)) ∩ Z, S.isCompact.inter_right hZ⟩
  exact ⟨hn, W, H, b, f, a, c+d, T, hp, hb, hg, by omega, by omega,
    inter_subset_left.trans hw, ht.inter hs, inter_right_comm _ _ _⟩

theorem SourceEstimate.cutBounds (h : SourceEstimate R E)
    {Z : Set (RealSpace n)} (hZ : IsClosed Z) (hs : Signs Z d) :
    CutBounds (sources R) Z F D F (D+d) ((D+d+2)^E F) := by
  intro m _ S F' c hf hd hS e
  have ht := sources_cut (sources_mono hS hf hd) (hZ.preimage (continuous_project e)) (hs.preimage e)
  exact ⟨ht, h _ _ _ _ ht⟩

theorem SourceEstimate.null_limit (h : SourceEstimate R E)
    {p : ℕ → Compact n} {L : Compact n} (ht : Tendsto p atTop (𝓝 L))
    {v w : RealSpace n} (hw : ∀ i, (p i : Set (RealSpace n)) ⊆ Icc v w)
    (hp : ∀ i, p i ∈ family (sources R) n F D)
    (hz : ∀ i, volume (p i : Set (RealSpace n)) = 0) :
    volume (L : Set (RealSpace n)) = 0 :=
  family_null_limit ht hw hp le_rfl (fun a b => h.cutBounds isClosed_Icc (signs_box a b)) hz

/-- Empty graph collection, with compact semialgebraic supports. -/
def noBlocks : Blocks := fun _ _ _ _ _ => False

theorem BlockProduct.noBlocks {W H : Set (RealSpace n)} {b : ℕ}
    (h : BlockProduct Presentation.noBlocks n W H b F D) : H = univ := by
  induction h with
  | free => rfl
  | block h => exact h.elim
  | prod _ _ ih ih' => simp [ih, ih', joinSet]

theorem polynomial_sources : SourceEstimate noBlocks componentExponent := by
  rintro n X F D ⟨hn, W, H, b, f, d, c, S, hp, _, _, hd, _, _, hs, rfl⟩
  rw [hp.noBlocks, inter_univ]
  have he : componentExponent n ≤ componentExponent F := by unfold componentExponent; omega
  have hc := SignBudget.polynomial_bound (Homeomorph.refl _) (hs.mono (show c ≤ D by omega))
  exact hc.trans (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < D+2) he)

/-- Bounds for the diagonal tube in the coordinate supremum metric. -/
theorem signs_diagonal (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Signs {x | diagonalDist n x ≤ r} (2*n+2) := by
  let p (j : Fin n) : MvPolynomial (Fin (n+n)) ℝ :=
    MvPolynomial.X (left n n j) - MvPolynomial.X (right n n j)
  have hd (j : Fin n) : (p j).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have he : {x | diagonalDist n x ≤ r} =
      {x | (fun j => MvPolynomial.eval x (p j)) ∈ Icc (fun _ => -r) (fun _ => r)} := by
    ext x
    simp only [mem_ofPred_eq, diagonalDist, dist_pi_le_iff hr, Real.dist_eq, abs_le, p,
      MvPolynomial.eval_sub, MvPolynomial.eval_X, project, Function.comp_apply, mem_Icc]
    exact forall_and
  rw [he]
  exact signs_bounds p hd _ _

/-- The cost of an intersection at format `2*F`. -/
def interDegree (E : ℕ → ℕ) (F D : ℕ) : ℕ :=
  let a := productDegree D (D+D)
  let b := a + (2*F+2)
  cutDegree a b ((b+2)^E (F+F))

theorem SourceEstimate.inter (h : SourceEstimate R E) {K L : Compact n} (hn : n ≤ F)
    (hK : K ∈ family (sources R) n F D) (hL : L ∈ family (sources R) n F D) :
    K ⊓ L ∈ family (sources R) n (F+F) (interDegree E F D) := by
  refine family_inter hK hL le_rfl le_rfl sources_product ?_
  intro r hr
  exact h.cutBounds (isClosed_le (continuous_diagonalDist n) continuous_const)
    ((signs_diagonal n r hr.le).mono (show 2*n+2 ≤ 2*F+2 by omega))

/-- Compact semialgebraic sets are themselves available as primitive
presentations via the empty graph product. -/
theorem polynomial_primitive (K : Compact n) (h : Signs (K : Set (RealSpace n)) D) :
    K ∈ primitive (sources R) n n ((D+2)^componentExponent n * (D+2) + 1) := by
  have hs : sources R n (K : Set (RealSpace n)) n (D+1) :=
    ⟨le_rfl, univ, univ, 0, n, 0, D+1, K, BlockProduct.free n, by omega, le_rfl,
      by omega, by omega, subset_univ _, h.mono (by omega), (inter_univ _).symm⟩
  have hb := SignBudget.polynomial_bound (Homeomorph.refl _) h
  obtain ⟨L, hL, he⟩ := primitive_selection (Function.Embedding.refl _) K le_rfl le_rfl
    hs hb (K : Set (RealSpace n)) subset_rfl (fun x _ => connectedComponentIn_subset _ x)
  have he' : L = K := by
    apply SetLike.coe_injective
    change (L : Set (RealSpace n)) = id '' (K : Set (RealSpace n)) at he
    simpa using he
  exact he' ▸ hL

end

end SharpLN.Presentation
