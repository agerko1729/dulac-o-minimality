module

public import SharpLN.ConstantProduct
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Pulling chains back through a change of frame

A map is given by coordinate entries of a product chain. Its
frame multipliers may themselves be polynomial outputs. This
allows point coordinates with zero frame and logarithmic
coordinates arbitrarily close to zero. The chain rule never
divides by a frame coefficient.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

open MvPolynomial SharpLN.Polynomial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Product ι} {l : ℝ} {B m k p : ℕ}

/-- Ordinary partial derivative in a single ambient coordinate. -/
def partialD (f : (ι → ℂ) → ℂ) (z : ι → ℂ) (i : ι) :=
  deriv (fun t => f (Function.update z i t)) (z i)

theorem partialD_eq {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hd : DifferentiableAt ℂ f z) (i : ι) :
    partialD f z i = fderiv ℂ f z (Pi.single i 1) := by
  have hv : HasFDerivAt f (fderiv ℂ f z) (Function.update z i (z i)) := by
    rw [Function.update_eq_self]
    exact hd.hasFDerivAt
  exact (hv.comp_hasDerivAt (z i) (hasDerivAt_update z i (z i))).deriv

theorem frame_comp {φ : (ι → ℂ) → κ → ℂ} {F : (κ → ℂ) → ℂ} {z : ι → ℂ}
    (hd : DifferentiableAt ℂ φ z) (hF : DifferentiableAt ℂ F (φ z)) (i : ι)
    (M v : κ → ℂ) (he : ∀ j, A.D i (fun t => φ t j) z = M j * v j) :
    A.D i (F ∘ φ) z = ∑ j, M j * (v j * partialD F (φ z) j) := by
  let a := if i ∈ A.euler then z i else 1
  let u := fderiv ℂ φ z (Pi.single i 1)
  have hu (j : κ) : a * u j = M j * v j := by
    have hj := he j
    change a * partialD (fun t => φ t j) z i = _ at hj
    rw [partialD_eq (differentiableAt_pi.mp hd j), fderiv_apply hd] at hj
    exact hj
  change a * partialD (F ∘ φ) z i = _
  rw [partialD_eq (hF.comp z hd), fderiv_comp z hF hd]
  change a * fderiv ℂ F (φ z) u = _
  conv_lhs => rw [← Finset.univ_sum_single u, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [partialD_eq hF j, ← mul_assoc (M j), ← hu, mul_assoc]
  congr 1
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- Target rules in a specified diagonal frame. No assumption
of nondegeneracy of the frame is needed. -/
structure FrameChain (S : Set (κ → ℂ)) (v : (κ → ℂ) → κ → ℂ) (m k : ℕ) where
  dim_le : Fintype.card κ ≤ k
  length_le : m ≤ k
  val : (κ → ℂ) → Fin m → ℂ
  rule : κ → Fin m → Poly κ m
  diff : ∀ z ∈ S, DifferentiableAt ℂ val z
  bounded : ∀ z ∈ S, ∀ j, ‖val z j‖ ≤ k
  degree_le : ∀ j h, (rule j h).totalDegree ≤ k
  norm_le : ∀ j h, norm₁ (rule j h) ≤ k
  ode : ∀ z ∈ S, ∀ j h, v z j * partialD (fun y => val y h) z j = onGraph (rule j h) val z

def Product.frame (A : Product ι) (z : ι → ℂ) (i : ι) := if i ∈ A.euler then z i else 1

def Chain.framed (G : Chain A l m k) : FrameChain (A.P l) A.frame m k :=
  ⟨G.dim_le, G.length_le, G.val, G.rule, G.holomorphic, G.bounded, G.degree_le, G.norm_le, G.ode⟩

def fromOriginal {n : ℕ} {C : LN.Cell n} {δ : ℝ}
    (G : LN.Chain (C.extend δ) m) (h : G.Budget k) :
    FrameChain (C.extend δ).domain (C.extend δ).frame m k where
  dim_le := by simpa using (show n ≤ k by have := h.sizes; omega)
  length_le := by have := h.sizes; omega
  val := G.value
  rule j i := LN.statePoly (G.rule i j)
  diff z hz := differentiableAt_pi.mpr fun i => (G.analytic z hz i).differentiableAt
  bounded z hz i := ((G.bounded z hz i).trans G.sup_le_weight).trans h.cost
  degree_le j i := by
    refine (LN.statePoly_degree _).trans ((Nat.cast_le (α := ℝ)).mp ?_)
    linarith [G.rule_le_weight i j, norm₁_nonneg (G.rule i j), h.cost]
  norm_le j i := by
    refine (LN.statePoly_norm _).trans ?_
    linarith [G.rule_le_weight i j, Nat.cast_nonneg (α := ℝ) (G.rule i j).totalDegree, h.cost]
  ode z hz j i := (G.eqn z hz i j).trans (LN.statePoly_eval _ _ _).symm

variable {S : Set (κ → ℂ)} {v : (κ → ℂ) → κ → ℂ}

/-- The chart entries represent the map itself. In particular,
large constants multiplying Laurent monomials are not charged
as coefficients of the differential rules. -/
structure FrameChart (A : Product ι) (l : ℝ) (S : Set (κ → ℂ))
    (v : (κ → ℂ) → κ → ℂ) (p B : ℕ) where
  chain : Chain A l p B
  map : (ι → ℂ) → κ → ℂ
  coord : κ → Fin p
  entry : ∀ z j, chain.val z (coord j) = map z j
  into : Set.MapsTo map (A.P l) S
  multiplier : ι → κ → Poly ι p
  degree_le : ∀ i j, (multiplier i j).totalDegree ≤ B
  norm_le : ∀ i j, norm₁ (multiplier i j) ≤ B
  frame_eq : ∀ z ∈ A.P l, ∀ i j,
    A.D i (fun t => map t j) z = onGraph (multiplier i j) chain.val z * v (map z) j

namespace FrameChart

variable (T : FrameChart A l S v p B) (G : FrameChain S v m k)

omit [Fintype κ] [DecidableEq κ] in
theorem diff {z : ι → ℂ} (hz : z ∈ A.P l) : DifferentiableAt ℂ T.map z := by
  apply differentiableAt_pi.mpr
  intro j
  simp only [← T.entry]
  exact differentiableAt_pi.mp (T.chain.holomorphic z hz) _

def format (B k : ℕ) := B + k + k * (B * k)

theorem format_primrec : Primrec₂ format :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp .fst .snd)
    (Primrec.nat_mul.comp .snd (Primrec.nat_mul.comp .fst .snd))).to₂

theorem format_bounds (B k : ℕ) : B + k ≤ format B k ∧ k * (B * k) ≤ format B k := by
  unfold format
  omega

def entries (z : ι → ℂ) : Fin (p + m) → ℂ :=
  Fin.append (T.chain.val z) (G.val (T.map z))

def left : ι ⊕ Fin p → ι ⊕ Fin (p + m)
  | .inl j => .inl j
  | .inr h => .inr (Fin.castAdd m h)

def right : κ ⊕ Fin m → ι ⊕ Fin (p + m)
  | .inl j => .inr (Fin.castAdd m (T.coord j))
  | .inr h => .inr (Fin.natAdd p h)

def subst {σ τ : Type*} (f : σ → τ) (q : MvPolynomial σ ℂ) : MvPolynomial τ ℂ :=
  q.eval₂ C (X ∘ f)

theorem degree_subst_le {σ τ : Type*} (f : σ → τ) (q : MvPolynomial σ ℂ) :
    (subst f q).totalDegree ≤ q.totalDegree := by
  simpa [subst] using degree_subst q (X ∘ f) (k := 1) (by simp)

theorem norm_subst_le {σ τ : Type*} (f : σ → τ) (q : MvPolynomial σ ℂ) :
    norm₁ (subst f q) ≤ norm₁ q := by
  simpa [subst] using norm₁_subst_le q (X ∘ f) (L := 1) le_rfl (by simp)

theorem eval_subst {σ τ : Type*} (f : σ → τ) (q : MvPolynomial σ ℂ) (x : τ → ℂ) :
    eval x (subst f q) = eval (x ∘ f) q := by
  have he : (eval x).comp C = RingHom.id ℂ := by ext a; simp
  rw [subst, eval_eval₂, he, eval₂_id]
  simp [Function.comp_def]

theorem eval_left (q : Poly ι p) (z : ι → ℂ) :
    onGraph (subst left q) (T.entries G) z = onGraph q T.chain.val z := by
  rw [onGraph, eval_subst]
  have he : Sum.elim z (T.entries G z) ∘ left = Sum.elim z (T.chain.val z) := by
    funext u
    cases u <;> simp [left, entries]
  rw [he]
  rfl

theorem eval_right (q : Poly κ m) (z : ι → ℂ) :
    onGraph (subst T.right q) (T.entries G) z = onGraph q G.val (T.map z) := by
  rw [onGraph, eval_subst]
  have he : Sum.elim z (T.entries G z) ∘ T.right = Sum.elim (T.map z) (G.val (T.map z)) := by
    funext u
    cases u <;> simp [right, entries, T.entry]
  rw [he]
  rfl

def equation (i : ι) (h : Fin m) : Poly ι (p + m) :=
  ∑ j, subst left (T.multiplier i j) * subst T.right (G.rule j h)

theorem equation_degree (i : ι) (h : Fin m) : (T.equation G i h).totalDegree ≤ B + k := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (add_le_add ((degree_subst_le _ _).trans (T.degree_le _ _))
    ((degree_subst_le _ _).trans (G.degree_le _ _)))

theorem equation_norm (i : ι) (h : Fin m) : norm₁ (T.equation G i h) ≤ k * ((B : ℝ) * k) := by
  unfold equation
  refine (norm₁_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : κ, (B : ℝ) * k := Finset.sum_le_sum fun j _ =>
      (norm₁_mul_le _ _).trans (mul_le_mul ((norm_subst_le _ _).trans (T.norm_le i j))
        ((norm_subst_le _ _).trans (G.norm_le j h)) (norm₁_nonneg _) (Nat.cast_nonneg _))
    _ = Fintype.card κ * ((B : ℝ) * k) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr G.dim_le)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem equation_eval {z : ι → ℂ} (hz : z ∈ A.P l) (i : ι) (h : Fin m) :
    A.D i (fun t => G.val (T.map t) h) z = onGraph (T.equation G i h) (T.entries G) z := by
  have hd := frame_comp (T.diff hz) (differentiableAt_pi.mp (G.diff _ (T.into hz)) h)
    i (fun j => onGraph (T.multiplier i j) T.chain.val z) (v (T.map z)) (T.frame_eq z hz i)
  refine hd.trans ?_
  simp only [equation, onGraph, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg₂ (· * ·) (T.eval_left G _ _).symm
    ((G.ode _ (T.into hz) j h).trans (T.eval_right G _ _).symm)

/-- Pullback with an explicit primitive-recursive format cost.
A degree `d` test in both the old coordinates and the states
remains of degree at most `d` after `subst T.right`. -/
def pull : Chain A l (p + m) (format B k) where
  format_ge := by have := T.chain.format_ge; have := format_bounds B k; omega
  dim_le := by have := T.chain.dim_le; have := format_bounds B k; omega
  length_le := (Nat.add_le_add T.chain.length_le G.length_le).trans (format_bounds _ _).1
  enlarged := T.chain.enlarged
  gap_le := T.chain.gap_le.trans (Nat.cast_le.mpr ((Nat.le_add_right B k).trans (format_bounds _ _).1))
  val := T.entries G
  rule i := Fin.append (fun h => subst left (T.chain.rule i h)) (T.equation G i)
  holomorphic z hz := by
    apply differentiableAt_pi.mpr
    intro h
    refine Fin.addCases (fun j => ?_) (fun j => ?_) h
    · simp only [entries, Fin.append_left]
      exact differentiableAt_pi.mp (T.chain.holomorphic z hz) j
    · simp only [entries, Fin.append_right]
      exact (differentiableAt_pi.mp (G.diff _ (T.into hz)) j).comp z (T.diff hz)
  bounded z hz h := by
    have hb := format_bounds B k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) h
    · rw [entries, Fin.append_left]
      exact (T.chain.bounded z hz j).trans (Nat.cast_le.mpr (by omega))
    · rw [entries, Fin.append_right]
      exact (G.bounded _ (T.into hz) j).trans (Nat.cast_le.mpr (by omega))
  degree_le i h := by
    have hb := format_bounds B k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) h
    · rw [Fin.append_left]
      exact (degree_subst_le _ _).trans ((T.chain.degree_le i j).trans (by omega))
    · rw [Fin.append_right]
      exact (T.equation_degree G i j).trans hb.1
  norm_le i h := by
    have hb := format_bounds B k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) h
    · rw [Fin.append_left]
      exact (norm_subst_le _ _).trans ((T.chain.norm_le i j).trans (Nat.cast_le.mpr (by omega)))
    · rw [Fin.append_right]
      exact (T.equation_norm G i j).trans (by exact_mod_cast hb.2)
  ode z hz i h := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) h
    · simp only [entries, Fin.append_left]
      exact (T.chain.ode z hz i j).trans (T.eval_left G _ _).symm
    · simp only [entries, Fin.append_right]
      exact T.equation_eval G hz i j

theorem pull_output (q : Poly κ m) (z : ι → ℂ) :
    onGraph (subst T.right q) (T.pull G).val z = onGraph q G.val (T.map z) :=
  T.eval_right G q z

end FrameChart

end

end SharpLN.Annular
