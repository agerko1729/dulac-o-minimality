module

public import SharpLN.FramePullbacks
public import SharpLN.MonomialCharts

/-!
# The differential format of Laurent maps

Image suprema, exponents, dimension and margin suffice.
Intercepts, Laurent factors and reciprocal inner radii are
absent from the rules and from the format.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.MonomialChart

noncomputable section

open Annular MvPolynomial SharpLN.Polynomial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] (T : MonomialChart ι)
  {A : Product ι} {l : ℝ} {B : ℕ}

theorem euler {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) {i : ι} (hi : i ∈ A.euler) (j : ι) :
    A.D i (fun t => T.map t j) z = (T.exponent j i : ℂ) * T.map z j := by
  have hd := (T.analytic hz).differentiableAt
  let v : ι → ℂ := Pi.single i 1
  have he : z * v = z i • v := by
    funext k
    by_cases hk : k = i <;> simp [v, hk]
  have hv : T.linear ℂ v j = (T.exponent j i : ℂ) := by
    simp [linear, v, Pi.single_apply, mul_ite]
  have h := T.differential hz v
  rw [he, map_smul] at h
  unfold Product.D
  rw [ite_eq_left hi]
  change z i * partialD (fun t => T.map t j) z i = _
  rw [partialD_eq (differentiableAt_pi.mp hd j), fderiv_apply hd]
  change z i * fderiv ℂ T.map z v j = _
  simpa [hv, mul_comm] using congrFun h j

structure Budget (A : Product ι) (l : ℝ) (B : ℕ) : Prop where
  euler : ∀ i, i ∈ A.euler
  dimension : Fintype.card ι ≤ B
  enlarged : 1 < l
  gap : 1 / (l - 1) ≤ B
  size : 2 ≤ B
  exponents : ∀ i j, |T.exponent i j| ≤ B
  image : ∀ z ∈ A.P l, ∀ i, ‖T.map z i‖ ≤ B

variable {T}

omit [DecidableEq ι] in
theorem Budget.norm (h : T.Budget A l B) (i j : ι) : ‖(T.exponent i j : ℂ)‖ ≤ (B : ℝ) := by
  have he : (|(T.exponent i j : ℝ)| : ℝ) ≤ B := by exact_mod_cast h.exponents i j
  simpa using he

variable (T)

def numbering (ι : Type*) [Fintype ι] : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι

/-- Each monomial itself is a chain entry. -/
def chain (h : T.Budget A l B) : Chain A l (Fintype.card ι) B where
  format_ge := h.size
  dim_le := h.dimension
  length_le := h.dimension
  enlarged := h.enlarged
  gap_le := h.gap
  val z a := T.map z ((numbering ι).symm a)
  rule i a := C (T.exponent ((numbering ι).symm a) i : ℂ) * X (.inr a)
  holomorphic z hz := differentiableAt_pi.mpr fun a => differentiableAt_pi.mp
    (T.analytic fun i => Product.nonzero hz (h.euler i)).differentiableAt _
  bounded z hz a := h.image z hz _
  degree_le i a := (totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X]; have := h.size; omega)
  norm_le i a := (norm₁_mul_le _ _).trans (by simpa only [norm₁_C, norm₁_X, mul_one] using h.norm ((numbering ι).symm a) i)
  ode z hz i a := by
    simpa only [onGraph, map_mul, eval_C, eval_X, Sum.elim_inr] using
      T.euler (fun j => Product.nonzero hz (h.euler j)) (h.euler i) ((numbering ι).symm a)

/-- Restrict to any set of target rows, for example the
logarithmic variables of the old prefix. -/
def project (f : κ → ι) (z : ι → ℂ) (j : κ) := T.map z (f j)

def chart (h : T.Budget A l B) (f : κ → ι) {S : Set (κ → ℂ)} {w : (κ → ℂ) → κ → ℂ}
    (hs : Set.MapsTo (T.project f) (A.P l) S) (hw : ∀ z ∈ S, w z = z) :
    FrameChart A l S w (Fintype.card ι) B where
  chain := T.chain h
  map := T.project f
  coord j := numbering ι (f j)
  entry z j := by simp [chain, project]
  into := hs
  multiplier i j := C (T.exponent (f j) i : ℂ)
  degree_le _ _ := by rw [totalDegree_C]; exact Nat.zero_le _
  norm_le i j := by simpa only [norm₁_C] using h.norm (f j) i
  frame_eq z hz i j := by
    rw [hw _ (hs hz)]
    simp only [project, onGraph, eval_C]
    exact T.euler (fun a => Product.nonzero hz (h.euler a)) (h.euler i) (f j)

end

end SharpLN.MonomialChart
