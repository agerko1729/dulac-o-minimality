module

public import SharpLN.AnnularSlice
import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# Reflection in the real locus

Conjugate both the arguments and the values. Holomorphicity is
preserved. Ordinary and Euler derivatives commute with this
reflection, which acts on the LN rules and tests by coefficientwise
conjugation. All degree and coefficient norm bounds are unchanged.
-/

namespace SharpLN.Annular

open SharpLN.Polynomial MvPolynomial

noncomputable section

set_option autoImplicit false

variable {ι : Type*} {m B d : ℕ} {l : ℝ} {A : Product ι}

def reflectPoly (p : Poly ι m) : Poly ι m := MvPolynomial.map (starRingEnd ℂ) p

theorem reflect_degree (p : Poly ι m) : (reflectPoly p).totalDegree = p.totalDegree := by
  rw [totalDegree, reflectPoly, support_map_of_injective _ (starRingEnd ℂ).injective]
  rfl

theorem reflect_norm (p : Poly ι m) : norm₁ (reflectPoly p) = norm₁ p := by
  simp [norm₁, reflectPoly, support_map_of_injective _ (starRingEnd ℂ).injective, coeff_map]

theorem reflect_eval (p : Poly ι m) (g : (ι → ℂ) → Fin m → ℂ) (z : ι → ℂ) :
    onGraph (reflectPoly p) (star ∘ g ∘ star) z = star (onGraph p g (star z)) := by
  have hh : (starRingEnd ℂ) ∘ Sum.elim (star z) (g (star z)) =
      Sum.elim z (star (g (star z))) := by
    funext j
    cases j <;> simp
  have he := map_eval (starRingEnd ℂ) (Sum.elim (star z) (g (star z))) p
  rw [hh] at he
  exact he.symm

theorem Product.star_mem {z : ι → ℂ} (hz : z ∈ A.P l) : star z ∈ A.P l := by
  simpa only [Product.P, Set.mem_ofPred_eq, Pi.star_apply, norm_star] using hz

variable [DecidableEq ι]

private theorem star_update (z : ι → ℂ) (i : ι) (v : ℂ) :
    star (Function.update z i v) = Function.update (star z) i (star v) := by
  funext j
  by_cases h : j = i <;> simp [h]

variable [Fintype ι]

theorem Product.reflect_D (i : ι) (F : (ι → ℂ) → ℂ) (z : ι → ℂ)
    (hf : DifferentiableAt ℂ F (star z)) :
    A.D i (star ∘ F ∘ star) z = star (A.D i F (star z)) := by
  have hd := (coordinate_diff hf i).hasDerivAt.conj_conj.deriv
  simp only [Function.comp_def, starRingEnd_apply, Pi.star_apply, star_star] at hd
  simp only [Product.D, Function.comp_apply, star_update, hd, Pi.star_apply, star_mul']
  by_cases h : i ∈ A.euler <;> simp [h]

/-- The reflected chain has exactly the same format. -/
def Chain.reflect (G : Chain A l m B) : Chain A l m B where
  format_ge := G.format_ge
  dim_le := G.dim_le
  length_le := G.length_le
  enlarged := G.enlarged
  gap_le := G.gap_le
  val := star ∘ G.val ∘ star
  rule i h := reflectPoly (G.rule i h)
  holomorphic z hz := by
    simpa only [star_star] using (G.holomorphic _ (Product.star_mem hz)).star_star
  bounded z hz h := by
    simpa only [Function.comp_apply, Pi.star_apply, norm_star] using
      G.bounded _ (Product.star_mem hz) h
  degree_le i h := (reflect_degree _).le.trans (G.degree_le i h)
  norm_le i h := (reflect_norm _).le.trans (G.norm_le i h)
  ode z hz i h := by
    have ha := Product.star_mem hz
    change A.D i (star ∘ (fun t => G.val t h) ∘ star) z = _
    rw [Product.reflect_D _ _ _ (differentiableAt_pi.mp (G.holomorphic _ ha) h),
      G.ode _ ha, reflect_eval]

def Tests.reflect (T : Tests ι m d) : Tests ι m d where
  test j := reflectPoly (T.test j)
  degree_le j := (reflect_degree _).le.trans (T.degree_le j)

theorem Chain.reflect_system (G : Chain A l m B) (T : Tests ι m d) :
    G.reflect.system T.reflect = star ∘ G.system T ∘ star := by
  funext z j
  exact reflect_eval (T.test j) G.val z

end

end SharpLN.Annular
