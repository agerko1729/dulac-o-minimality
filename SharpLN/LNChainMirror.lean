module

public import SharpLN.LNCellMirror
import SharpLN.AnnularSlice
import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# Conjugating the entries of an LN chain over a real cell

Both the argument and the value are conjugated.
The LN equations then use coefficientwise conjugation,
with the original weight of the chain.
-/

namespace SharpLN.LN.Chain

open MvPolynomial SharpLN.Polynomial

set_option autoImplicit false

noncomputable section

variable {n m k : ℕ} {C : Cell n}

def mirrorRule (p : MvPolynomial (Fin m) ℂ) := MvPolynomial.map (starRingEnd ℂ) p

private theorem mirror_degree (p : MvPolynomial (Fin m) ℂ) :
    (mirrorRule p).totalDegree = p.totalDegree := by
  rw [totalDegree,mirrorRule,support_map_of_injective _ (starRingEnd ℂ).injective]
  rfl

private theorem mirror_norm (p : MvPolynomial (Fin m) ℂ) : norm₁ (mirrorRule p) = norm₁ p := by
  simp [norm₁,mirrorRule,support_map_of_injective _ (starRingEnd ℂ).injective,coeff_map]

private theorem mirror_deriv {f : Space n → ℂ} {z : Space n}
    (h : AnalyticAt ℂ f (star z)) (j : Fin n) :
    deriv (fun t => star (f (star (Function.update z j t)))) (z j) =
      star (deriv (fun t => f (Function.update (star z) j t)) (star z j)) := by
  have hd := (Annular.coordinate_diff h.differentiableAt j).hasDerivAt.conj_conj.deriv
  simpa only [Function.comp_def,starRingEnd_apply,Pi.star_apply,star_star,star_update] using hd

variable (G : Chain C m) (hb : C.budget k) (hr : C.real)

def mirror : Chain C m where
  value := star ∘ G.value ∘ star
  rule i j := mirrorRule (G.rule i j)
  supBound := G.supBound
  sup_nonneg := G.sup_nonneg
  bounded z hz i := by
    simpa only [Function.comp_apply,Pi.star_apply,norm_star] using G.bounded _ (Cell.star_mem hb hr hz) i
  analytic z hz i := analytic_mirror (G.analytic _ (Cell.star_mem hb hr hz) i)
  eqn z hz i j := by
    have hs := Cell.star_mem hb hr hz
    have he := congrArg star (G.eqn _ hs i j)
    have hp : star (eval (G.value (star z)) (G.rule i j)) =
        eval (star (G.value (star z))) (mirrorRule (G.rule i j)) :=
      map_eval (starRingEnd ℂ) (G.value (star z)) (G.rule i j)
    rw [hp,star_mul',Cell.star_frame hb hr z,Pi.star_apply,star_star,
      ← mirror_deriv (G.analytic _ hs i) j] at he
    exact he

theorem mirror_weight : (G.mirror hb hr).weight = G.weight := by
  simp only [weight,mirror,mirror_degree,mirror_norm]

end

end SharpLN.LN.Chain
