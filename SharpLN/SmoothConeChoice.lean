module

public import SharpLN.SmoothChoice
public import SharpLN.SmoothGerms

@[expose] public section

/-!
# Choosing points in a narrow cone

A semialgebraic condition feasible frequently as the
positive parameter tends to zero is feasible eventually.
The selection uses one extra coordinate for the parameter.
-/

namespace SharpLN.SmoothSA

open Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m : ℕ} {S : Set (Space m)} {x u : Space m} {ε : ℝ}

def NearRay (S : Set (Space m)) (x u : Space m) (ε : ℝ) (t : ℝ) (z : Space m) :=
  0 < t ∧ z ∈ S ∧ ∀ i, |z i - (x i + t*u i)| < ε*t

theorem nearRay_sa {σ : Type} (hS : SA (· ∈ S)) {t : (σ → ℝ) → ℝ} {z : (σ → ℝ) → Space m}
    (ht : Expr t) (hz : Exprs z) : SA (fun y => NearRay S x u ε (t y) (z y)) := by
  refine ht.pos.and ((hS.subst hz).and (SA.all fun i => ?_))
  have he := ((Expr.const ε).mul ht).leAbs ((hz i).sub ((Expr.const (x i)).add (ht.mul (Expr.const (u i)))))
  simpa using he.not

theorem NearRay.dist_lt {t : ℝ} {z : Space m} (h : NearRay S x u ε t z) (he : 0 < ε) :
    dist z (x+t • u) < ε*t := by
  refine (dist_pi_lt_iff (mul_pos he h.1)).mpr fun i => ?_
  simpa [Real.dist_eq] using h.2.2 i

theorem ray_choice (hq : QE) (hS : SA (· ∈ S)) (he : 0 < ε)
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ y, NearRay S x u ε t y) :
    ∃ (g : ℝ → Space m) (T : Set (Space (m+1))), SA (· ∈ T) ∧
      (∀ w ∈ T, Fin.init w = g (w (Fin.last m))) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Fin.snoc (g t) t ∈ T ∧ NearRay S x u ε t (g t) := by
  let p := fun z : Fin 1 ⊕ Fin m → ℝ => NearRay S x u ε (left z 0) (right z)
  have hp : SA p := nearRay_sa hS (exprs_left 0) exprs_right
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y, NearRay S x u ε t y :=
    (hq _ _ p hp).right_germ h
  have hb (w : Space 1) : ∃ K : Set (Space m), IsCompact K ∧ ∀ y, p (Sum.elim w y) → y ∈ K := by
    refine ⟨Metric.closedBall (x+w 0 • u) (ε*w 0), isCompact_closedBall _ _, fun y hy => ?_⟩
    exact (NearRay.dist_lt hy he).le
  obtain ⟨g,hg,hg'⟩ := bounded_choice hq hp hb
  let f := fun t => g (fun _ => t)
  let T := {w : Space (m+1) | (∃ y, NearRay S x u ε (w (Fin.last m)) y) ∧ f (w (Fin.last m)) = Fin.init w}
  let b : Space (m+1) → Fin 1 ⊕ Fin m → ℝ := fun w => Sum.elim (fun _ => w (Fin.last m)) (Fin.init w)
  have h' : Exprs b := by
    rintro (i | i)
    · exact Expr.var (Fin.last m)
    · exact Expr.var i.castSucc
  refine ⟨f,T,hg'.subst h', fun _ hz => hz.2.symm,?_⟩
  filter_upwards [ht] with t ht'
  exact ⟨by simpa [T] using ht', hg (fun _ => t) ht'⟩

end
end SharpLN.SmoothSA
