module

public import PeriodGeometry.RealSystem

@[expose] public section

/-!
# Weak differentiation of algebra-valued numerators

Polynomial rings carry no function-space norm here. Test
a varying numerator against every varying linear functional
differentiable on fixed inputs. This makes the product
rule available without imposing a topology on the ring.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Set Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type} [CommRing A] [Algebra ℂ A]

def dot (f : E → ℂ) (x v : E) := fderiv ℝ f x v

def Varies (x v : E) (P : E → A) (d : A) : Prop :=
  ∀ μ : E → A →ₗ[ℂ] ℂ, (∀ p, DifferentiableAt ℝ (fun y => μ y p) x) →
    DifferentiableAt ℝ (fun y => μ y (P y)) x ∧
      dot (fun y => μ y (P y)) x v = μ x d + dot (fun y => μ y (P x)) x v

namespace Varies

variable {x v : E} {P Q : E → A} {a b : A}

theorem constant (x v : E) (c : A) : Varies x v (fun _ => c) 0 :=
  fun _ h => ⟨h c,by simp⟩

theorem add (h : Varies x v P a) (g : Varies x v Q b) : Varies x v (fun y => P y+Q y) (a+b) := by
  intro μ hm
  obtain ⟨hp, he⟩ := h μ hm
  obtain ⟨hq, hg⟩ := g μ hm
  simp only [map_add]
  refine ⟨hp.add hq, ?_⟩
  unfold dot at *
  rw [fderiv_fun_add hp hq, fderiv_fun_add (hm _) (hm _)]
  simp only [_root_.add_apply,he,hg]
  abel

theorem scale (x v : E) (c : A) {g : E → ℂ} (h : DifferentiableAt ℝ g x) :
    Varies x v (fun y => g y • c) (dot g x v • c) := by
  intro μ hm
  simp only [map_smul,smul_eq_mul]
  refine ⟨h.mul (hm c),?_⟩
  unfold dot
  rw [fderiv_fun_mul h (hm c), fderiv_const_mul (hm c)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

def multiply (c : A) : A →ₗ[ℂ] A where
  toFun d := d*c
  map_add' _ _ := add_mul ..
  map_smul' t d := smul_mul_assoc t d c

theorem mul (h : Varies x v P a) (g : Varies x v Q b) :
    Varies x v (fun y => P y*Q y) (a*Q x+b*P x) := by
  intro μ hm
  let ν := fun y => (μ y).comp (multiply (Q y))
  have hg (c : A) : DifferentiableAt ℝ (fun y => ν y c) x ∧
      dot (fun y => ν y c) x v = μ x (b*c) + dot (fun y => μ y (c*Q x)) x v := by
    have hh := g (fun y => (μ y).comp (multiply c)) (fun d => hm (d*c))
    change DifferentiableAt ℝ (fun y => μ y (Q y*c)) x ∧
      dot (fun y => μ y (Q y*c)) x v = μ x (b*c) + dot (fun y => μ y (Q x*c)) x v at hh
    simp only [mul_comm (Q _) c] at hh
    exact hh
  obtain ⟨hp,he⟩ := h ν (fun c => (hg c).1)
  refine ⟨hp,?_⟩
  rw [(hg _).2] at he
  rw [map_add,add_assoc]
  exact he

theorem sum {ι : Type} (s : Finset ι) {P : ι → E → A} {d : ι → A}
    (h : ∀ i ∈ s, Varies x v (P i) (d i)) :
    Varies x v (fun y => ∑ i ∈ s, P i y) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using constant x v (0 : A)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

end Varies

end SharpPeriods.Roots
