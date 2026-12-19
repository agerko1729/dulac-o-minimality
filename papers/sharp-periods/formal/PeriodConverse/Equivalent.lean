module

public import PeriodConverse.Reduct
public import PeriodStokes.Description

@[expose] public section

/-!
# The regularized moments are themselves semialgebraic integrals
-/

namespace SharpPeriods.Converse

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Unpriced semialgebraic scalar operations
-/

section Scalar

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes MvPolynomial
open Stokes.Description

variable {n m : ℕ} {ι : Type*}

/-- A semialgebraic scalar function tested against a polynomial output. -/
def Scalar (f : RealSpace n → ℝ) :=
  ∀ ⦃m : ℕ⦄ ⦃u : RealSpace m → RealSpace n⦄ ⦃w : RealSpace m → ℝ⦄,
    Copy u → Poly w → Described (fun z => w z = f (u z))

namespace Scalar

variable {f g : RealSpace n → ℝ}

theorem poly (hf : Poly f) : Scalar f := fun _ _ _ hu hw => hw.eqv (hf.pre hu)

theorem const (a : ℝ) : Scalar (fun _ : RealSpace n => a) := poly (Poly.const a)

theorem coordinate (i : Fin n) : Scalar (fun x => x i) := poly (Poly.var i)

theorem described [Fintype ι] {f : ι → RealSpace n → ℝ} (hf : ∀ i, Scalar (f i))
    {P : RealSpace n → (ι → ℝ) → Prop}
    (hP : ∀ {m : ℕ} {u : RealSpace m → RealSpace n} {w : RealSpace m → ι → ℝ},
      Copy u → Tuple w → Described (fun z => P (u z) (w z))) :
    Described (fun z => P z (fun i => f i z)) := by
  have hh : Described (fun z => ∃ v, (∀ i, v i = f i z) ∧ P z v) :=
    Described.ex fun hu hw => (Described.all fun i => hf i hu (hw i)).both (hP hu hw)
  exact hh.of_iff fun z => ⟨fun ⟨_,he,hp⟩ => funext he ▸ hp,fun h => ⟨_,fun _ => rfl,h⟩⟩

theorem pre (hf : Scalar f) {u : RealSpace m → RealSpace n} (hu : Copy u) : Scalar (f ∘ u) :=
  fun _ _ _ hv hw => hf (hu.comp hv) hw

theorem unary (hf : Scalar f) (g : ℝ → ℝ)
    (hg : ∀ {m : ℕ} {u w : RealSpace m → ℝ}, Poly u → Poly w → Described (fun z => w z = g (u z))) :
    Scalar (fun x => g (f x)) := by
  intro m u w hu hw
  exact described (fun _ : Fin 1 => hf.pre hu) (P := fun z v => w z = g (v 0))
    (fun hp hv => hg (hv 0) (hw.pre hp))

theorem binary (hf : Scalar f) (hg : Scalar g) (r : ℝ → ℝ → ℝ)
    (hr : ∀ {m : ℕ} {u v : RealSpace m → ℝ}, Poly u → Poly v → Poly (fun z => r (u z) (v z))) :
    Scalar (fun x => r (f x) (g x)) := by
  intro m u w hu hw
  have hh : ∀ i : Fin 2, Scalar (![f ∘ u,g ∘ u] i) := by
    intro i
    fin_cases i
    · exact hf.pre hu
    · exact hg.pre hu
  exact described hh (P := fun z v => w z = r (v 0) (v 1))
    (fun hp hv => (hw.pre hp).eqv (hr (hv 0) (hv 1)))

theorem add (hf : Scalar f) (hg : Scalar g) : Scalar (fun x => f x + g x) := hf.binary hg (·+·) Poly.add

theorem mul (hf : Scalar f) (hg : Scalar g) : Scalar (fun x => f x * g x) := hf.binary hg (·*·) Poly.mul

theorem sq (hf : Scalar f) : Scalar (fun x => f x ^ 2) := by simpa only [pow_two] using hf.mul hf

theorem product [Fintype ι] {f : ι → RealSpace n → ℝ} (hf : ∀ i, Scalar (f i)) :
    Scalar (fun x => ∏ i, f i x) := by
  classical
  suffices ∀ s : Finset ι, Scalar (fun x => ∏ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (n := n) 1)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih

theorem eval_poly (p : RPoly m) {u : RealSpace n → RealSpace m} (hu : ∀ i, Scalar (fun z => u z i)) :
    Scalar (fun z => eval (u z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (const (n := n) c)
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | mul_X p i hp => simpa only [eval_mul,eval_X] using hp.mul (hu i)

end Scalar

end Scalar

/-!
## Square roots and quotients of semialgebraic functions
-/

section Root

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes MvPolynomial
open Stokes.Description

variable {n : ℕ} {f g : RealSpace n → ℝ}

theorem Scalar.sqrt (hf : Scalar f) : Scalar (fun z => Real.sqrt (f z)) := by
  apply hf.unary
  intro m u w hu hw
  have hp := (Poly.const 0).le hu
  have hw' := ((Poly.const 0).le hw).both ((hw.mul hw).eqv hu)
  refine ((hp.imp hw').both (hp.neg.imp (hw.eqv (Poly.const 0)))).of_iff (fun z => ?_)
  by_cases h : 0 ≤ u z
  · simp only [h,true_implies,not_true_eq_false,false_implies,and_true]
    constructor
    · rintro ⟨h₀,he⟩
      rw [← he,← pow_two,Real.sqrt_sq h₀]
    · intro he
      rw [he]
      exact ⟨Real.sqrt_nonneg _,by rw [← pow_two,Real.sq_sqrt h]⟩
  · simp only [h,false_implies,not_false_eq_true,true_implies,true_and,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]

theorem Scalar.inv (hf : Scalar f) : Scalar (fun z => (f z)⁻¹) := by
  apply hf.unary
  intro m u w hu hw
  have hz := hu.eqv (Poly.const 0)
  refine ((hz.imp (hw.eqv (Poly.const 0))).both (hz.neg.imp ((hw.mul hu).eqv (Poly.const 1)))).of_iff (fun z => ?_)
  by_cases h : u z = 0
  · simp [h]
  · simp only [h,false_implies,not_false_eq_true,true_implies,true_and]
    exact ⟨fun he => eq_inv_of_mul_eq_one_left he,fun he => by rw [he,inv_mul_cancel₀ h]⟩

theorem Scalar.div (hf : Scalar f) (hg : Scalar g) : Scalar (fun z => f z / g z) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem Scalar.reg (hf : Scalar f) (hg : Scalar g) : Scalar (fun z => Converse.reg (f z) (g z)) :=
  hg.div (hf.sq.add hg.sq).sqrt

theorem bary_poly {m : ℕ} {u : RealSpace m → RealSpace n} (hu : Tuple u) : Tuple (fun x => bary (u x)) := by
  intro i
  induction i using Fin.cases with
  | zero => simp only [bary,Fin.cons_zero]; exact (Poly.const 1).sub (Poly.sum hu)
  | succ i => simp only [bary,Fin.cons_succ]; exact hu i

theorem simplex_described {m : ℕ} {u : RealSpace m → RealSpace n} (hu : Tuple u) :
    Described (fun z => u z ∈ Cycles.simplex n) :=
  (Described.all fun i => (Poly.const 0).le (hu i)).both ((Poly.sum hu).le (Poly.const 1))

end Root

/-!
## The regularized moments are themselves semialgebraic integrals
-/

section Equivalent

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles Volumes MvPolynomial
open Stokes.Description

variable {n k q : ℕ} {L : Assignment} (p : Fin q → RPoly (k+n)) (H : RPoly q)

def kernel (t : RealSpace (k+1)) (x : RealSpace n) :=
  damp (t (Fin.last k)) x * eval (sample p (Fin.init t) (t (Fin.last k)) x) H

theorem kernel_semialgebraic : ∃ d, Signs (familyGraph (fun _ => simplex n) (kernel p H)) d := by
  let t : RealSpace ((k+1)+(n+1)) → RealSpace (k+1) := initial
  let y : RealSpace ((k+1)+(n+1)) → RealSpace (n+1) := suffix
  have ht : Copy t := Copy.left _ _
  have hy : Copy y := Copy.right _ _
  have hx := (Copy.init n).comp hy
  have hu := ((Copy.init k).comp ht).append hx
  have hd := Scalar.poly (Tuple.copy ht (Fin.last k))
  have hb := bary_poly (Tuple.copy hx)
  have hp (i : Fin q) := Scalar.eval_poly (p i) (fun j => Scalar.poly (Tuple.copy hu j))
  have hz : Scalar (fun z => kernel p H (t z) (Fin.init (y z))) :=
    (Scalar.product (fun i => hd.reg (Scalar.poly (hb i)).sqrt)).mul
      (Scalar.eval_poly H (fun i => hd.reg (hp i)))
  exact (simplex_described (Tuple.copy hx)).both (hz (Copy.refl _) (Tuple.copy hy (Fin.last n)))

theorem kernel_integrable (t : RealSpace (k+1)) : IntegrableOn (kernel p H t) (simplex n) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1 : RealSpace q)) (b := 1)).exists_bound_of_continuousOn
    (continuous_eval H).continuousOn
  have hm := (damp_measurable n (t (Fin.last k))).mul
    ((continuous_eval H).measurable.comp (sample_measurable p (Fin.init t) (t (Fin.last k))))
  apply (integrableOn_const (C := C) (compact_simplex n).measure_lt_top.ne).mono' hm.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖kernel p H t x‖ ≤ C
  rw [kernel,norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (damp_le _ _)).trans (hC _ (sample_mem p _ _ _))

theorem Integrals.primitive (h : Integrals L) : Primitive L := by
  intro k n q _ p H
  obtain ⟨d,hd⟩ := kernel_semialgebraic p H
  have hD := (h (k+1) n d _ _ hd).1
  have he : convergence (fun _ => simplex n) (kernel p H) = univ :=
    eq_univ_of_forall (kernel_integrable p H)
  rw [he] at hD
  exact hD.restrict_radius

theorem equivalent (L : Assignment) : Primitive L ↔ Integrals L := ⟨Primitive.integrals,Integrals.primitive⟩

end Equivalent

end
end SharpPeriods.Converse
