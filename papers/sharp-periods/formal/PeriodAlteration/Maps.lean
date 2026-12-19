module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Divided differences of polynomial maps

The divided difference is itself polynomial in two endpoints.
On the diagonal it is the derivative.
-/

namespace SharpPeriods.Alteration

open Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Polynomial maps on finite-dimensional complex spaces

Auxiliary variables in implicit presentations are often pairs or
linear maps. The coordinate-free polynomial operations keep the
equations independent of the choice of basis on each such space.
-/

section Maps

abbrev Space (n : ℕ) := Fin n → ℂ

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

inductive PolyMap : (E → F) → Prop where
  | const (v : F) : PolyMap (fun _ => v)
  | linear (l : E →L[ℂ] F) : PolyMap (fun x => l x)
  | add {f g : E → F} : PolyMap f → PolyMap g → PolyMap (fun x => f x + g x)
  | weight (l : E →L[ℂ] ℂ) {f : E → F} : PolyMap f → PolyMap (fun x => l x • f x)

namespace PolyMap

variable {f g : E → F}

theorem analytic (hf : PolyMap f) (p : E) : AnalyticAt ℂ f p := by
  induction hf with
  | const _ => exact analyticAt_const
  | linear l => exact l.analyticAt _
  | add _ _ ha hb => exact ha.add hb
  | weight l _ ha => exact (l.analyticAt _).smul ha

theorem post (hf : PolyMap f) (l : F →L[ℂ] G) : PolyMap (fun x => l (f x)) := by
  induction hf with
  | const v => exact .const _
  | linear a => exact .linear (l.comp a)
  | add _ _ ha hb => simpa only [map_add] using ha.add hb
  | weight a _ ha => simpa only [map_smul] using weight a ha

theorem smul {a : E → ℂ} (ha : PolyMap a) (hf : PolyMap f) :
    PolyMap (fun x => a x • f x) := by
  induction ha with
  | const v => exact hf.post (v • ContinuousLinearMap.id ℂ F)
  | linear l => exact weight l hf
  | add _ _ ha hb => simpa only [add_smul] using ha.add hb
  | weight l _ hb => simpa only [smul_eq_mul,mul_smul] using weight l hb

theorem mul {a b : E → ℂ} (ha : PolyMap a) (hb : PolyMap b) : PolyMap (fun x => a x * b x) :=
  ha.smul hb

theorem neg (hf : PolyMap f) : PolyMap (fun x => -f x) := hf.post (-ContinuousLinearMap.id ℂ F)

theorem sub (hf : PolyMap f) (hg : PolyMap g) : PolyMap (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem comp {h : F → G} (hh : PolyMap h) (hf : PolyMap f) : PolyMap (fun x => h (f x)) := by
  induction hh with
  | const _ => exact .const _
  | linear l => exact hf.post l
  | add _ _ ha hb => exact ha.add hb
  | weight a _ hb => exact (hf.post a).smul hb

theorem pair {h : E → G} (hf : PolyMap f) (hh : PolyMap h) : PolyMap (fun x => (f x,h x)) := by
  simpa [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply] using
    (hf.post (ContinuousLinearMap.inl ℂ F G)).add (hh.post (ContinuousLinearMap.inr ℂ F G))

theorem fst : PolyMap (Prod.fst : E × F → E) := .linear (ContinuousLinearMap.fst ℂ E F)

theorem snd : PolyMap (Prod.snd : E × F → F) := .linear (ContinuousLinearMap.snd ℂ E F)

theorem identity : PolyMap (id : E → E) := .linear (ContinuousLinearMap.id ℂ E)

theorem sum {ι : Type*} (s : Finset ι) {a : ι → E → F} (h : ∀ i ∈ s, PolyMap (a i)) :
    PolyMap (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (E := E) (0 : F))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem apply [FiniteDimensional ℂ F] {l : E → F →L[ℂ] G} (hl : PolyMap l) (hf : PolyMap f) :
    PolyMap (fun x => l x (f x)) := by
  let b := Module.finBasis ℂ F
  have he : (fun x => l x (f x)) =
      fun x => ∑ i, (b.coord i) (f x) • l x (b i) := by
    funext x
    nth_rw 1 [← b.sum_repr (f x)]
    simp only [map_sum,map_smul,Module.Basis.coord_apply]
  rw [he]
  exact sum _ fun i _ => (hf.post (b.coord i).toContinuousLinearMap).smul
    (hl.post (ContinuousLinearMap.apply ℂ G (b i)))

theorem mv {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : PolyMap (fun x : Space n => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (const (E := Space n) a)
  | add _ _ ha hb => simpa only [map_add] using ha.add hb
  | mul_X _ j ha =>
    have hj : PolyMap (fun x : Space n => x j) := linear (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j)
    simpa only [map_mul,MvPolynomial.eval_X] using ha.mul hj

end PolyMap

end Maps

/-!
## Divided differences of polynomial maps
-/

section Difference

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

structure Divided (f : E → F) where
  D : E × E → E →L[ℂ] F
  poly : PolyMap D
  delta : ∀ x y, D (x,y) (x-y) = f x - f y
  diagonal : ∀ x, D (x,x) = fderiv ℂ f x

theorem PolyMap.divided {f : E → F} (hf : PolyMap f) : Nonempty (Divided f) := by
  induction hf with
  | const v => exact ⟨⟨fun _ => 0,.const _,by simp,by simp⟩⟩
  | linear l => exact ⟨⟨fun _ => l,.const _,by simp,by simp⟩⟩
  | add h k ih ik =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := ik
    refine ⟨⟨fun z => A.D z + B.D z, A.poly.add B.poly, ?_, ?_⟩⟩
    · intro x y
      simp only [add_apply,A.delta,B.delta]
      abel
    · intro x
      rw [A.diagonal,B.diagonal,fderiv_fun_add (h.analytic x).differentiableAt (k.analytic x).differentiableAt]
  | @weight l f h ih =>
    obtain ⟨A⟩ := ih
    let D (z : E × E) := l z.1 • A.D z + l.smulRight (f z.2)
    have hD : PolyMap D := ((PolyMap.fst.post l).smul A.poly).add
      ((h.comp PolyMap.snd).post (ContinuousLinearMap.smulRightL ℂ E F l))
    refine ⟨⟨D,hD,?_,?_⟩⟩
    · intro x y
      simp only [D,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,A.delta,
        l.map_sub,smul_sub,sub_smul]
      abel
    · intro x
      unfold D
      rw [A.diagonal,fderiv_fun_smul l.differentiableAt (h.analytic x).differentiableAt,l.fderiv]

end Difference

end
end SharpPeriods.Alteration
