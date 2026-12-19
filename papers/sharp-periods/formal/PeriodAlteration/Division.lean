module

public import PeriodAlteration.Implicit

@[expose] public section

/-!
# Coordinate division and differentiation in algebraic germs
-/

namespace SharpPeriods.Alteration

open Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Inversion of a nonsingular linear system
-/

section Inverse

variable {E F W Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {x : E}

theorem D_vertical {f : E × F → W} {a : E} {b : F} (h : AnalyticAt ℂ f (a,b)) (v : F) :
    D f (a,b) (0,v) = D (fun t => f (a,t)) b v := by
  have ha := h.differentiableAt.hasFDerivAt.comp b
    ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))
  exact congrArg (fun l : F →L[ℂ] W => l v) ha.fderiv.symm

theorem Regular.linear (l : E →L[ℂ] F) (x : E) : Regular l x := (PolyMap.linear l).regular x

theorem Regular.const (v : F) (x : E) : Regular (fun _ => v) x := (PolyMap.const v).regular x

theorem Regular.identity (x : E) : Regular id x := PolyMap.identity.regular x

theorem Regular.clm {f : E → F} (h : Regular f x) (l : F →L[ℂ] W) :
    Regular (fun t => l (f t)) x := h.post (.linear l)

theorem Regular.neg {f : E → F} (h : Regular f x) : Regular (fun t => -f t) x :=
  h.clm (-ContinuousLinearMap.id ℂ F)

theorem Regular.clmComp [FiniteDimensional ℂ F] [FiniteDimensional ℂ W]
    {a : E → W →L[ℂ] Z} {b : E → F →L[ℂ] W} (ha : Regular a x) (hb : Regular b x) :
    Regular (fun t => (a t).comp (b t)) x := (ha.clm (ContinuousLinearMap.compL ℂ F W Z)).apply hb

theorem Regular.clmPair {a : E → F →L[ℂ] W} {b : E → F →L[ℂ] Z}
    (ha : Regular a x) (hb : Regular b x) :
    Regular (fun t => (a t).prod (b t)) x := (ha.pair hb).clm (ContinuousLinearMap.prodL ℂ).toContinuousLinearMap

theorem invert_near [FiniteDimensional ℂ W] (A : W →L[ℂ] W) (hA : A.IsInvertible) :
    ∃ B : (W →L[ℂ] W) → (W →L[ℂ] W), Regular B A ∧
      ∀ᶠ t in 𝓝 A, (B t).comp t = ContinuousLinearMap.id ℂ W := by
  let I := ContinuousLinearMap.id ℂ W
  let f : (W →L[ℂ] W) × (W →L[ℂ] W) → (W →L[ℂ] W) := fun t => t.2.comp t.1 - I
  let C := A.inverse
  have hf : Regular f (A,C) :=
    ((PolyMap.snd.regular _).clmComp (PolyMap.fst.regular _)).sub (.const I _)
  have hc : f (A,C) = 0 := sub_eq_zero.mpr hA.inverse_comp_self
  have hi : Nonsingular f (A,C) := by
    intro v hv
    rw [D_vertical hf.analytic] at hv
    let P : (W →L[ℂ] W) →L[ℂ] (W →L[ℂ] W) := ContinuousLinearMap.precomp W A
    change fderiv ℂ (fun z => P z - I) C v = 0 at hv
    rw [fderiv_sub_const,P.fderiv] at hv
    ext w
    obtain ⟨e,he⟩ := hA
    have hz := congrArg (fun z : W →L[ℂ] W => z (e.symm w)) hv
    change v (A (e.symm w)) = 0 at hz
    simpa [← he] using hz
  obtain ⟨B,hB,_,h⟩ := hf.solve hc hi
  exact ⟨B,hB,h.mono fun _ h => sub_eq_zero.mp h⟩

theorem Regular.leftInverse [FiniteDimensional ℂ W] {A : E → W →L[ℂ] W}
    (ha : Regular A x) (hi : (A x).IsInvertible) :
    ∃ B : E → W →L[ℂ] W, Regular B x ∧ ∀ᶠ t in 𝓝 x, (B t).comp (A t) = ContinuousLinearMap.id ℂ W := by
  obtain ⟨B,hB,he⟩ := invert_near _ hi
  exact ⟨fun t => B (A t),hB.comp ha,ha.analytic.continuousAt.eventually he⟩

end Inverse

/-!
## Divided differences of implicit algebraic germs

Apply the polynomial divided differences to the defining equations
at two points of the branch. Their vertical linear part is invertible
near the diagonal. Solving this linear system gives the difference
of the auxiliary variables without division by a coordinate.
-/

section Slopes

variable {E F W : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {x : E} {f : E → F}

theorem Presentation.branch [FiniteDimensional ℂ W] (A : Presentation x f W) :
    Regular A.y x :=
  .of_presentation { A with o := Prod.snd, out := .snd, value := .of_forall fun _ => rfl }

theorem solve_block (p : E × W →L[ℂ] W) (B : W →L[ℂ] W)
    (h : B.comp (p.comp (ContinuousLinearMap.inr ℂ E W)) = ContinuousLinearMap.id ℂ W)
    {u : E} {v : W} (hz : p (u,v) = 0) :
    -B (p (u,0)) = v := by
  have he : B (p (0,v)) = v := congrArg (fun a : W →L[ℂ] W => a v) h
  have hh : p (u,0) + p (0,v) = 0 := by rw [← map_add]; simpa using hz
  rw [← he,← map_neg,neg_eq_of_add_eq_zero_right hh]

theorem Regular.slopes [FiniteDimensional ℂ E] (hf : Regular f x) :
    ∃ Q : E × E → E →L[ℂ] F, Regular Q (x,x) ∧
      ∀ᶠ z : E × E in 𝓝 (x,x), Q z (z.1-z.2) = f z.1 - f z.2 := by
  cases hf with
  | @of_presentation W _ _ _ A =>
    obtain ⟨P⟩ := A.eqns.divided
    obtain ⟨O⟩ := A.out.divided
    let u t := (t,A.y t)
    have hu : Regular u x := A.branch.graph
    let U (z : E × E) := (u z.1,u z.2)
    have hU : Regular U (x,x) := (hu.pre .fst).pair (hu.pre .snd)
    let p z := P.D (U z)
    let o z := O.D (U z)
    have hp : Regular p (x,x) := hU.post P.poly
    have ho : Regular o (x,x) := hU.post O.poly
    let l := ContinuousLinearMap.inl ℂ E W
    let r := ContinuousLinearMap.inr ℂ E W
    let q z := (p z).comp r
    have hq : Regular q (x,x) := hp.clmComp (.const r _)
    have hi : (q (x,x)).IsInvertible := by
      change ((P.D (u x,u x)).comp r).IsInvertible
      rw [P.diagonal]
      exact A.regular.invertible
    obtain ⟨B,hB,hinv⟩ := hq.leftInverse hi
    let s z := -((B z).comp ((p z).comp l))
    let Q z := (o z).comp ((ContinuousLinearMap.id ℂ E).prod (s z))
    have hs : Regular s (x,x) := (hB.clmComp (hp.clmComp (.const l _))).neg
    refine ⟨Q,ho.clmComp ((Regular.const _ _).clmPair hs),?_⟩
    filter_upwards [hinv,continuousAt_fst.eventually (A.zero.and A.value),
      continuousAt_snd.eventually (A.zero.and A.value)] with z hz ha hb
    have h₁ : p z (z.1-z.2,A.y z.1-A.y z.2) = 0 := by
      change P.D _ (u z.1 - u z.2) = _
      rw [show U z = (u z.1,u z.2) from rfl,P.delta,ha.1,hb.1,sub_self]
    have h₂ : s z (z.1-z.2) = A.y z.1-A.y z.2 := solve_block (p z) (B z) hz h₁
    change o z (z.1-z.2,s z (z.1-z.2)) = _
    rw [h₂]
    change O.D (u z.1,u z.2) (u z.1 - u z.2) = _
    rw [O.delta,ha.2,hb.2]

end Slopes

/-!
## Coordinate division and differentiation in algebraic germs
-/

section Division

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {x : E} {f : E → F}

theorem Regular.extract [FiniteDimensional ℂ E] (hf : Regular f x) {h : E → E}
    (hh : Regular h x) (he : h x = x) {a : E → ℂ} {v : E}
    (hv : ∀ y, y - h y = a y • v) :
    ∃ g : E → F, Regular g x ∧ ∀ᶠ y in 𝓝 x, f y = f (h y) + a y • g y := by
  obtain ⟨Q,hQ,hδ⟩ := hf.slopes
  let u y := (y,h y)
  have hu : Regular u x := hh.graph
  have hx : u x = (x,x) := by simp [u,he]
  rw [← hx] at hQ hδ
  have hb := (hQ.comp hu).clm (ContinuousLinearMap.apply ℂ F v)
  refine ⟨fun y => Q (u y) v,hb,?_⟩
  filter_upwards [hu.analytic.continuousAt.eventually hδ] with y hy
  change Q (u y) (y-h y) = f y - f (h y) at hy
  rw [hv,map_smul] at hy
  exact sub_eq_iff_eq_add'.mp hy.symm

theorem diagonal_derivative {Q : E × E → E →L[ℂ] F}
    (hQ : AnalyticAt ℂ Q (x,x)) (hd : ∀ᶠ z : E × E in 𝓝 (x,x), Q z (z.1-z.2) = f z.1 - f z.2) :
    fderiv ℂ f x = Q (x,x) := by
  let g (t : E) := (t,x)
  have hg : AnalyticAt ℂ g x := analyticAt_id.prod analyticAt_const
  have ha := (hQ.comp (f := g) hg).differentiableAt
  have he : (fun t => f t - f x) =ᶠ[𝓝 x] fun t => Q (g t) (t-x) :=
    (hg.continuousAt.eventually hd).mono fun _ h => h.symm
  have hh := ha.hasFDerivAt.clm_apply ((hasFDerivAt_id x).sub_const x)
  change HasFDerivAt (fun t => Q (g t) (t-x)) _ x at hh
  have hf := (hh.congr_of_eventuallyEq he).fderiv
  rw [fderiv_sub_const] at hf
  ext v
  rw [hf]
  simp [g]

theorem Regular.fderiv [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (hf : Regular f x) :
    Regular (fderiv ℂ f) x := by
  let _ := FiniteDimensional.complete ℂ F
  obtain ⟨Q,hQ,hd⟩ := hf.slopes
  let u : E → E × E := fun y => (y,y)
  have hu : PolyMap u := PolyMap.identity.pair .identity
  apply (hQ.pre (f := u) (x := x) hu).congr
  filter_upwards [(hu.analytic x).continuousAt.eventually hQ.analytic.eventually_analyticAt,
    (hu.analytic x).continuousAt.eventually hd.eventually_nhds] with t ht ha
  exact (diagonal_derivative ht ha).symm

theorem Regular.direction [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (hf : Regular f x) (v : E) : Regular (fun y => D f y v) x :=
  hf.fderiv.clm (ContinuousLinearMap.apply ℂ F v)

theorem Regular.pow {h : E → ℂ} (hh : Regular h x) (n : ℕ) : Regular (fun t => h t ^ n) x := by
  induction n with
  | zero => simpa using Regular.const (1 : ℂ) x
  | succ n ih => simpa only [pow_succ] using ih.mul hh

theorem Regular.sum {ι : Type*} (s : Finset ι) {h : ι → E → F}
    (hh : ∀ i ∈ s, Regular (h i) x) : Regular (fun t => ∑ i ∈ s, h i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Regular.const (0 : F) x
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

theorem Regular.prod {ι : Type*} (s : Finset ι) {h : ι → E → ℂ}
    (hh : ∀ i ∈ s, Regular (h i) x) : Regular (fun t => ∏ i ∈ s, h i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Regular.const (1 : ℂ) x
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).mul (ih fun j hj => hh j (Finset.mem_insert_of_mem hj))

end Division

end
end SharpPeriods.Alteration
