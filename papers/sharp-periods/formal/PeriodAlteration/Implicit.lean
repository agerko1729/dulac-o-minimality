module

public import PeriodAlteration.Maps

@[expose] public section

/-!
# Implicit solution inside the algebraic germs
-/

namespace SharpPeriods.Alteration

open Set Filter Function
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

/-!
## Germs given by nonsingular polynomial equations

An auxiliary variable is selected by a square system whose
vertical derivative has zero kernel. The analytic selection
and the polynomial output are needed only near the center.
-/

section Implicit

variable {E F G W : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

def D (f : E → F) (x v : E) := fderiv ℂ f x v

theorem D_comp {f : E → F} {g : F → G} {x : E}
    (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) (v : E) :
    D (fun y => g (f y)) x v = D g (f x) (D f x v) := by
  change (fderiv ℂ (g ∘ f) x) v = _
  rw [fderiv_comp x hg.differentiableAt hf.differentiableAt]
  rfl

theorem D_pair {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (v : E) :
    D (fun y => (f y,g y)) x v = (D f x v,D g x v) := by
  unfold D
  rw [hf.differentiableAt.fderiv_prodMk hg.differentiableAt]
  rfl

@[simp] theorem D_linear (l : E →L[ℂ] F) (x v : E) : D l x v = l v := by simp [D]
@[simp] theorem D_zero (f : E → F) (x : E) : D f x 0 = 0 := map_zero _
@[simp] theorem D_id (x v : E) : D id x v = v := by simp [D]
@[simp] theorem D_fst (x v : E × F) : D Prod.fst x v = v.1 := D_linear (ContinuousLinearMap.fst ℂ E F) x v
@[simp] theorem D_snd (x v : E × F) : D Prod.snd x v = v.2 := D_linear (ContinuousLinearMap.snd ℂ E F) x v

def Nonsingular (p : E × F → F) (x : E × F) : Prop :=
  ∀ v, D p x (0,v) = 0 → v = 0

theorem Nonsingular.invertible [FiniteDimensional ℂ F] {p : E × F → F} {x : E × F}
    (h : Nonsingular p x) :
    ((fderiv ℂ p x).comp (ContinuousLinearMap.inr ℂ E F)).IsInvertible := by
  let A := (fderiv ℂ p x).comp (ContinuousLinearMap.inr ℂ E F)
  have hi : Injective A := by
    intro v w he
    apply sub_eq_zero.mp
    apply h
    change A (v-w) = 0
    rw [map_sub,he,sub_self]
  let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

theorem implicit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {p : E × F → F} {x : E} {y : F}
    (hp : AnalyticAt ℂ p (x,y)) (hz : p (x,y) = 0) (hn : Nonsingular p (x,y)) :
    ∃ w : E → F, AnalyticAt ℂ w x ∧ w x = y ∧ ∀ᶠ t in 𝓝 x, p (t,w t) = 0 := by
  let _ := FiniteDimensional.complete ℂ E
  let _ := FiniteDimensional.complete ℂ F
  have hf : ContDiffAt ℂ ω p (x,y) := hp.contDiffAt
  have ho : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hf.implicitFunction ho hn.invertible,
    (hf.contDiffAt_implicitFunction ho hn.invertible).analyticAt,
    hf.implicitFunction_apply_self ho hn.invertible,?_⟩
  simpa only [hz] using hf.eventually_apply_implicitFunction ho hn.invertible

structure Presentation (x : E) (f : E → F) (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  p : E × W → W
  o : E × W → F
  y : E → W
  eqns : PolyMap p
  out : PolyMap o
  analytic : AnalyticAt ℂ y x
  zero : ∀ᶠ t in 𝓝 x, p (t,y t) = 0
  value : ∀ᶠ t in 𝓝 x, o (t,y t) = f t
  regular : Nonsingular p (x,y x)

inductive Regular (f : E → F) (x : E) : Prop where
  | of_presentation {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : Presentation x f W) : Regular f x

variable {x : E} {f g : E → F}

theorem Regular.analytic (h : Regular f x) : AnalyticAt ℂ f x := by
  cases h with
  | of_presentation A => exact ((A.out.analytic _).comp (analyticAt_id.prod A.analytic)).congr A.value

theorem Regular.congr (hf : Regular f x) (he : f =ᶠ[𝓝 x] g) : Regular g x := by
  cases hf with
  | of_presentation A =>
    exact .of_presentation {A with value := A.value.and he |>.mono fun _ h => h.1.trans h.2}

theorem PolyMap.regular (hf : PolyMap f) (x : E) : Regular f x :=
  .of_presentation (W := ℂ)
    { p := Prod.snd, o := fun a => f a.1, y := fun _ => 0
      eqns := .snd, out := hf.comp .fst, analytic := analyticAt_const
      zero := .of_forall fun _ => rfl, value := .of_forall fun _ => rfl
      regular := by intro v hv; simpa using hv }

theorem Regular.post (hf : Regular f x) {a : F → G} (ha : PolyMap a) :
    Regular (fun y => a (f y)) x := by
  cases hf with
  | of_presentation A =>
    exact .of_presentation
      { A with o := fun z => a (A.o z), out := ha.comp A.out
               value := A.value.mono fun _ h => congrArg a h }

end Implicit

/-!
## Composition of implicit presentations
-/

section Composition

variable {E F G W Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {x : E} {f : E → F} {g : F → G}

def Presentation.pre (A : Presentation (f x) g W) (hf : PolyMap f) :
    Presentation x (fun t => g (f t)) W := by
  let u : E × W → F × W := fun t => (f t.1,t.2)
  have hu : PolyMap u := (hf.comp .fst).pair .snd
  refine { p := fun z => A.p (u z), o := fun z => A.o (u z), y := fun t => A.y (f t)
           eqns := A.eqns.comp hu, out := A.out.comp hu, analytic := A.analytic.comp (hf.analytic _)
           zero := (hf.analytic x).continuousAt.eventually A.zero
           value := (hf.analytic x).continuousAt.eventually A.value
           regular := ?_ }
  intro w hw
  have hv : D u (x,A.y (f x)) (0,w) = (0,w) := by
    unfold u
    rw [D_pair ((hf.comp .fst).analytic _) (PolyMap.snd.analytic _),
      D_comp (hf.analytic _) (PolyMap.fst.analytic _)]
    simp
  rw [D_comp (A.eqns.analytic _) (hu.analytic _),hv] at hw
  exact A.regular w hw

theorem Regular.pre (hg : Regular g (f x)) (hf : PolyMap f) :
    Regular (fun t => g (f t)) x := by
  cases hg with
  | of_presentation A => exact .of_presentation (A.pre hf)

def left (E W Z : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    E × (W × Z) →L[ℂ] E × W :=
  (ContinuousLinearMap.fst ℂ E (W × Z)).prod
    ((ContinuousLinearMap.fst ℂ W Z).comp (ContinuousLinearMap.snd ℂ E (W × Z)))

def rebracket (E W Z : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    E × (W × Z) →L[ℂ] (E × W) × Z :=
  (left E W Z).prod ((ContinuousLinearMap.snd ℂ W Z).comp (ContinuousLinearMap.snd ℂ E (W × Z)))

def Presentation.stack (A : Presentation x f W) {h : E × W → G}
    (B : Presentation (x,A.y x) h Z) :
    Presentation x (fun t => h (t,A.y t)) (W × Z) := by
  let a := left E W Z
  let b := rebracket E W Z
  let u t := (t,A.y t)
  have hu : AnalyticAt ℂ u x := analyticAt_id.prod A.analytic
  have ha := A.eqns.comp (.linear a)
  have hb := B.eqns.comp (.linear b)
  refine { p := fun z => (A.p (a z), B.p (b z)), o := fun z => B.o (b z)
           y := fun t => (A.y t,B.y (u t))
           eqns := ha.pair hb, out := B.out.comp (.linear b)
           analytic := A.analytic.prod (B.analytic.comp (f := u) (x := x) hu)
           zero := ?_, value := hu.continuousAt.eventually B.value, regular := ?_ }
  · filter_upwards [A.zero,hu.continuousAt.eventually B.zero] with t ht hq
    exact Prod.ext ht hq
  · rintro ⟨w,z⟩ hz
    rw [D_pair (ha.analytic _) (hb.analytic _),
      D_comp (A.eqns.analytic _) (a.analyticAt _),
      D_comp (B.eqns.analytic _) (b.analyticAt _),D_linear,D_linear] at hz
    have hw : w = 0 := A.regular _ (congrArg Prod.fst hz)
    subst w
    have hq : z = 0 := B.regular _ (congrArg Prod.snd hz)
    simp [hq]

namespace Regular

theorem comp (hg : Regular g (f x)) (hf : Regular f x) : Regular (fun t => g (f t)) x := by
  cases hf with
  | of_presentation A =>
    have he : A.o (x,A.y x) = f x := A.value.self_of_nhds
    rw [← he] at hg
    cases hg with
    | of_presentation B =>
      exact (of_presentation (A.stack (B.pre A.out))).congr
        (A.value.mono fun _ h => congrArg g h)

theorem graph (hf : Regular f x) : Regular (fun t => (t,f t)) x := by
  cases hf with
  | of_presentation A =>
    exact .of_presentation
      { A with o := fun z => (z.1,A.o z), out := PolyMap.fst.pair A.out
               value := A.value.mono fun _ h => Prod.ext rfl h }

theorem pair (hf : Regular f x) {h : E → G} (hh : Regular h x) :
    Regular (fun t => (f t,h t)) x := by
  have ha : Regular (fun z : E × F => h z.1) (x,f x) := hh.pre .fst
  have hb := ha.graph.comp (f := fun t => (t,f t)) (x := x) hf.graph
  exact hb.post ((PolyMap.snd.comp .fst).pair .snd)

theorem add (hf : Regular f x) {h : E → F} (hh : Regular h x) :
    Regular (fun t => f t + h t) x := (hf.pair hh).post (PolyMap.fst.add .snd)

theorem sub (hf : Regular f x) {h : E → F} (hh : Regular h x) :
    Regular (fun t => f t - h t) x := (hf.pair hh).post (PolyMap.fst.sub .snd)

theorem smul {a : E → ℂ} (ha : Regular a x) (hf : Regular f x) :
    Regular (fun t => a t • f t) x := (ha.pair hf).post (PolyMap.fst.smul .snd)

theorem mul {a b : E → ℂ} (ha : Regular a x) (hb : Regular b x) :
    Regular (fun t => a t * b t) x := ha.smul hb

theorem apply [FiniteDimensional ℂ F] {l : E → F →L[ℂ] G} (hl : Regular l x) (hf : Regular f x) :
    Regular (fun t => l t (f t)) x := (hl.pair hf).post (PolyMap.fst.apply .snd)

end Regular

end Composition

/-!
## Implicit solution inside the algebraic germs
-/

section Solve

variable {E F W : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem Presentation.linearization {x : E} {f : E → F} (A : Presentation x f W) (v : E) :
    D A.p (x,A.y x) (v,D A.y x v) = 0 ∧ D A.o (x,A.y x) (v,D A.y x v) = D f x v := by
  let u t := (t,A.y t)
  have hu : AnalyticAt ℂ u x := analyticAt_id.prod A.analytic
  have hv : D u x v = (v,D A.y x v) := by
    rw [show u = fun t => (id t,A.y t) from rfl,D_pair analyticAt_id A.analytic,D_id]
  have hp : (fun t => A.p (u t)) =ᶠ[𝓝 x] fun _ => 0 := A.zero
  have ho : (fun t => A.o (u t)) =ᶠ[𝓝 x] f := A.value
  constructor
  · change D A.p (u x) _ = _
    rw [← hv,← D_comp (A.eqns.analytic _) hu]
    unfold D
    rw [hp.fderiv_eq]
    simp
  · change D A.o (u x) _ = _
    rw [← hv,← D_comp (A.out.analytic _) hu]
    unfold D
    rw [ho.fderiv_eq]

theorem Nonsingular.unique {p : E × F → F} {x : E × F} (h : Nonsingular p x)
    {v : E} {a b : F} (he : D p x (v,a) = D p x (v,b)) : a = b := by
  apply sub_eq_zero.mp
  apply h
  rw [show ((0 : E),a-b) = (v,a)-(v,b) by simp,D,map_sub]
  exact sub_eq_zero.mpr he

theorem Regular.solve [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E × F → F} {x : E} {y : F}
    (hf : Regular f (x,y)) (hz : f (x,y) = 0) (hn : Nonsingular f (x,y)) :
    ∃ g : E → F, Regular g x ∧ g x = y ∧ ∀ᶠ t in 𝓝 x, f (t,g t) = 0 := by
  obtain ⟨g,hg,he,ho⟩ := implicit hf.analytic hz hn
  refine ⟨g,?_,he,ho⟩
  subst y
  cases hf with
  | @of_presentation W _ _ _ A =>
    let b := rebracket E F W
    let u t := (t,g t)
    have hu : AnalyticAt ℂ u x := analyticAt_id.prod hg
    have hp := A.out.pair A.eqns
    refine .of_presentation (W := F × W)
      { p := fun z => (A.o (b z),A.p (b z)), o := fun z => z.2.1
        y := fun t => (g t,A.y (u t))
        eqns := hp.comp (.linear b), out := PolyMap.fst.comp .snd
        analytic := hg.prod (A.analytic.comp (f := u) (x := x) hu)
        zero := ?_, value := .of_forall fun _ => rfl, regular := ?_ }
    · filter_upwards [hu.continuousAt.eventually A.value,hu.continuousAt.eventually A.zero,ho] with t ht ha hb
      exact Prod.ext (ht.trans hb) ha
    · rintro ⟨v,w⟩ hv
      rw [D_comp (hp.analytic _) (b.analyticAt _),D_linear,
        D_pair (A.out.analytic _) (A.eqns.analytic _)] at hv
      have h₁ : D A.p (u x,A.y (u x)) ((0,v),w) = 0 := congrArg Prod.snd hv
      have h₂ : D A.o (u x,A.y (u x)) ((0,v),w) = 0 := congrArg Prod.fst hv
      obtain ⟨h₃,h₄⟩ := A.linearization (0,v)
      have hw : w = D A.y (u x) (0,v) := A.regular.unique (h₁.trans h₃.symm)
      rw [hw] at h₂
      have hv' : v = 0 := hn v (h₄.symm.trans h₂)
      subst v
      have hw' : w = 0 := A.regular w h₁
      simp [hw']

end Solve

end
end SharpPeriods.Alteration
