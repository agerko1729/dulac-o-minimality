module

public import PeriodAlteration.Center
public import PeriodAlteration.Monomial

@[expose] public section

/-!
# Adding a last coordinate to a normal-crossings chart
-/

namespace SharpPeriods.Alteration

open Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Local dominance

Every sufficiently small nonempty open set has image with
nonempty interior. This property preserves nonzero analytic
germs under substitution and is stable under composition.
-/

section Dominance

section Topology

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  {f : E → F} {g : F → G} {x : E}

def Full (f : E → F) (x : E) := ∀ U ∈ 𝓝 x, (interior (f '' U)).Nonempty

def Dominant (f : E → F) (x : E) := ∀ᶠ y in 𝓝 x, Full f y

theorem Dominant.full (h : Dominant f x) : Full f x := h.self_of_nhds

theorem Dominant.comp (hg : Dominant g (f x)) (hf : Dominant f x) (hc : ContinuousAt f x) :
    Dominant (fun t => g (f t)) x := by
  filter_upwards [hf,(hc.eventually hg).eventually_nhds] with y hy hq V hv
  obtain ⟨w,hw⟩ := hy _ (inter_mem hv hq)
  obtain ⟨z,⟨_,hz⟩,rfl⟩ := interior_subset hw
  refine (hz _ (isOpen_interior.mem_nhds hw)).mono (interior_mono ?_)
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,⟨ht,_⟩,rfl⟩ := interior_subset hu
  exact ⟨v,ht,rfl⟩

theorem Full.of_inverse {a : F → E} (ha : Tendsto a (𝓝 (f x)) (𝓝 x))
    (he : ∀ᶠ y in 𝓝 (f x), f (a y) = y) : Full f x := by
  intro U hu
  refine ⟨f x,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [ha hu,he] with y hy he
  exact ⟨a y,hy,he⟩

theorem Dominant.of_inverse {a : F → E} (ha : Continuous a) (hl : LeftInverse a f)
    (hr : RightInverse a f) : Dominant f x := by
  refine .of_forall fun z => Full.of_inverse (a := a) ?_ (.of_forall hr)
  simpa [hl z] using ha.tendsto (f z)

theorem Dominant.identity (x : E) : Dominant id x :=
  Dominant.of_inverse continuous_id (fun _ => rfl) (fun _ => rfl)

theorem Full.of_frequently (h : ∃ᶠ y in 𝓝 x, Full f y) : Full f x := by
  intro U hU
  obtain ⟨y,hy,hv⟩ := (h.and_eventually (show ∀ᶠ t in 𝓝 x, U ∈ 𝓝 t from eventually_eventually_nhds.mpr hU)).exists
  exact hy U hv

theorem Full.product {a : E → F} (ha : Full a x) (b : G) :
    Full (fun y : E × G => (a y.1,y.2)) (x,b) := by
  intro V hv
  obtain ⟨S,hS,T,hT,hsub⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨y,hy⟩ := ha S hS
  refine ⟨(y,b),mem_interior_iff_mem_nhds.mpr (mem_nhds_prod_iff.mpr
    ⟨a '' S,mem_interior_iff_mem_nhds.mp hy,T,hT,?_⟩)⟩
  rintro ⟨_,t⟩ ⟨⟨z,hz,rfl⟩,ht⟩
  exact ⟨(z,t),hsub ⟨hz,ht⟩,rfl⟩

theorem Dominant.product (hf : Dominant f x) (b : G) :
    Dominant (fun y : E × G => (f y.1,y.2)) (x,b) := by
  filter_upwards [continuousAt_fst.eventually hf] with y hy
  exact hy.product y.2

end Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {f : E → F}

omit [NormedSpace ℂ F] in
theorem Dominant.off {a : E → ℂ} (ha : AnalyticAt ℂ a x) (hn : ¬ Null a x)
    (h : ∀ᶠ y in 𝓝 x, a y ≠ 0 → Full f y) : Dominant f x := by
  filter_upwards [nonzero_near ha hn,h.eventually_nhds] with y hy hh
  exact Full.of_frequently (((not_eventually.mp hy).and_eventually hh).mono fun _ h => h.2 h.1)

omit [NormedSpace ℂ E] in
theorem Full.nonzero {a : F → ℂ} (hf : Full f x) (hc : ContinuousAt f x)
    (ha : AnalyticAt ℂ a (f x)) (hn : ¬ Null a (f x)) : ¬ Null (fun t => a (f t)) x := by
  intro h
  have hz := hc.eventually (nonzero_near ha hn)
  obtain ⟨y,hy⟩ := hf _ (inter_mem h hz)
  obtain ⟨v,⟨_,hv⟩,rfl⟩ := interior_subset hy
  apply hv
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hq
  obtain ⟨t,⟨ht,_⟩,rfl⟩ := hq
  exact ht

theorem Full.of_derivative [FiniteDimensional ℂ E] {a : E → E}
    (ha : AnalyticAt ℂ a x) (hi : Injective (fderiv ℂ a x)) : Full a x := by
  let _ := FiniteDimensional.complete ℂ E
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℂ a x).toLinearMap hi).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt a (e : E →L[ℂ] E) x := ha.hasStrictFDerivAt
  exact Full.of_inverse hd.localInverse_tendsto hd.eventually_right_inverse

end Dominance

/-!
## Following a convergent ultrafilter through changes of variables
-/

section Passage

variable {I : Type} {U : Ultrafilter I}
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

structure Passage (U : Ultrafilter I) (v : I → F) (y : F) (x : E) where
  π : E → F
  seq : I → E
  tends : Tendsto seq U (𝓝 x)
  agrees : ∀ᶠ i in (U : Filter I), π (seq i) = v i
  center : π x = y
  regular : Regular π x
  dom : Dominant π x

variable {v : I → F} {y : F} {x : E} {z : G}

namespace Passage

variable (A : Passage U v y x)

theorem continuous : Tendsto A.π (𝓝 x) (𝓝 y) := by
  simpa [A.center] using A.regular.analytic.continuousAt.tendsto

theorem pull {g : F → G} (hg : Regular g y) : Regular (fun t => g (A.π t)) x := by
  have hh : Regular g (A.π x) := by rwa [A.center]
  exact hh.comp A.regular

theorem nonzero {g : F → ℂ} (hg : Regular g y) (hn : ¬ Null g y) : ¬ Null (fun t => g (A.π t)) x :=
  A.dom.full.nonzero A.regular.analytic.continuousAt
    (by rw [A.center]; exact hg.analytic) (by rwa [A.center])

def comp (B : Passage U A.seq x z) : Passage U v y z where
  π t := A.π (B.π t)
  seq := B.seq
  tends := B.tends
  agrees := B.agrees.and A.agrees |>.mono fun _ h => (congrArg A.π h.1).trans h.2
  center := (congrArg A.π B.center).trans A.center
  regular := B.pull A.regular
  dom := (show Dominant A.π (B.π z) from by rw [B.center]; exact A.dom).comp B.dom B.regular.analytic.continuousAt

def identity (h : Tendsto v U (𝓝 y)) : Passage U v y y :=
  ⟨id,v,h,.of_forall fun _ => rfl,rfl,.identity _,.identity _⟩

def product {w : I → F × G} {t : G} (h : Tendsto w U (𝓝 (y,t)))
    (B : Passage U (fun i => (w i).1) y x) : Passage U w (y,t) (x,t) where
  π p := (B.π p.1,p.2)
  seq i := (B.seq i,(w i).2)
  tends := B.tends.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp h)
  agrees := B.agrees.mono fun _ h => Prod.ext h rfl
  center := Prod.ext B.center rfl
  regular := (B.regular.pre (f := Prod.fst) .fst).pair (PolyMap.snd.regular _)
  dom := B.dom.product t

def inverse (hv : Tendsto v U (𝓝 y)) {a : E → F} {b : F → E}
    (he : a x = y) (hl : LeftInverse b a) (hr : RightInverse b a)
    (hb : Continuous b) (ha : Regular a x) : Passage U v y x where
  π := a
  seq i := b (v i)
  tends := by simpa only [← he,hl x,Function.comp_def] using (hb.tendsto y).comp hv
  agrees := .of_forall fun i => hr (v i)
  center := he
  regular := ha
  dom := .of_inverse hb hl hr

end Passage

def Resolved (n : ℕ) (U : Ultrafilter I) (v : I → F) (y : F) (f : F → ℂ) : Prop :=
  ∃ A : Passage U v y (0 : Space n), Normal (fun t => f (A.π t))

variable {n : ℕ} {f g : F → ℂ}

theorem Passage.resolve (A : Passage U v y x)
    (h : Resolved n U A.seq x (fun t => f (A.π t))) : Resolved n U v y f := by
  obtain ⟨B,hB⟩ := h
  exact ⟨A.comp B,hB⟩

theorem Resolved.congr (h : Resolved n U v y f) (he : f =ᶠ[𝓝 y] g) : Resolved n U v y g := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hA.congr (A.continuous.eventually he)⟩

def Resolution (n : ℕ) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (v : I → Space n) (x : Space n), Tendsto v U (𝓝 x) →
    ∀ f : Space n → ℂ, Regular f x → ¬ Null f x → Resolved n U v x f

end Passage

/-!
## Adding a last coordinate to a normal-crossings chart
-/

section Product

abbrev Cyl (n : ℕ) := Space n × ℂ

def splitL (n : ℕ) : Space (n+1) →L[ℂ] Cyl n :=
  (ContinuousLinearMap.pi (fun i : Fin n => ContinuousLinearMap.proj i.castSucc)).prod
    (ContinuousLinearMap.proj (Fin.last n))

def joinL (n : ℕ) : Cyl n →L[ℂ] Space (n+1) :=
  ContinuousLinearMap.pi (Fin.snoc
    (fun i : Fin n => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (Space n) ℂ))
    (ContinuousLinearMap.snd ℂ (Space n) ℂ))

variable {n : ℕ}

@[simp] theorem join_cast (x : Cyl n) (i : Fin n) : joinL n x i.castSucc = x.1 i := by simp [joinL]

@[simp] theorem join_last (x : Cyl n) : joinL n x (Fin.last n) = x.2 := by simp [joinL]

@[simp] theorem split_join (x : Cyl n) : splitL n (joinL n x) = x := by
  apply Prod.ext
  · ext i; exact join_cast x i
  · exact join_last x

@[simp] theorem join_split (x : Space (n+1)) : joinL n (splitL n x) = x := by
  ext i
  cases i using Fin.lastCases with
  | last => exact join_last _
  | cast i => exact join_cast _ i

theorem mon_snoc (e : Exp n) (d : ℕ) (x : Space (n+1)) :
    mon (Fin.snoc e d) x = mon e (splitL n x).1 * (splitL n x).2^d := by
  unfold mon
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rfl

variable {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {b : ℂ}

def stackAt (n : ℕ) (b : ℂ) (x : Space (n+1)) : Cyl n := splitL n x + (0,b)

def Passage.stack (h : Tendsto v U (𝓝 (0,b))) : Passage U v (0,b) (0 : Space (n+1)) :=
  Passage.inverse h (a := stackAt n b) (b := fun z => joinL n (z - (0,b)))
    (by simp [stackAt]) (fun _ => by simp [stackAt]) (fun _ => by simp [stackAt])
    ((joinL n).continuous.comp (continuous_id.sub continuous_const))
    (((PolyMap.linear (splitL n)).add (.const _)).regular _)

theorem resolved_product (h : Tendsto v U (𝓝 (0,b))) {g : Space n → ℂ} {f : Cyl n → ℂ}
    (hg : Normal g) (hf : Regular f (0,b)) (hn : f (0,b) ≠ 0) (d : ℕ) :
    Resolved (n+1) U v (0,b) (fun z => g z.1 * z.2^d * f z) := by
  let A := Passage.stack h
  have h₁ : Normal (fun z => g (A.π z).1) := by
    obtain ⟨e,u,hu,he,hh⟩ := hg
    have hreg : Regular (fun z => u (A.π z).1) 0 :=
      A.pull (hu.pre (f := Prod.fst) .fst)
    refine ⟨Fin.snoc e 0,_,hreg,by simpa [A.center] using he,?_⟩
    filter_upwards [(continuous_fst.continuousAt.tendsto.comp A.continuous).eventually hh] with t ht
    change g (A.π t).1 = mon e (A.π t).1 * u (A.π t).1 at ht
    rw [ht,mon_snoc,pow_zero,mul_one]
    change mon e ((splitL n t).1+0) * _ = _
    rw [add_zero]
  have h₂ : Normal (fun z => (A.π z).2^d) := by
    by_cases hb : b = 0
    · apply (Normal.monomial (Fin.snoc 0 d)).congr
      refine .of_forall fun t => ?_
      change mon _ t = ((splitL n t).2+b)^d
      rw [mon_snoc,mon_zero,one_mul,hb,add_zero]
    · exact Normal.unit ((A.regular.post PolyMap.snd).pow d) (by simpa [A.center] using pow_ne_zero d hb)
  have h₃ : Normal (fun z => f (A.π z)) := Normal.unit (A.pull hf) (by simpa [A.center] using hn)
  exact ⟨A,(h₁.mul h₂).mul h₃⟩

end Product

end
end SharpPeriods.Alteration
