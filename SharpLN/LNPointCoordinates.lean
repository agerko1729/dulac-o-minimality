module

public import SharpLN.GraphMargins

@[expose] public section

/-!
# Deleting point coordinates in a cell

Reset point coordinates to zero. The real domain then pulls
back to an open set, and the complex reset is analytic.
-/

namespace SharpLN.LN

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n c k : ℕ} {C : Cell n}

def Fiber.live (F : Fiber n) : Bool :=
  match F with
  | .point => false
  | _ => true

def Cell.live : {n : ℕ} → Cell n → Fin n → Bool
  | _,.nil => Fin.elim0
  | _,.snoc C F => Fin.snoc C.live F.live

namespace Cell

def reset {α : Type*} [Zero α] (C : Cell n) (z : Fin n → α) : Fin n → α :=
  fun i => if C.live i then z i else 0

theorem reset_analytic (C : Cell n) (z : Space n) : AnalyticAt ℂ C.reset z := by
  apply AnalyticAt.pi
  intro i
  unfold reset
  split
  · exact (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).analyticAt _
  · exact analyticAt_const

theorem reset_lift (C : Cell n) (x : RealSpace n) : C.reset (liftReal x) = liftReal (C.reset x) := by
  funext i
  cases h : C.live i <;> simp [reset,liftReal,h]

theorem reset_init {α : Type*} [Zero α] (C : Cell n) (F : Fiber n) (z : Fin (n+1) → α) :
    Fin.init ((C.snoc F).reset z) = C.reset (Fin.init z) := by
  funext i
  simp [Fin.init,reset,live]

theorem reset_last {α : Type*} [Zero α] (C : Cell n) (F : Fiber n) (z : Fin (n+1) → α) :
    (C.snoc F).reset z (Fin.last n) = if F.live then z (Fin.last n) else 0 := by
  simp [reset,live]

theorem reset_mem {z : Space n} (hz : z ∈ C.domain) : C.reset z = z := by
  induction C with
  | nil => exact Subsingleton.elim _ _
  | snoc C F ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [reset_last]
      cases F with
      | point => exact hz.2.symm
      | disc _ | punctured _ | annulus _ _ => rfl
    exact congrFun ((reset_init C F z).trans (ih hz.1)) j

private theorem fiber_open {α : Type*} {l : Filter α} {F : Fiber n}
    (hb : F.budget C c k) {x : Space n} (hx : x ∈ C.domain) {f : α → Space n}
    (hf : Tendsto f l (𝓝[C.domain] x)) {t : ℝ} {g : α → ℝ} (hg : Tendsto g l (𝓝 t))
    (hm : F.contains x t ∧ F.positive t) :
    ∀ᶠ a in l, F.contains (f a) (↑(if F.live then g a else 0) : ℂ) ∧
      F.positive (if F.live then g a else 0) := by
  have hw := ((Complex.continuous_ofReal.tendsto t).comp hg).norm
  cases F with
  | point => exact Eventually.of_forall fun _ => ⟨by simp [Fiber.contains,Fiber.live],trivial⟩
  | disc r =>
    filter_upwards [hw.eventually_lt_const hm.1] with a ha
    exact ⟨ha,trivial⟩
  | punctured r =>
    have hr := ((FunctionBudget.continuousOn hb x hx).tendsto.comp hf).norm
    filter_upwards [hw.eventually_lt hr hm.1.2,hg.eventually_const_lt hm.2] with a ha hp
    exact ⟨⟨Complex.ofReal_ne_zero.mpr hp.ne',ha⟩,hp⟩
  | annulus u r =>
    obtain ⟨_,_,hu,hr,_⟩ := hb
    have hu' := ((hu.continuousOn x hx).tendsto.comp hf).norm
    have hr' := ((hr.continuousOn x hx).tendsto.comp hf).norm
    filter_upwards [hu'.eventually_lt hw hm.1.1,hw.eventually_lt hr' hm.1.2,
      hg.eventually_const_lt hm.2] with a ha hb hp
    exact ⟨⟨ha,hb⟩,hp⟩

theorem reset_real_eventually (hb : C.budget k) {x : RealSpace n} (hx : x ∈ C.realDomain) :
    ∀ᶠ y in 𝓝 x, C.reset y ∈ C.realDomain := by
  induction C generalizing k with
  | nil => exact Eventually.of_forall fun _ => mem_univ _
  | @snoc n C F ih =>
    obtain ⟨_,_,_,hc,hf,_⟩ := hb
    have hi : Continuous (Fin.init : RealSpace (n+1) → RealSpace n) :=
      continuous_pi fun j => continuous_apply j.castSucc
    have ho := (hi.tendsto x).eventually (ih hc hx.1)
    have hxr := real_mem_domain C hx.1
    have hu : Continuous (fun y : RealSpace (n+1) => C.reset (liftReal (Fin.init y))) :=
      (continuous_iff_continuousAt.mpr fun z => (C.reset_analytic z).continuousAt).comp
        ((continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)).comp hi)
    have ht : Tendsto (fun y : RealSpace (n+1) => liftReal (C.reset (Fin.init y)))
        (𝓝 x) (𝓝[C.domain] (liftReal (Fin.init x))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,ho.mono fun _ h => real_mem_domain C h⟩
      have h := hu.tendsto x
      rw [reset_mem hxr] at h
      simpa only [reset_lift] using h
    have hv := fiber_open hf hxr ht ((continuous_apply (Fin.last n)).tendsto x) hx.2
    filter_upwards [ho,hv] with y hy hz
    simp only [realDomain,mem_ofPred_eq,reset_init,reset_last]
    exact ⟨hy,hz⟩

end Cell

end

end SharpLN.LN
