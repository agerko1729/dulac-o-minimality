module

public import PeriodIntrinsic.Family

@[expose] public section

/-!
# Independence of the local lifts and of the ambient global representative
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Stokes Forms Transport Chains

variable {a n m : ℕ} {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)} {Z : Set X}
    {ω ω' : Field n m} {η η' : Field n.pred m}

theorem functional_eq (h : Same (range f) ω ω') (h' : n ≠ 0 → Same (f '' Z) η η')
    {c : Chain X n} (hc : c ∈ supports (tame f n)) (hz : IsCycle Z n c) :
    functional f ω η c = functional f ω' η' c := by
  have ht : extend (fun σ => integrate (f.comp σ) ω) c =
      extend (fun σ => integrate (f.comp σ) ω') c := by
    refine supported_ext ?_ hc
    intro σ hσ
    rw [extend_atom,extend_atom]
    exact h.agrees.integral hσ (fun _ => mem_range_self _)
  have hb : extend (fun σ => integrate (f.comp σ) η) (fullBoundary X n c) =
      extend (fun σ => integrate (f.comp σ) η') (fullBoundary X n c) := by
    cases n with
    | zero => simp [fullBoundary]
    | succ n =>
      refine supported_ext ?_ (supports_inter (boundary_tame hc) hz)
      rintro σ ⟨hσ,hs⟩
      rw [extend_atom,extend_atom]
      exact (h' (by omega)).agrees.integral hσ (fun x => mem_image_of_mem _ (hs x))
  simp only [Chains.functional,Chains.pairing,LinearMap.sub_apply,LinearMap.comp_apply,ht,hb]

theorem evaluates_iff (h : Same (range f) ω ω') (h' : n ≠ 0 → Same (f '' Z) η η')
    (L : H Z n →ₗ[ℂ] ℂ) : Evaluates Z f ω η L ↔ Evaluates Z f ω' η' L :=
  ⟨fun he c hc hb v hv => (he c hc hb v hv).trans (functional_eq h h' hc hv.isCycle),
    fun he c hc hb v hv => (he c hc hb v hv).trans (functional_eq h h' hc hv.isCycle).symm⟩

theorem Sections.canonical (A : Sections a X) (hA : A.Semi) {t : RealSpace a} (ht : t ∈ A.used)
    {w : Field A.dimension A.ambient} {e : Field A.dimension.pred A.ambient}
    (hw : A.top.Realizes t (A.frame.map '' A.bundle.locus t) w)
    (he : A.dimension ≠ 0 → A.lower.Realizes t (A.frame.map '' boundaryOn A.bundle t) e)
    (L : H (relativePart A.bundle t) A.dimension →ₗ[ℂ] ℂ) :
    Evaluates (relativePart A.bundle t) (A.frame.fiber A.bundle t) w e L ↔ L = A.pairing.value t := by
  have h := A.equations t ht
  have h₁ : Same (range (A.frame.fiber A.bundle t)) w (fun y => A.upper (Fin.append t y)) := by
    rw [range_fiber,Sections.upper,Atlas.form_eq]
    exact hw.unique h.top.realizes h.top
  have h₂ (hn : A.dimension ≠ 0) : Same ((A.frame.fiber A.bundle t) '' relativePart A.bundle t)
      e (fun y => A.correction (Fin.append t y)) := by
    unfold relativePart
    rw [boundary_fiber,Sections.correction,Atlas.form_eq]
    exact (he hn).unique (h.lower hn).realizes (h.lower hn)
  rw [evaluates_iff h₁ h₂]
  exact ⟨fun hL => (A.existence hA ht).unique hL (A.evaluates hA ht),fun heq => heq.symm ▸ A.evaluates hA ht⟩

end SharpPeriods.Intrinsic
