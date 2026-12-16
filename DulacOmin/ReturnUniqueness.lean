module

public import DulacOmin.ReturnChain
public import Dulac.Flow.GermAlong

@[expose] public section

/-! # Injectivity before a first return and invariance of vertical lines -/

noncomputable section
open Set Dulac
namespace DulacOmin.Returns

variable {X : Plane → Plane} {H W : Set Plane} {γ : ℝ → Plane} {t : ℝ}

theorem Segment.no_repeat (h : Segment X H γ 0 t) (ha : ∀ p, AnalyticAt ℝ X p)
    (hw : γ 0 ∈ W) (hh : Disjoint H W) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ t) (he : γ u = γ v) : u = 0 ∧ v = t := by
  let Y := fun p : ℝ × Plane => -X p.2
  have hs (w : ℝ) (hw₁ : u ≤ w) (hw₂ : w ≤ t) (s : ℝ) (hs : s ∈ Icc 0 u) :
      GermFlow.Solution Y 0 (fun z => γ (w-z)) s := by
    have hi := h.deriv (w-s) ⟨sub_nonneg.mpr (hs.2.trans hw₁), (sub_le_self _ hs.1).trans hw₂⟩
    refine ⟨?_, ((ha _).comp analyticAt_snd).neg⟩
    simpa [Y, Function.comp_def] using hi.scomp s ((hasDerivAt_id' s).const_sub w)
  have h₀ := GermFlow.Solution.unique (hs u le_rfl (huv.le.trans hv)) (hs v huv.le hv)
    (by simpa using he) (right_mem_Icc.mpr hu)
  have hd : γ (v-u) = γ 0 := by simpa using h₀.symm
  have hn : ¬v-u < t := fun hl =>
    Set.disjoint_left.mp hh (h.inside (v-u) ⟨sub_pos.mpr huv,hl⟩) (hd.symm ▸ hw)
  constructor <;> linarith

theorem Segment.inj_open (h : Segment X H γ 0 t) (ha : ∀ p, AnalyticAt ℝ X p)
    (hw : γ 0 ∈ W) (hh : Disjoint H W) : InjOn γ (Ioo 0 t) := by
  intro u hu v hv he
  rcases lt_trichotomy u v with hlt | he' | hgt
  · exact (hu.1.ne' (h.no_repeat ha hw hh hu.1.le hlt hv.2.le he).1).elim
  · exact he'
  exact (hv.1.ne' (h.no_repeat ha hw hh hv.1.le hgt hu.2.le he.symm).1).elim

theorem Segment.inj_closed (h : Segment X H γ 0 t) (ha : ∀ p, AnalyticAt ℝ X p)
    (hw : γ 0 ∈ W) (hh : Disjoint H W) (hne : γ 0 ≠ γ t) : InjOn γ (Icc 0 t) := by
  have hi (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ t) (he : γ u = γ v) : False := by
    obtain ⟨rfl,rfl⟩ := h.no_repeat ha hw hh hu huv hv he
    exact hne he
  intro u hu v hv he
  rcases lt_trichotomy u v with hlt | he' | hgt
  · exact (hi u v hu.1 hlt hv.2 he).elim
  · exact he'
  exact (hi v u hv.1 hgt hu.2 he.symm).elim

/-- Duplicate the horizontal coordinate while keeping both original
coordinates as state variables. Uniqueness for the resulting autonomous
three-dimensional ODE forces the extra coordinate to be constant. -/
theorem Segment.line (h : Segment X H γ 0 t) (ha : ∀ p, AnalyticAt ℝ X p)
    {s : ℝ} (hs : s ∈ Icc 0 t) (hz : ∀ y, (X ((γ s).1, y)).1 = 0) :
    ∀ u ∈ Icc 0 t, (X (γ u)).1 = 0 := by
  let Y := fun w : ℝ × Plane × ℝ => (X w.2.1, (X (w.2.2,w.2.1.2)).1)
  have hY (w) : AnalyticAt ℝ Y w :=
    ((ha _).comp (analyticAt_fst.comp analyticAt_snd)).prod
      (analyticAt_fst.comp ((ha _).comp ((analyticAt_snd.comp analyticAt_snd).prod
        (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)))))
  let f := fun u => (γ u, (γ u).1)
  let g := fun u => (γ u, (γ s).1)
  have hf (u) (hu : u ∈ Icc 0 t) : GermFlow.Solution Y 0 f u := by
    have hd := h.deriv u hu
    have hh : HasDerivAt (fun v => (γ v).1) (X (γ u)).1 u := by
      simpa using hd.hasFDerivAt.fst.hasDerivAt
    exact ⟨hd.prodMk hh, hY _⟩
  have hg (u) (hu : u ∈ Icc 0 t) : GermFlow.Solution Y 0 g u := by
    refine ⟨?_, hY _⟩
    simpa [Y,g,hz] using (h.deriv u hu).prodMk (hasDerivAt_const u (γ s).1)
  have he (u) (hu : u ∈ Icc 0 t) : f u = g u := by
    rcases le_total s u with hl | hl
    · exact GermFlow.Solution.unique (fun v hv => hf v ⟨hs.1.trans hv.1,hv.2⟩)
        (fun v hv => hg v ⟨hs.1.trans hv.1,hv.2⟩) (show f s = g s from rfl) ⟨hl,hu.2⟩
    have hb {q : ℝ → Plane × ℝ} (hq : ∀ v ∈ Icc 0 t, GermFlow.Solution Y 0 q v)
        (v) (hv : v ∈ Icc (-s) 0) : GermFlow.Solution (-Y) 0 (fun u => q (-u)) v := by
      obtain ⟨hd,ha⟩ := hq (-v) ⟨neg_nonneg.mpr hv.2, (neg_le.mp hv.1).trans hs.2⟩
      exact ⟨by simpa [Function.comp_def] using hd.scomp v (hasDerivAt_id' v).neg, ha.neg⟩
    simpa using GermFlow.Solution.unique (hb hf) (hb hg) (by simp [f,g])
      (show -u ∈ Icc (-s) 0 from ⟨neg_le_neg hl, neg_nonpos.mpr hu.1⟩)
  intro u hu
  have hq : γ u = ((γ s).1, (γ u).2) := Prod.ext (congrArg Prod.snd (he u hu)) rfl
  rw [hq, hz]

end DulacOmin.Returns
