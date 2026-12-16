module

public import DulacOmin.EndpointsEvent

@[expose] public section

/-!
# Analytic holonomy along a compact segment

The holonomy is the unique nearby hit with time near the specified
positive time and section coordinate near the specified outlet.
The reverse holonomy is its analytic local inverse when both
sections are transverse. A branch does not exclude other hits at
times far from the given one.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge
namespace DulacOmin.Transport

def AtTime (X : Plane → Plane) (p q : Plane) (t : ℝ) : Prop :=
  0 < t ∧ ∃ γ : ℝ → Plane, γ 0 = p ∧ γ t = q ∧ ∀ s ∈ Icc 0 t, SolutionAt X γ s

variable {T : Set Atom} {X : Plane → Plane} {p q : Plane} {i j : ℝ → Plane} {r t s : ℝ}

theorem AtTime.reverse (h : AtTime X p q t) : AtTime (-X) q p t := by
  obtain ⟨ht,γ,h₀,h₁,hd⟩ := h
  refine ⟨ht,fun s => γ (t-s),by simpa,by simpa,fun s hs => ?_⟩
  obtain ⟨he,ha⟩ := hd (t-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  exact ⟨by simpa [Function.comp_def] using he.scomp s ((hasDerivAt_id' s).const_sub t),ha.neg⟩

structure Holonomy (X : Plane → Plane) (i j : ℝ → Plane) (r t s : ℝ) where
  branch : ℝ → Plane
  base : branch r = (t,s)
  analytic : AnalyticAt ℝ branch r
  passage : ∀ᶠ u in 𝓝 r, AtTime X (i u) (j (branch u).2) (branch u).1
  unique : ∀ᶠ w in 𝓝 (r,t,s), AtTime X (i w.1) (j w.2.2) w.2.1 → branch w.1 = w.2

theorem analytic_holonomy (h : AtTime X (i r) (j s) t) (hi : AnalyticAt ℝ i r)
    (hj : AnalyticAt ℝ j s) (htr : det (X (j s)) (deriv j s) ≠ 0) :
    Nonempty (Holonomy X i j r t s) := by
  obtain ⟨ht,γ,h₀,h₁,hd⟩ := h
  obtain ⟨A⟩ := analytic_window (T := ∅) ht.le hd
  let F := fun w : Plane => A.flow (i w.1,w.2)
  have hU : i r ∈ A.U := h₀ ▸ A.base
  have hI : t ∈ Icc 0 A.b := ⟨ht.le,A.more.le⟩
  have hf : AnalyticAt ℝ F (r,t) :=
    (A.analytic (i r,t) ⟨hU,hI⟩).comp_of_eq ((hi.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  have he : F (r,t) = j s := by
    change A.flow (i r,t) = j s
    rw [← h₀,← A.agree A.base hd A.more.le (right_mem_Icc.mpr ht.le)]
    exact h₁
  have hv : HasDerivAt (fun z => F (r,z)) (X (j s)) t := by
    rw [← he]
    exact (A.run _ hU _ hI).1
  obtain ⟨g,hg,ha,hp,hu⟩ := transverse_event hf hj he hv htr
  have hin : ∀ᶠ u in 𝓝 r, i u ∈ A.U := hi.continuousAt (A.isOpen.mem_nhds hU)
  have htime : ∀ᶠ u in 𝓝 r, (g u).1 ∈ Ioo 0 A.b :=
    ha.continuousAt.fst (show Ioo 0 A.b ∈ 𝓝 (g r).1 by rw [hg]; exact Ioo_mem_nhds ht A.more)
  refine ⟨⟨g,hg,ha,?_,?_⟩⟩
  · filter_upwards [hp,hin,htime] with u he hi ht
    exact ⟨ht.1,fun z => A.flow (i u,z),A.start _ hi,he,fun z hz =>
      A.run _ hi _ ⟨hz.1,hz.2.trans ht.2.le⟩⟩
  have hnear : ∀ᶠ w in 𝓝 (r,t,s), i w.1 ∈ A.U ∧ w.2.1 < A.b :=
    ((show Tendsto Prod.fst (𝓝 (r,t,s)) (𝓝 r) from continuousAt_fst.tendsto).eventually hin).and
      ((show Tendsto (fun w : ℝ × Plane => w.2.1) (𝓝 (r,t,s)) (𝓝 t) from
        continuousAt_snd.fst.tendsto).eventually (eventually_lt_nhds A.more))
  filter_upwards [hu,hnear] with w hw hn h
  apply hw.mp
  obtain ⟨ht,δ,h₀,h₁,hd⟩ := h
  have hD := A.agree (h₀.symm ▸ hn.1) hd hn.2.le (right_mem_Icc.mpr ht.le)
  rw [h₀,h₁] at hD
  exact hD.symm

variable (B : Holonomy X i j r t s)

def Holonomy.coord (u : ℝ) : ℝ := (B.branch u).2

theorem Holonomy.definable :
    ∃ U, IsOpen U ∧ r ∈ U ∧ DefMap T U B.coord ∧
      ∀ u ∈ U, AtTime X (i u) (j (B.coord u)) (B.branch u).1 := by
  obtain ⟨U,ho,hr,hd,hc,hs⟩ := small_open (T := T) (B.passage.and B.analytic.eventually_analyticAt)
  obtain ⟨V,_,hV,_,hg⟩ := compact_analytic_graph (T := T) hc (fun _ hu => (hs hu).2)
  exact ⟨U,ho,hr,(DefMap.restrict hg hd (subset_closure.trans hV)).snd,
    fun _ hu => (hs (subset_closure hu)).1⟩

theorem Holonomy.left (C : Holonomy (-X) j i s t r) : ∀ᶠ u in 𝓝 r, C.coord (B.coord u) = u := by
  let f := fun u => (B.coord u,(B.branch u).1,u)
  have hf : ContinuousAt f r := B.analytic.continuousAt.snd.prodMk
    (B.analytic.continuousAt.fst.prodMk continuousAt_id)
  have he : f r = (s,t,r) := by simp [f,Holonomy.coord,B.base]
  filter_upwards [B.passage,hf.tendsto.eventually (he.symm ▸ C.unique)] with u hu hc
  exact congrArg Prod.snd (hc hu.reverse)

theorem Holonomy.right (C : Holonomy (-X) j i s t r) : ∀ᶠ v in 𝓝 s, B.coord (C.coord v) = v := by
  let f := fun v => (C.coord v,(C.branch v).1,v)
  have hf : ContinuousAt f s := C.analytic.continuousAt.snd.prodMk
    (C.analytic.continuousAt.fst.prodMk continuousAt_id)
  have he : f s = (r,t,s) := by simp [f,Holonomy.coord,C.base]
  filter_upwards [C.passage,hf.tendsto.eventually (he.symm ▸ B.unique)] with v hv hb
  have rev := hv.reverse
  rw [neg_neg] at rev
  exact congrArg Prod.snd (hb rev)

theorem holonomy_equivalence (h : AtTime X (i r) (j s) t) (hi : AnalyticAt ℝ i r)
    (hj : AnalyticAt ℝ j s) (htr : det (X (j s)) (deriv j s) ≠ 0)
    (htr' : det (X (i r)) (deriv i r) ≠ 0) :
    ∃ B : Holonomy X i j r t s, ∃ C : Holonomy (-X) j i s t r,
      (∀ᶠ u in 𝓝 r, C.coord (B.coord u) = u) ∧ (∀ᶠ v in 𝓝 s, B.coord (C.coord v) = v) := by
  have ht : det ((-X) (i r)) (deriv i r) ≠ 0 := by
    have he : det ((-X) (i r)) (deriv i r) = -det (X (i r)) (deriv i r) := by simp [det]; ring
    rw [he]
    exact neg_ne_zero.mpr htr'
  obtain ⟨B⟩ := analytic_holonomy h hi hj htr
  obtain ⟨C⟩ := analytic_holonomy h.reverse hj hi ht
  exact ⟨B,C,B.left C,B.right C⟩

end DulacOmin.Transport
