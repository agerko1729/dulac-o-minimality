module

public import DulacOmin.FamiliesLocal
public import DulacOmin.EndpointsShorten
public import DulacOmin.EndpointsRegular
public import DulacOmin.ReturnCycles

@[expose] public section

/-!
# Detecting convergence to a moving equilibrium

In an open set, convergence of a regular orbit to an equilibrium is a
first-order property of positive-time reachability. Over any prescribed
duration, the backward flow from points sufficiently close to the
equilibrium stays away from the initial regular point. This gives arbitrarily
long forward trajectories, which agree on overlaps by uniqueness.

The analytic flow and uniqueness results used through `EndpointsWindow`
come from Alex Gerko's
[Dulac.GermFlow](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Flow/GermAlong.lean).
-/

noncomputable section

open Set Filter Topology Dulac Dulac.Surface Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin.Transport

namespace DulacOmin.Cone

/-- A regular solution exists in the region for all forward times and tends to `o`. -/
def Converges (X : Plane → Plane) (G : Set Plane) (x o : Plane) : Prop :=
  ∃ γ : ℝ → Plane, γ 0 = x ∧
    (∀ t, 0 ≤ t → HasDerivAt γ (X (γ t)) t ∧ γ t ∈ regular X G) ∧ Tendsto γ atTop (𝓝 o)

/-- The test quantifies over phase points only. -/
def TailTest (X : Plane → Plane) (G : Set Plane) (x o : Plane) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y, Runs X (regular X G) x y ∧
    ∀ z, Runs X (regular X G) y z → dist z o < ε

variable {X : Plane → Plane} {G : Set Plane} {x y o : Plane}

private theorem as_arc (ha : AnalyticOnNhd ℝ X G) {γ : ℝ → Plane} {t : ℝ}
    (ht : 0 < t) (h₀ : γ 0 = x) (h₁ : γ t = y)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt γ (X (γ s)) s ∧ γ s ∈ regular X G) :
    Arc X x y t γ :=
  ⟨ht, h₀, h₁, fun s hs => ⟨(hd s hs).1, ha _ (hd s hs).2.1⟩⟩

theorem Converges.test (h : Converges X G x o) (ha : AnalyticOnNhd ℝ X G) :
    TailTest X G x o := by
  obtain ⟨γ, h₀, hd, hlim⟩ := h
  intro ε hε
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hlim ε hε)
  let a := max 1 b
  have hpos : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨γ a, ⟨a, γ, hpos, h₀, rfl, fun s hs => hd s hs.1⟩, ?_⟩
  rintro z ⟨t, η, ht, h₁, h₂, he⟩
  have hg := as_arc ha (add_pos hpos ht) h₀ rfl (fun s hs => hd s hs.1)
  rw [(as_arc ha ht h₁ h₂ he).endpoint (hg.cut hpos.le ht le_rfl)]
  exact hb _ ((le_max_right _ _).trans (le_add_of_nonneg_right ht.le))

/-- Openness rules out an empty set of strictly later points. -/
private theorem successor (ha : AnalyticOnNhd ℝ X G) (ho : IsOpen G) (hx : x ∈ regular X G) :
    ∃ z, Runs X (regular X G) x z := by
  obtain ⟨A⟩ := window_at_point (T := ∅) (ha x hx.1)
  have hw : regular X G ∈ 𝓝 x :=
    Filter.inter_mem (ho.mem_nhds hx.1) ((ha x hx.1).continuousAt.eventually_ne hx.2)
  let γ := fun t => A.flow (x,t)
  have h₀ : γ 0 = x := A.start _ A.base
  have hc : ContinuousAt γ 0 := (A.run x A.base _ (left_mem_Icc.mpr A.more.le)).1.continuousAt
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (hc (h₀.symm ▸ hw))
  let t := min (d/2) A.b
  refine ⟨γ t, t, γ, lt_min (half_pos hd) A.more, h₀, rfl, fun s hs => ?_⟩
  refine ⟨(A.run _ A.base s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).1, hsub ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] using
    (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hd)

/-- The reverse flow of the stationary solution excludes any prescribed
upper bound on the duration of all solutions from `x`. -/
private theorem TailTest.long (h : TailTest X G x o) (ha : AnalyticOnNhd ℝ X G)
    (ho : IsOpen G) (hm : o ∈ G) (hz : X o = 0) (b : ℝ) :
    ∃ t, b < t ∧ ∃ z γ, Arc X x z t γ ∧ MapsTo γ (Icc 0 t) (regular X G) := by
  obtain ⟨_, hr, _⟩ := h 1 zero_lt_one
  have hx : o ≠ x := fun he => hr.start.2 (he ▸ hz)
  let a := max 1 b
  have hpos : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  have hstat : Arc (-X) o o a (fun _ => o) :=
    ⟨hpos, rfl, rfl, fun s _ => ⟨by simpa [hz] using hasDerivAt_const s o, (ha o hm).neg⟩⟩
  obtain ⟨A⟩ := analytic_window (T := ∅) hpos.le hstat.run
  have he : ∀ᶠ z in 𝓝 o, ∀ s ∈ Icc 0 a, A.flow (z,s) ≠ x :=
    A.near_arc hstat (U := {x}ᶜ) isClosed_singleton.isOpen_compl (by rintro _ ⟨s, _, rfl⟩; exact hx)
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (A.isOpen.mem_nhds A.base) he)
  obtain ⟨y, hy, hnear⟩ := h ε hε
  obtain ⟨z, hrun⟩ := successor ha ho hy.stop
  obtain ⟨hu, haway⟩ := hs (hnear z hrun)
  obtain ⟨t, γ, ht, h₀, h₁, hd⟩ := hy.trans hrun
  have hg := as_arc ha ht h₀ h₁ hd
  refine ⟨t, (le_max_right 1 b).trans_lt ?_, z, γ, hg, fun _ hs => (hd _ hs).2⟩
  by_contra! hle
  have eq := (A.arc hpos hu).agree hg.reverse ht.le hle le_rfl
  exact haway _ ⟨ht.le, hle⟩ (eq.trans hg.reverse.finish)

/-- Arbitrarily long solutions starting at one point glue by uniqueness.
Use the same representative on both sides of zero. -/
private theorem glue_forward
    (h : ∀ b : ℝ, ∃ t, b < t ∧ ∃ z γ, Arc X x z t γ ∧ MapsTo γ (Icc 0 t) (regular X G)) :
    ∃ γ : ℝ → Plane, γ 0 = x ∧ ∀ t, 0 ≤ t → HasDerivAt γ (X (γ t)) t ∧ γ t ∈ regular X G := by
  choose a ha z η hr hm using h
  let γ := fun t => η (max 1 t) t
  have he (b t : ℝ) (ht : t ∈ Icc 0 (a b)) : γ t = η b t :=
    (hr (max 1 t)).agree (hr b) ht.1 ((le_max_right 1 t).trans (ha _).le) ht.2
  refine ⟨γ, (hr (max 1 0)).start, fun t ht => ?_⟩
  let b := max 1 t
  have hlt : t < a b := (le_max_right 1 t).trans_lt (ha b)
  have he' : γ =ᶠ[𝓝 t] η b := by
    rcases ht.eq_or_lt with rfl | ht
    · filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)] with s hs
      simp only [γ, b, max_eq_left hs.le, max_eq_left zero_le_one]
    filter_upwards [Ioo_mem_nhds ht hlt] with s hs
    exact he b s ⟨hs.1.le, hs.2.le⟩
  exact ⟨((hr b).run _ ⟨ht, hlt.le⟩).1.congr_of_eventuallyEq he', hm b ⟨ht, hlt.le⟩⟩

theorem TailTest.converges (h : TailTest X G x o) (ha : AnalyticOnNhd ℝ X G)
    (ho : IsOpen G) (hm : o ∈ G) (hz : X o = 0) : Converges X G x o := by
  obtain ⟨γ, h₀, hd⟩ := glue_forward (h.long ha ho hm hz)
  refine ⟨γ, h₀, hd, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨y, ⟨a, η, hpos, h₁, h₂, he⟩, hnear⟩ := h ε hε
  have hy : y = γ a :=
    (as_arc ha hpos h₁ h₂ he).endpoint (as_arc ha hpos h₀ rfl (fun s hs => hd s hs.1))
  filter_upwards [eventually_gt_atTop a] with t ht
  apply hnear (γ t)
  rw [hy]
  exact subarc ht fun s hs => hd s (hpos.le.trans hs.1)

theorem converges_iff (ha : AnalyticOnNhd ℝ X G) (ho : IsOpen G) (hm : o ∈ G) (hz : X o = 0) :
    Converges X G x o ↔ TailTest X G x o :=
  ⟨fun h => h.test ha, fun h => h.converges ha ho hm hz⟩

variable {A : Type}

/-- The final coordinate is the equilibrium and is retained as a variable. -/
def convergence (V : A × Plane → Plane) (H : Set (A × Plane)) : Set (A × Ends) :=
  {w | ((w.1, w.2.2) ∈ H ∧ V (w.1, w.2.2) = 0) ∧
    Converges (fun z => V (w.1,z)) (fibre H w.1) w.2.1 w.2.2}

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane} {H : Set (A × Plane)}

theorem convergence_definable (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) (fibre H a))
    (ho : ∀ a, IsOpen (fibre H a)) (hv : DefMap T H V) (hr : Definable T (reach V H)) :
    Definable T (convergence V H) := by
  have he : convergence V H = {w | ((w.1, w.2.2) ∈ H ∧ V (w.1, w.2.2) = 0) ∧
      TailTest (fun z => V (w.1,z)) (fibre H w.1) w.2.1 w.2.2} := by
    ext ⟨a,x,o⟩
    constructor
    · exact fun h => ⟨h.1, h.2.test (ha a)⟩
    exact fun h => ⟨h.1, h.2.converges (ha a) (ho a) h.1.1 h.1.2⟩
  rw [he]
  let B := A × Ends
  let p := DefMap.var (T := T) (X := B)
  let e := DefMap.var (T := T) (X := B × ℝ)
  let y := DefMap.var (T := T) (X := (B × ℝ) × Plane)
  let z := DefMap.var (T := T) (X := ((B × ℝ) × Plane) × Plane)
  have heq := (p.fst.pair p.snd.snd).test (hv.preimage Definable.origin)
  have hxy := (y.fst.fst.fst.pair (y.fst.fst.snd.fst.pair y.snd)).test hr
  have hyz := (z.fst.fst.fst.fst.pair (z.fst.snd.pair z.snd)).test hr
  have hnear := Returns.dist_definable z.snd z.fst.fst.fst.snd.snd z.fst.fst.snd
  exact heq.inter ((e.snd.test Definable.positive).imp (hxy.inter (hyz.imp hnear).every).ex).every

/-- Backward passage requires only swapping the endpoints. -/
theorem reverse_reach (hr : Definable T (reach V H)) : Definable T (reach (-V) H) := by
  have he : reach (-V) H = {w | (w.1, w.2.2, w.2.1) ∈ reach V H} := by
    ext ⟨a,x,y⟩
    let X := fun z => V (a,z)
    let G := fibre H a
    change Runs (-X) (regular (-X) G) x y ↔ Runs X (regular X G) y x
    have hreg : regular (-X) G = regular X G := by ext; simp [regular]
    rw [hreg]
    exact ⟨fun h => by simpa using reverse_run h, reverse_run⟩
  rw [he]
  let w := DefMap.var (T := T) (X := A × Ends)
  exact (w.fst.pair (w.snd.snd.pair w.snd.fst)).test hr

theorem convergence_both (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) (fibre H a))
    (ho : ∀ a, IsOpen (fibre H a)) (hv : DefMap T H V) (hr : Definable T (reach V H)) :
    Definable T (convergence V H) ∧ Definable T (convergence (-V) H) := by
  have hn : DefMap T H (-V) := hv.apply (-ContinuousLinearMap.id ℝ Plane)
  exact ⟨convergence_definable ha ho hv hr,
    convergence_definable (fun a z hz => (ha a z hz).neg) ho hn (reverse_reach hr)⟩

theorem LocalPassage.convergence {a : A} {o : Plane} (h : LocalPassage T V a o)
    (ha : ∀ b, AnalyticOnNhd ℝ (fun z => V (b,z)) univ) (hv : DefMap T univ V) :
    ∃ (Λ : Set A) (U : Set Plane), a ∈ Λ ∧ IsOpen Λ ∧ o ∈ U ∧ IsOpen U ∧
      Definable T (reach V (Λ ×ˢ U)) ∧ Definable T (Cone.convergence V (Λ ×ˢ U)) ∧
      Definable T (Cone.convergence (-V) (Λ ×ˢ U)) := by
  obtain ⟨Λ, U, hla, hlo, huo, hu, hd, hr, _⟩ := h
  refine ⟨Λ, U, hla, hlo, huo, hu, hr, convergence_both
    (fun b => (ha b).mono (subset_univ _)) ?_ (hv.restrict hd (subset_univ _)) hr⟩
  intro b
  exact (hlo.prod hu).preimage (continuous_const.prodMk continuous_id)

/-- A section coordinate uniquely specified by convergence to a definably
marked equilibrium varies definably. Restrict the section domain to the
desired branch before applying this result. -/
theorem section_origin {D : Set A} {B : Set (A × ℝ)} {p : A → Plane} {s : A × ℝ → Plane}
    (hc : Definable T (convergence V H)) (hp : DefMap T D p) (hs : DefMap T B s)
    (hu : ∀ a ∈ D, ∃! u, (a,u) ∈ B ∧ (a, s (a,u), p a) ∈ convergence V H) :
    ∃ f : A → ℝ, DefMap T D f ∧
      ∀ a ∈ D, (a, f a) ∈ B ∧ (a, s (a, f a), p a) ∈ convergence V H := by
  classical
  let f := fun a => if h : a ∈ D then (hu a h).choose else 0
  have hf (a) (h : a ∈ D) : (a, f a) ∈ B ∧ (a, s (a, f a), p a) ∈ convergence V H := by
    simp only [f, dite_eq_left h]
    exact (hu a h).choose_spec.1
  refine ⟨f, ?_, hf⟩
  let W : Set (A × ℝ) := {w | w.1 ∈ D ∧ w ∈ B}
  let g := fun w : A × ℝ => (w.1, s w, p w.1)
  let k := DefMap.var (T := T) (X := A × ℝ)
  have hd : Definable T W := (k.fst.test hp.domain).inter hs.domain
  have ha := k.fst.restrict hd (subset_univ _)
  have hg : DefMap T W g :=
    ha.pair ((hs.restrict hd (fun _ h => h.2)).pair (hp.comp ha (fun _ h => h.1)))
  have he : graphOn D f = W ∩ g ⁻¹' convergence V H := by
    ext ⟨a,u⟩
    change a ∈ D ∧ f a = u ↔ (a,u) ∈ W ∩ g ⁻¹' convergence V H
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨⟨h, (hf a h).1⟩, (hf a h).2⟩
    rintro ⟨⟨h, h₁⟩, h₂⟩
    exact ⟨h, (hu a h).unique (hf a h) ⟨h₁, h₂⟩⟩
  rw [DefMap, he]
  exact hg.preimage hc

end DulacOmin.Cone
