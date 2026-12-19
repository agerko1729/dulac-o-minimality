module

public import SharpPfaffian.Smooth.Generic
public import SharpPfaffian.Smooth.Sheets
public import SharpLN.LocalSheet

@[expose] public section

/-!
# Intrinsic local tests for smooth sheets of a set

An upper support for a coordinate function on a sheet is a
quadratic in the projected coordinates that bounds that function
on a relative neighborhood. In the presence of a lower support
the resulting covector is independent of the choice of parameters.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Contact Filter

open scoped Topology

namespace Smooth

variable {m k : ℕ} {S B : Set (RealSpace m)} {e : Fin k ↪ Fin m} {x : RealSpace m}

def support (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (i : Fin m) (s : ℝ)
    (x : RealSpace m) (a : RealSpace k) (c : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ S →
    s * (y i - x i) ≤ c * (radius a (project e y) - radius a (project e x))

def coefficient (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (i : Fin m)
    (x : RealSpace m) (p : RealSpace k) : Prop :=
  (∃ a c, support S e i (-1) x a c) ∧
  ∃ a c, support S e i 1 x a c ∧ gradient (project e x) a c = p

open Classical in
def row (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (i : Fin m) (x : RealSpace m) :=
  if h : ∃ p, coefficient S e i x p then h.choose else 0

def tangent (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (x : RealSpace m) :
    RealSpace k →L[ℝ] RealSpace m :=
  ContinuousLinearMap.pi fun i => dot (row S e i x)

def regularRow (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (i : Fin m)
    (x : RealSpace m) : Prop :=
  ∃ p, coefficient S e i x p ∧ ∀ r : ℝ, 0 < r →
    ∀ᶠ y in 𝓝 x, y ∈ S → ∀ q, coefficient S e i y q → radius p q < r

def regular (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) : Set (RealSpace m) :=
  {x | Opens S e x ∧ Single S e x ∧ ∀ i, regularRow S e i x}

theorem row_spec {i : Fin m} (h : ∃ p, coefficient S e i x p) :
    coefficient S e i x (row S e i x) := by
  rw [row, dite_eq_left h]
  exact h.choose_spec

namespace Sheet

variable (t : Sheet S e B)

def coord (i : Fin m) (y : RealSpace k) := t.chart.decode y i

theorem support_iff (hx : x ∈ B) (i : Fin m) (s : ℝ) (a : RealSpace k) (c : ℝ) :
    support S e i s x a c ↔ Touch (fun y => s * t.coord i y) (project e x) a c := by
  unfold support
  rw [t.lift hx]
  unfold Touch
  apply Filter.eventually_congr
  filter_upwards [t.chart.open_image.mem_nhds (t.base hx)] with y hy
  simp only [coord, t.recover hx, (t.back hy).2, mul_sub]

theorem coeff_iff (hx : x ∈ B) (i : Fin m) (p : RealSpace k) :
    coefficient S e i x p ↔ project e x ∈ joint t.U (t.coord i) ∧
      slopes (t.coord i) (project e x) = p := by
  have hm (a) (c) : support S e i (-1) x a c ↔ Touch (-t.coord i) (project e x) a c := by
    change _ ↔ Touch (fun y => -t.coord i y) _ _ _
    simpa only [neg_one_mul] using t.support_iff hx i (-1) a c
  have hp (a) (c) : support S e i 1 x a c ↔ Touch (t.coord i) (project e x) a c := by
    simpa only [one_mul] using t.support_iff hx i 1 a c
  simp only [coefficient, hm, hp]
  constructor
  · rintro ⟨hl, a, c, hu, rfl⟩
    exact ⟨⟨⟨t.base hx, a, c, hu⟩, t.base hx, hl⟩, slopes_eq (hu.derivative hl)⟩
  · rintro ⟨⟨⟨_, a, c, hu⟩, _, hl⟩, rfl⟩
    exact ⟨hl, a, c, hu, (slopes_eq (hu.derivative hl)).symm⟩

theorem regular_of_contacts (hx : x ∈ B)
    (h : ∀ i, project e x ∈ joint t.U (t.coord i) ∧
      ContinuousAt (slopes (t.coord i)) (project e x)) : x ∈ regular S e := by
  refine ⟨t.opens hx, t.single hx, fun i => ?_⟩
  let p := slopes (t.coord i) (project e x)
  refine ⟨p, (t.coeff_iff hx i p).mpr ⟨(h i).1, rfl⟩, fun r hr => ?_⟩
  have hs : ∀ᶠ y in 𝓝 p, radius p y < r := eventually_radius.mpr ⟨r, hr, fun _ hy => hy⟩
  have ht := ((h i).2.comp (continuous_project e).continuousAt).tendsto.eventually hs
  filter_upwards [ht, t.near x hx] with y hy hy' hu q hq
  rwa [← ((t.coeff_iff (hy' hu) i q).mp hq).2]

theorem row_of_regular (hx : x ∈ B) (hr : x ∈ regular S e) (i : Fin m) :
    project e x ∈ joint t.U (t.coord i) ∧ slopes (t.coord i) (project e x) = row S e i x :=
  (t.coeff_iff hx i _).mp (row_spec ⟨_, (hr.2.2 i).choose_spec.1⟩)

theorem diff (hr : B ⊆ regular S e) (hx : x ∈ B) :
    HasFDerivAt t.chart.decode (tangent S e x) (project e x) := by
  apply hasFDerivAt_pi.mpr
  intro i
  obtain ⟨hp, he⟩ := t.row_of_regular hx (hr hx) i
  rw [← he]
  exact derivative hp

theorem slopes_cont (hr : B ⊆ regular S e) (hx : x ∈ B) (i : Fin m) :
    ContinuousAt (slopes (t.coord i)) (project e x) := by
  obtain ⟨p, hp, hl⟩ := (hr hx).2.2 i
  have he := ((t.coeff_iff hx i p).mp hp).2
  intro V hv
  rw [he] at hv
  obtain ⟨r, hpos, hh⟩ := eventually_radius.mp hv
  change ∀ᶠ y in 𝓝 (project e x), slopes (t.coord i) y ∈ V
  filter_upwards [(t.lift hx).mp (hl r hpos), t.chart.open_image.mem_nhds (t.base hx)] with y hy hu
  obtain ⟨hz, hz'⟩ := t.back hu
  have ht := (t.row_of_regular hz (hr hz) i).1
  exact hh _ (hy _ ((t.coeff_iff hz i _).mpr ⟨ht, by rw [hz']⟩))

theorem smooth (hr : B ⊆ regular S e) (hx : x ∈ B) :
    ContDiffAt ℝ 1 t.chart.decode (project e x) := by
  apply contDiffAt_pi.mpr
  intro i
  refine contDiffAt_one_iff.mpr ⟨dot ∘ slopes (t.coord i), t.U,
    t.chart.open_image.mem_nhds (t.base hx), ?_, ?_⟩
  · intro y hy
    obtain ⟨hz, he⟩ := t.back hy
    have hc := t.slopes_cont hr hz i
    rw [he] at hc
    exact (dot_continuous.continuousAt.comp hc).continuousWithinAt
  · intro y hy
    obtain ⟨hz, he⟩ := t.back hy
    have ht := (t.row_of_regular hz (hr hz) i).1
    rw [he] at ht
    exact derivative ht

include t in
theorem localSheet {T : Set (RealSpace m)} (hs : T ⊆ S) (hb : B ⊆ T)
    (hr : B ⊆ regular S e) (hx : x ∈ B) :
    Nonempty (LocalSheet T (fun y => (tangent S e y).range) k x) := by
  refine ⟨⟨t.chart.decode, project e x, t.recover hx, ?_, ?_⟩⟩
  · intro V hv
    have hh : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ t.chart.decode '' V :=
      (t.lift hx).mpr (Filter.Eventually.mono hv (fun y hy => mem_image_of_mem _ hy))
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy ht
    exact hy (hs ht)
  · filter_upwards [t.chart.open_image.mem_nhds (t.base hx)] with y hy
    obtain ⟨hz, he⟩ := t.back hy
    have hc := t.smooth hr hz
    have hd := (t.diff hr hz).fderiv
    rw [he] at hc hd
    exact ⟨hb hz, hc, by rw [hd]⟩

end Sheet

end Smooth

end SharpLN.Extension
