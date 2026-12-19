module

public import SharpPfaffian.Extension.Topology
public import Mathlib.Topology.LocallyClosed

@[expose] public section

/-!
# Local charts recognized by their coordinate projection

Relative openness of the projection and local injectivity give
an inverse on an open parameter set. The local recognition tests
do not refer to a particular cell decomposition.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Filter

open scoped Topology

namespace Smooth

variable {m k : ℕ} {S B T : Set (RealSpace m)} {e : Fin k ↪ Fin m} {x : RealSpace m}

/-- The image of any relative neighborhood is an ambient neighborhood. -/
def Opens (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (x : RealSpace m) : Prop :=
  ∀ V ∈ 𝓝 x, project e '' (V ∩ S) ∈ 𝓝 (project e x)

def Single (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (x : RealSpace m) : Prop :=
  ∃ V ∈ 𝓝 x, InjOn (project e) (V ∩ S)

/-- An open part of a source identified with its open coordinate image. -/
structure Sheet (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (B : Set (RealSpace m)) where
  sub : B ⊆ S
  near : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ B
  chart : CellChart B k
  index : chart.index = e

namespace Sheet

variable (c : Sheet S e B)

abbrev U (c : Sheet S e B) := project c.chart.index '' B

include c

theorem base {x : RealSpace m} (hx : x ∈ B) : project e x ∈ c.U := by
  simpa only [c.index, U] using (mem_image_of_mem (project e) hx)

theorem recover (hx : x ∈ B) : c.chart.decode (project e x) = x := by
  simpa only [c.index] using c.chart.recover x hx

theorem back {y} (hy : y ∈ c.U) : c.chart.decode y ∈ B ∧ project e (c.chart.decode y) = y := by
  simpa only [c.index] using c.chart.back hy

theorem inj : InjOn (project e) B := by
  intro x hx y hy he
  rw [← c.recover hx, he, c.recover hy]

theorem cont {y} (hy : y ∈ c.U) : ContinuousAt c.chart.decode y :=
  (c.chart.continuous _ hy).continuousAt (c.chart.open_image.mem_nhds hy)

theorem lift {P : RealSpace m → Prop} (hx : x ∈ B) :
    (∀ᶠ y in 𝓝 x, y ∈ S → P y) ↔ ∀ᶠ z in 𝓝 (project e x), P (c.chart.decode z) := by
  constructor
  · intro hp
    have hd := (c.cont (c.base hx)).tendsto
    rw [c.recover hx] at hd
    filter_upwards [hd.eventually hp, c.chart.open_image.mem_nhds (c.base hx)] with y hy hu
    exact hy (c.sub (c.back hu).1)
  · intro hp
    filter_upwards [((continuous_project e).tendsto x).eventually hp, c.near x hx] with y hy hB hS
    rwa [c.recover (hB hS)] at hy

theorem opens (hx : x ∈ B) : Opens S e x := by
  intro V hV
  have hp : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ V := Filter.Eventually.mono hV (fun _ h _ => h)
  filter_upwards [(c.lift hx).mp hp, c.chart.open_image.mem_nhds (c.base hx)] with y hy hu
  exact ⟨_, ⟨hy, c.sub (c.back hu).1⟩, (c.back hu).2⟩

theorem single (hx : x ∈ B) : Single S e x :=
  ⟨{y | y ∈ S → y ∈ B}, c.near x hx, fun _ h _ k => c.inj (h.1 h.2) (k.1 k.2)⟩

theorem locallyClosedAt (hx : x ∈ B) : IsLocallyClosedAt S x := by
  obtain ⟨V, hv, Z, hz, he⟩ := (chart_locallyClosed c.chart).isLocallyClosedAt hx
  refine ⟨V ∩ {y | y ∈ S → y ∈ B}, inter_mem hv (c.near x hx), Z, hz, ?_⟩
  ext y
  have hh := Set.ext_iff.mp he y
  simp only [mem_inter_iff, mem_ofPred_eq] at hh ⊢
  have hs : y ∈ B → y ∈ S := fun h => c.sub h
  tauto

end Sheet

/-- Patches will be relatively open in the current source. -/
def relative (S T : Set (RealSpace m)) := {x ∈ S | ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ T}

theorem relative_mem (hx : x ∈ relative S T) : x ∈ T :=
  hx.2.self_of_nhds hx.1

theorem relative_near (hx : x ∈ relative S T) :
    ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ relative S T :=
  hx.2.eventually_nhds.mono (fun _ hy hs => ⟨hs, hy⟩)

theorem Sheet.restrict {B' : Set (RealSpace m)} (c : Sheet S e B)
    (hsub : B' ⊆ S) (hi : B ⊆ B') : Nonempty (Sheet B' e B) :=
  ⟨⟨hi, fun x hx => (c.near x hx).mono (fun _ hy hs => hy (hsub hs)), c.chart, c.index⟩⟩

theorem sheet_of_open (hs : B ⊆ S)
    (hr : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ B)
    (hu : InjOn (project e) B) (ho : ∀ x ∈ B, Opens S e x) :
    Nonempty (Sheet S e B) := by
  classical
  let U := project e '' B
  let g (y : RealSpace k) := if h : y ∈ U then h.choose else 0
  have back (y) (hy : y ∈ U) : g y ∈ B ∧ project e (g y) = y := by
    unfold g
    rw [dite_eq_left hy]
    exact hy.choose_spec
  have he (x) (hx : x ∈ B) : g (project e x) = x := by
    obtain ⟨hg, hh⟩ := back _ (mem_image_of_mem _ hx)
    exact hu hg hx hh
  have opens (x) (hx : x ∈ B) (V) (hv : V ∈ 𝓝 x) :
      project e '' (V ∩ B) ∈ 𝓝 (project e x) := by
    refine mem_of_superset (ho x hx _ (inter_mem hv (hr x hx))) (image_mono ?_)
    exact fun _ hy => ⟨hy.1.1, hy.1.2 hy.2⟩
  have hu' : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    simpa [U] using opens x hx univ univ_mem
  have hg : ContinuousOn g U := by
    rintro _ ⟨x, hx, rfl⟩
    apply ContinuousAt.continuousWithinAt
    intro V hv
    rw [he x hx] at hv
    change g ⁻¹' V ∈ 𝓝 (project e x)
    refine mem_of_superset (opens x hx V hv) ?_
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    change g (project e y) ∈ V
    rwa [he y hy']
  exact ⟨⟨hs, hr, ⟨e, g, he, hg, hu'⟩, rfl⟩⟩

theorem local_sheet (hx : x ∈ relative S T) (hs : Single S e x)
    (ho : ∀ y ∈ relative S T, Opens S e y) :
    ∃ B, x ∈ B ∧ B ⊆ relative S T ∧ Nonempty (Sheet S e B) := by
  obtain ⟨V, hv, hi⟩ := hs
  obtain ⟨V', hsub, hv', hmem⟩ := mem_nhds_iff.mp hv
  let B := V' ∩ relative S T
  have hr (y) (hy : y ∈ B) : ∀ᶠ z in 𝓝 y, z ∈ S → z ∈ B := by
    filter_upwards [hv'.mem_nhds hy.1, relative_near hy.2] with z hz ht hzs
    exact ⟨hz, ht hzs⟩
  refine ⟨B, ⟨hmem, hx⟩, inter_subset_right, sheet_of_open (fun _ hy => hy.2.1) hr ?_ ?_⟩
  · exact fun _ hy _ hz he => hi ⟨hsub hy.1, hy.2.1⟩ ⟨hsub hz.1, hz.2.1⟩ he
  · exact fun _ hy => ho _ hy.2

end Smooth

end SharpLN.Extension
