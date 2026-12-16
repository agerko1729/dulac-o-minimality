module

public import DulacOmin.EndpointsChange
public import DulacOmin.TangentPaths

@[expose] public section

/-!
# Projecting the passage relation from one chart

This is the chart argument after resolution in *A common o-minimal
structure for Dulac maps and first returns*. The divisor
in local coordinates is the zero fibre of the projection. An
invariant complement suffices. The multiplicative factor relating
the fields may have either sign. We use the tangent path theorem
in `TangentPaths` for both directions and the earlier analytic
graph results in `EndpointsCompact` for projection.
-/

noncomputable section
open Set Filter Function Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin.Resolution

def offDivisor (K : Set Plane) (π : Plane → Plane) : Set Plane := {x ∈ K | π x ≠ 0}

/-- Data of one elementary or regular chart after resolution.
The geometric conclusions of planar resolution are explicit inputs. -/
structure LiftData (T : Set Atom) (V : Plane → Plane) (C : Set Plane) where
  K : Set Plane
  Y : Plane → Plane
  π : Plane → Plane
  inv : Plane → Plane
  openK : IsOpen K
  compact : IsCompact (closure K)
  chart : Definable T K
  passage : Definable T (Transport.runSet Y K)
  analyticY : AnalyticOnNhd ℝ Y K
  proj : AnalyticOnNhd ℝ π (closure K)
  openC : IsOpen C
  analyticV : AnalyticOnNhd ℝ V C
  regular : ∀ y ∈ C, V y ≠ 0
  proj_mem : MapsTo π (offDivisor K π) C
  inv_mem : MapsTo inv C (offDivisor K π)
  inv_diff : ∀ y ∈ C, DifferentiableAt ℝ inv y
  left : ∀ x ∈ offDivisor K π, inv (π x) = x
  right : ∀ y ∈ C, π (inv y) = y
  speed : ∀ x ∈ offDivisor K π, ∃ r : ℝ, r ≠ 0 ∧ fderiv ℝ π x (Y x) = r • V (π x)
  invariant : ∀ {x y}, Runs Y K x y → π x ≠ 0 → π y ≠ 0

def Lifted (T : Set Atom) (V : Plane → Plane) (C : Set Plane) : Prop :=
  Nonempty (LiftData T V C)

variable {T : Set Atom} {V : Plane → Plane} {C : Set Plane} {x y : Plane}

theorem run_image {Y g : Plane → Plane} {K : Set Plane} (ha : AnalyticOnNhd ℝ V C)
    (hm : MapsTo g K C) (hn : ∀ x ∈ K, V (g x) ≠ 0)
    (hg : ∀ x ∈ K, DifferentiableAt ℝ g x)
    (hs : ∀ x ∈ K, ∃ r : ℝ, fderiv ℝ g x (Y x) = r • V (g x))
    (h : Runs Y K x y) : Tangency.SameLeaf V C (g x) (g y) := by
  obtain ⟨a, u, h₀, rfl, rfl, hu⟩ := h
  have hd (t) (ht : t ∈ Icc 0 a) :
      HasDerivAt (g ∘ u) (fderiv ℝ g (u t) (Y (u t))) t :=
    (hg _ (hu t ht).2).hasFDerivAt.comp_hasDerivAt t (hu t ht).1
  apply Tangency.sameLeaf_of_tangent_on (cuts := ∅) (u := g ∘ u) ha h₀.le
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => ⟨hm (hu t ht).2, hn _ (hu t ht).2⟩)
  intro t ht _
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨r, hr⟩ := hs _ (hu t ht').2
  exact ⟨r, (hd t ht').congr_deriv hr⟩

namespace LiftData
variable (D : LiftData T V C)

theorem off_open : IsOpen (offDivisor D.K D.π) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact Filter.inter_mem (D.openK.mem_nhds hx.1)
    ((D.proj _ (subset_closure hx.1)).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2))

theorem projection : DefMap T (offDivisor D.K D.π) D.π := by
  obtain ⟨W, _, hW, _, hg⟩ := compact_analytic_graph (T := T) D.compact D.proj
  have h := DefMap.restrict hg D.chart (subset_closure.trans hW)
  exact h.restrict (h.preimage Definable.origin.compl) (fun _ hx => hx.1)

theorem inverse_speed (hx : x ∈ offDivisor D.K D.π) :
    D.Y x ≠ 0 ∧ ∃ r : ℝ, fderiv ℝ D.inv (D.π x) (V (D.π x)) = r • D.Y x := by
  obtain ⟨r, hr, he⟩ := D.speed x hx
  have hm := D.proj_mem hx
  have hn : D.Y x ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact smul_ne_zero hr (D.regular _ hm) he.symm
  have hleft : D.inv ∘ D.π =ᶠ[𝓝 x] id :=
    (D.off_open.eventually_mem hx).mono (fun z hz => D.left z hz)
  have hd := (D.inv_diff _ hm).hasFDerivAt.comp x
    (D.proj _ (subset_closure hx.1)).differentiableAt.hasFDerivAt
  have hk := hd.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hleft)
  have he' : fderiv ℝ D.inv (D.π x) (fderiv ℝ D.π x (D.Y x)) = D.Y x :=
    congrArg (fun L : Plane →L[ℝ] Plane => L (D.Y x)) hk
  rw [he, map_smul] at he'
  exact ⟨hn, r⁻¹, by rw [← he', inv_smul_smul₀ hr]⟩

theorem push_run (h : Runs D.Y D.K x y) (hx : D.π x ≠ 0) :
    Tangency.SameLeaf V C (D.π x) (D.π y) := by
  have h' : Runs D.Y (offDivisor D.K D.π) x y := by
    obtain ⟨a, u, ha, h₀, h₁, hu⟩ := h
    refine ⟨a, u, ha, h₀, h₁, fun t ht => ⟨(hu t ht).1, (hu t ht).2, ?_⟩⟩
    rcases ht.1.eq_or_lt with rfl | hp
    · rwa [h₀]
    apply D.invariant _ hx
    exact ⟨t, u, hp, h₀, rfl, fun s hs => hu s (Icc_subset_Icc_right ht.2 hs)⟩
  apply run_image D.analyticV D.proj_mem (fun z hz => D.regular _ (D.proj_mem hz))
    (fun z hz => (D.proj _ (subset_closure hz.1)).differentiableAt) _ h'
  exact fun z hz => (D.speed z hz).imp (fun _ he => he.2)

theorem pull_run (h : Runs V C x y) : Tangency.SameLeaf D.Y D.K (D.inv x) (D.inv y) := by
  apply run_image D.analyticY (fun _ hz => (D.inv_mem hz).1)
    (fun z hz => (D.inverse_speed (D.inv_mem hz)).1) D.inv_diff _ h
  intro z hz
  simpa only [D.right z hz] using (D.inverse_speed (D.inv_mem hz)).2

theorem frontier_subset : frontier C ⊆ {0} ∪ D.π '' frontier D.K := by
  have hs : C ⊆ D.π '' closure D.K := fun y hy =>
    ⟨D.inv y, subset_closure (D.inv_mem hy).1, D.right y hy⟩
  have hcl : closure C ⊆ D.π '' closure D.K :=
    closure_minimal hs (D.compact.image_of_continuousOn D.proj.continuousOn).isClosed
  intro y hy
  by_cases hn : y = 0
  · exact .inl hn
  obtain ⟨z, hz, rfl⟩ := hcl (frontier_subset_closure hy)
  refine .inr ⟨z, ⟨hz, ?_⟩, rfl⟩
  intro hi
  exact hy.2 (D.openC.interior_eq.symm ▸ D.proj_mem ⟨interior_subset hi, hn⟩)

end LiftData

private theorem diagonal : Definable T {p : Plane × Plane | p.1 = p.2} := by
  let k := DefMap.var (T := T) (X := Plane × Plane)
  have he : Definable T {p : Plane × Plane | p.1 - p.2 = 0} := (k.fst.sub k.snd).test Definable.origin
  simpa only [sub_eq_zero] using he

theorem Lifted.definable (h : Lifted T V C) :
    Definable T {p : Plane × Plane | Tangency.SameLeaf V C p.1 p.2} := by
  obtain ⟨D⟩ := h
  let O := offDivisor D.K D.π
  let G := fun w : Plane × Plane => (D.π w.1, D.π w.2)
  let R := {w : Plane × Plane | Tangency.SameLeaf D.Y D.K w.1 w.2}
  let k := DefMap.var (T := T) (X := Plane × Plane)
  have hR : Definable T R := diagonal.union (D.passage.union ((k.snd.pair k.fst).test D.passage))
  have hG : DefMap T (O ×ˢ O) G := D.projection.prod D.projection
  have he : {p : Plane × Plane | Tangency.SameLeaf V C p.1 p.2} =
      {p : Plane × Plane | p.1 = p.2} ∪ G '' ((O ×ˢ O) ∩ R) := by
    ext ⟨x, y⟩
    constructor
    · rintro (h | h | h)
      · exact .inl h
      · exact .inr ⟨(D.inv x, D.inv y), ⟨⟨D.inv_mem h.start, D.inv_mem h.stop⟩, D.pull_run h⟩,
          Prod.ext (D.right x h.start) (D.right y h.stop)⟩
      · exact .inr ⟨(D.inv x, D.inv y), ⟨⟨D.inv_mem h.stop, D.inv_mem h.start⟩, (D.pull_run h).symm⟩,
          Prod.ext (D.right x h.stop) (D.right y h.start)⟩
    rintro (h | ⟨w, ⟨⟨hx, hy⟩, hr⟩, he⟩)
    · exact .inl h
    rw [← he]
    rcases hr with he | hr | hr
    · exact .inl (congrArg D.π he)
    · exact D.push_run hr hx.2
    · exact (D.push_run hr hy.2).symm
  rw [he]
  exact diagonal.union (hG.restrict (hG.domain.inter hR) inter_subset_left).image

end DulacOmin.Resolution
