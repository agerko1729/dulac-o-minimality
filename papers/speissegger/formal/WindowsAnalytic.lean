module
public import WindowsGeneric
public import WindowsOperations
public import Speissegger.Prepare.Powers

/-! # Jointly definable dense open domains of phase analyticity -/

@[expose] public section
noncomputable section
open Set Filter Topology DulacOmin
namespace Speissegger.Windows
open Question FamilyQuestion

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

def GenericAnalytic {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : A × Plane → F) : Prop :=
  DefMap sourceAtoms univ f ∧ Generically (fun a z => AnalyticAt ℝ (fun y => f (a,y)) z)

namespace GenericAnalytic
variable {f g : A × Plane → ℝ}

theorem linear (L : A × Plane →L[ℝ] ℝ) : GenericAnalytic (L : A × Plane → ℝ) :=
  ⟨DefMap.linear L,Generically.full fun a z =>
    (L.analyticAt (a,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl⟩

theorem const (r : ℝ) : GenericAnalytic (fun _ : A × Plane => r) :=
  ⟨DefMap.const r,Generically.full fun _ _ => analyticAt_const⟩

theorem add (h : GenericAnalytic f) (k : GenericAnalytic g) : GenericAnalytic (f + g) :=
  ⟨h.1.add k.1, (h.2.and k.2).mono fun _ _ hh => hh.1.add hh.2⟩

theorem mul (h : GenericAnalytic f) (k : GenericAnalytic g) : GenericAnalytic (f * g) :=
  ⟨h.1.smul k.1, (h.2.and k.2).mono fun _ _ hh => hh.1.mul hh.2⟩

/-- On the interior of the zero set the composite is constant. -/
theorem off_zero (h : GenericAnalytic f) {u : ℝ → ℝ}
    (hu : DefMap sourceAtoms univ u) (ha : ∀ x ≠ 0, AnalyticAt ℝ u x) :
    GenericAnalytic (u ∘ f) := by
  have hc := h.2.mono (fun _ _ hh => hh.continuousAt)
  have hb := hc.branch (f := f) (isClosed_singleton (x := (0:ℝ))) (h.1.test .origin)
  refine ⟨h.1.map hu,(h.2.and hb).mono ?_⟩
  rintro a z ⟨hf,hz | hz⟩
  · have hu' : AnalyticAt ℝ (fun _ : Plane => u 0) z := analyticAt_const
    exact hu'.congr (hz.mono fun y hy => congrArg u (mem_singleton_iff.mp hy).symm)
  · exact (ha _ hz.self_of_nhds).comp_of_eq hf rfl

theorem div (h : GenericAnalytic f) (k : GenericAnalytic g) : GenericAnalytic (f / g) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.off_zero inverse_map (fun _ hx => analyticAt_id.inv hx))

theorem power (q : ℝ) (h : GenericAnalytic f) : GenericAnalytic (fun x => |f x| ^ q) :=
  h.off_zero (power_map q) (fun _ hx => Prepare.analytic_absPower hx q)

variable {ι : Type} [Fintype ι] {v : A × Plane → ι → ℝ}

theorem tuple (h : ∀ i, GenericAnalytic (fun x => v x i)) : GenericAnalytic v :=
  ⟨tuple_map (fun i => (h i).1),
    (Generically.all (fun i => (h i).2)).mono fun _ _ hh => AnalyticAt.pi hh⟩

theorem box (h : GenericAnalytic v) {a : ι → ℝ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {F : (ι → ℝ) → ℝ} (ha : AnalyticOnNhd ℝ F (Metric.closedBall a R)) :
    GenericAnalytic ((Metric.closedBall a r).indicator F ∘ v) := by
  let K := Metric.closedBall a r
  have hf : AnalyticOnNhd ℝ F K := ha.mono (Metric.closedBall_subset_closedBall hR.le)
  have hk : Definable sourceAtoms K := cube a hr.le
  have hc := h.2.mono (fun _ _ hh => hh.continuousAt)
  have hb := hc.branch (f := v) Metric.isClosed_closedBall (h.1.test hk)
  refine ⟨h.1.map (restricted_analytic (isCompact_closedBall a r) hk hf),
    (h.2.and hb).mono ?_⟩
  rintro b z ⟨hv,hz | hz⟩
  · refine ((hf _ hz.self_of_nhds).comp_of_eq hv rfl).congr ?_
    exact hz.mono fun _ hy => (indicator_of_mem hy F).symm
  · have h₀ : AnalyticAt ℝ (fun _ : Plane => (0 : ℝ)) z := analyticAt_const
    exact h₀.congr (hz.mono fun _ hy => (indicator_of_notMem hy F).symm)

end GenericAnalytic
end Speissegger.Windows
