module
public import StrataStack

/-! # Incidence of tiles above one open base interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {F : Set Height} {I : Set ℝ} {p q : Plane} {H D : Set Plane}

private theorem close_le {f g : Plane → ℝ} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : ∀ z ∈ H, f z ≤ g z) (hp : p ∈ closure H) : f p ≤ g p := by
  by_contra! hn
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hp _ (hg.eventually_lt hf hn)
  exact (h _ hz').not_gt hz

private theorem close_interval {a b : Level} {x y : ℝ} (hne : (intervalAt a b x).Nonempty)
    (ha : ∀ f, a = some f → f x ≤ y) (hb : ∀ f, b = some f → y ≤ f x) :
    y ∈ closure (intervalAt a b x) := by
  cases a <;> cases b
  · exact subset_closure ⟨mem_univ _,mem_univ _⟩
  · simpa [intervalAt,Question.times] using hb _ rfl
  · simpa [intervalAt,Question.times] using ha _ rfl
  rename_i f g
  change y ∈ closure (Ioo (f x) (g x))
  rw [closure_Ioo (nonempty_Ioo.mp hne).ne]
  exact ⟨ha _ rfl,hb _ rfl⟩

theorem stack_incident (ho : Ordered F I) (hf : F.Finite) (hc : ∀ f ∈ F, COne f I) :
    Incident (stack I F) := by
  rintro H hm D hD ⟨p,hp,hp'⟩ q hq
  have hpi := stack_fst hD hp
  have hqi := stack_fst hD hq
  have mtch := stack_match hD hp hq
  have hv (f) (h : f ∈ F) : ContinuousAt (fun z : Plane => f z.1) p :=
    ((hc _ h).1 _ hpi).continuousAt.comp continuous_fst.continuousAt
  have hl (f) (h : f ∈ F) (hk : ∀ z ∈ H, f z.1 ≤ z.2) : f q.1 ≤ q.2 :=
    not_lt.mp (mt (mtch f h).2.mpr (close_le (hv _ h) continuous_snd.continuousAt hk hp').not_gt)
  have hu (f) (h : f ∈ F) (hk : ∀ z ∈ H, z.2 ≤ f z.1) : q.2 ≤ f q.1 :=
    not_lt.mp (mt (mtch f h).1.mpr (close_le continuous_snd.continuousAt (hv _ h) hk hp').not_gt)
  rcases classifies ho hf hm with ⟨f,hf',rfl⟩ | ⟨a,ha,b,hb,rfl,he⟩
  · exact subset_closure ⟨hqi,le_antisymm (hl _ hf' (fun _ k => k.2.le)) (hu _ hf' (fun _ k => k.2.ge))⟩
  have k : q.2 ∈ closure (intervalAt a b q.1) := by
    apply close_interval (he _ hqi)
    · rintro f rfl
      exact hl _ (levels_mem ha) (fun _ k => k.2.1.le)
    rintro f rfl
    exact hu _ (levels_mem hb) (fun _ k => k.2.2.le)
  have m : MapsTo (fun y => (q.1,y)) (intervalAt a b q.1) (strip I a b) :=
    fun _ h => ⟨hqi,h⟩
  exact m.closure (continuous_const.prodMk continuous_id) k

end Speissegger.Strata
