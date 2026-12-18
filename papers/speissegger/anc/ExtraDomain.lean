module
public import ExtraQuestion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Extra
open Question FamilyQuestion
set_option autoImplicit false

variable {A C E : Type}

/-- Project the enlarged parameter space back to the field parameters. -/
def forget (w : (A × C) × E) := (w.1.1,w.2)

variable [NormedAddCommGroup A] [NormedAddCommGroup C] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℝ A]

omit [NormedSpace ℝ E] [NormedSpace ℝ A] in
theorem liftEndpoint {V : A × E → E} {D : Set (A × E)} {M : Set E} {P : Set A}
    {a : A} {x : E} (c : C) (he : SurfaceQuestion.endpoint V D M P (a,x)) :
    SurfaceQuestion.endpoint (V ∘ forget) (forget ⁻¹' D) M (Prod.fst ⁻¹' P) ((a,c),x) := by
  have hc : Continuous (forget : (A × C) × E → A × E) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  refine ⟨he.1,?_,?_,he.2.2.2⟩
  · have ht : Tendsto forget (𝓝[(Prod.fst ⁻¹' P) ×ˢ M] ((a,c),x)) (𝓝[P ×ˢ M] (a,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.continuousWithinAt,self_mem_nhdsWithin⟩
    exact ht he.2.1
  exact he.2.2.1.comp (x := ((a,c),x)) (f := forget) hc.continuousAt.continuousWithinAt (fun _ h => h)

variable [NormedSpace ℝ C]

/-- Test every extra parameter on a ray converging to zero. -/
def base (S : Set (A × ℝ × C)) : Set A := {a | ∀ u : C, ∃ r > (0:ℝ), (a,r,r • u) ∈ S}
def target (Y : Set ((A × C) × E)) : Set ((A × ℝ × C) × E) :=
  {w | ∃ u : C, ((w.1.1,u),w.2) ∈ Y ∧ w.1.2.2 = w.1.2.1 • u}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem fibre_target {Y : Set ((A × C) × E)} {a : A} {u : C} {r : ℝ} (hr : 0 < r) :
    fibre (target Y) (a,r,r • u) = fibre Y (a,u) := by
  ext z
  constructor
  · rintro ⟨v,hv,he⟩
    have hu : u = v := by
      have eq := congrArg (fun w : C => r⁻¹ • w) he
      simpa [smul_smul,hr.ne'] using eq
    exact hu.symm ▸ hv
  exact fun h => ⟨u,h,rfl⟩

omit [NormedSpace ℝ A] in
theorem base_near {P : Set A} {a : A} {S : Set (A × ℝ × C)}
    (hS : S ∈ 𝓝[Prod.fst ⁻¹' P] (a,0,0)) (hs : S ⊆ Prod.fst ⁻¹' P) :
    base S ∈ 𝓝[P] a ∧ base S ⊆ P := by
  constructor
  · obtain ⟨W,hW,hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
    rw [nhds_prod_eq] at hW
    obtain ⟨U,hU,V,hV,huv⟩ := mem_prod_iff.mp hW
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with b hb hp
    intro u
    have ht : Tendsto (fun r : ℝ => (r,r • u)) (𝓝[>] 0) (𝓝 (0,0)) := by
      have hc : Continuous (fun r : ℝ => (r,r • u)) := continuous_id.prodMk (continuous_id.smul continuous_const)
      simpa only [zero_smul] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨r,hr,hv⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (ht.eventually hV)).exists
    exact ⟨r,hr,hw ⟨huv ⟨hb,hv⟩,hp⟩⟩
  intro b hb
  obtain ⟨r,_,hr⟩ := hb 0
  exact hs hr

end Speissegger.Extra
