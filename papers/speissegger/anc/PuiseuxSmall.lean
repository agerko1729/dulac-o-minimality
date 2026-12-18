module
public import PuiseuxPowers

/-! Finite sets of small monomials, with analytic operations at their origin. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x u g g' h : X → ℝ} {a b : ℝ}

abbrev Vars := Finset (ℚ × ℚ)

def args (x u : X → ℝ) (s : Vars) (z : X) (i : s) := mono x u i.val.1 i.val.2 z

def Small (l : Filter X) (x u g : X → ℝ) (a : ℝ) :=
  ∃ (s : Vars) (F : (s → ℝ) → ℝ), AnalyticAt ℝ F 0 ∧ F 0 = a ∧
    (∀ i ∈ s, Tendsto (mono x u i.1 i.2) l (𝓝 0)) ∧
    ∀ᶠ z in l, g z = F (args x u s z)

theorem Small.congr (hg : Small l x u g a) (e : g =ᶠ[l] g') : Small l x u g' a := by
  obtain ⟨s,F,ha,hv,hl,he⟩ := hg
  exact ⟨s,F,ha,hv,hl,e.symm.trans he⟩

theorem Small.limit (hg : Small l x u g a) : Tendsto g l (𝓝 a) := by
  obtain ⟨s,F,ha,rfl,hl,he⟩ := hg
  have hh : Tendsto (args x u s) l (𝓝 0) :=
    tendsto_pi_nhds.mpr (fun i => hl _ i.property)
  exact (ha.continuousAt.tendsto.comp hh).congr' (he.mono fun _ e => e.symm)

private theorem reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ → ι) :
    AnalyticAt ℝ (fun (w : ι → ℝ) (i : κ) => w (e i)) 0 :=
  (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
    (e i))).analyticAt 0

theorem Small.arg {r t : ℚ} (hl : Tendsto (mono x u r t) l (𝓝 0)) :
    Small l x u (mono x u r t) 0 := by
  let s : Vars := {(r,t)}
  let i : s := ⟨(r,t),by simp [s]⟩
  let p : (s → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact ⟨s,p,p.analyticAt 0,rfl,by simpa [s] using hl, .of_forall fun _ => rfl⟩

theorem Small.constant (c : ℝ) : Small l x u (fun _ => c) c :=
  ⟨∅,fun _ => c,analyticAt_const,rfl,by simp,.of_forall fun _ => rfl⟩

theorem Small.apply₂ (hg : Small l x u g a) (hh : Small l x u h b)
    {K : ℝ × ℝ → ℝ} (ha : AnalyticAt ℝ K (a,b)) :
    Small l x u (fun z => K (g z,h z)) (K (a,b)) := by
  obtain ⟨s,F,hf,rfl,hs,ef⟩ := hg
  obtain ⟨t,G,hg,rfl,ht,eg⟩ := hh
  let w : Vars := s ∪ t
  let p : (w → ℝ) → (s → ℝ) := fun a i => a ⟨i,Finset.mem_union_left _ i.property⟩
  let q : (w → ℝ) → (t → ℝ) := fun a i => a ⟨i,Finset.mem_union_right _ i.property⟩
  have hp : AnalyticAt ℝ p 0 := reindex (fun i : s => (⟨i,Finset.mem_union_left _ i.property⟩ : w))
  have hq : AnalyticAt ℝ q 0 := reindex (fun i : t => (⟨i,Finset.mem_union_right _ i.property⟩ : w))
  refine ⟨w,fun z => K (F (p z), G (q z)),
    ha.comp_of_eq ((hf.comp_of_eq hp rfl).prod (hg.comp_of_eq hq rfl)) rfl,rfl,?_,?_⟩
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (hs i) (ht i)
  · filter_upwards [ef,eg] with z e₁ e₂
    rw [e₁,e₂]
    rfl

theorem Small.mul (hg : Small l x u g a) (hh : Small l x u h b) :
    Small l x u (fun z => g z * h z) (a*b) :=
  hg.apply₂ hh (analyticAt_fst.mul analyticAt_snd)

theorem Small.add (hg : Small l x u g a) (hh : Small l x u h b) :
    Small l x u (fun z => g z + h z) (a+b) :=
  hg.apply₂ hh (analyticAt_fst.add analyticAt_snd)

theorem Small.div (hg : Small l x u g a) (hh : Small l x u h b) (hn : b ≠ 0) :
    Small l x u (fun z => g z / h z) (a/b) :=
  hg.apply₂ hh (analyticAt_fst.div analyticAt_snd hn)

theorem Small.named (hg : Small l x u g a) :
    ∃ (n : ℕ) (r s : Fin n → ℚ) (F : (Fin n → ℝ) → ℝ),
      AnalyticAt ℝ F 0 ∧ F 0 = a ∧
      Tendsto (fun z i => mono x u (r i) (s i) z) l (𝓝 0) ∧
      ∀ᶠ z in l, g z = F (fun i => mono x u (r i) (s i) z) := by
  obtain ⟨t,G,ha,rfl,ht,he⟩ := hg
  let e := Fintype.equivFin t
  let P : (Fin (Fintype.card t) → ℝ) → (t → ℝ) := fun w i => w (e i)
  have hP : AnalyticAt ℝ P 0 := reindex e
  refine ⟨_,fun i => (e.symm i).val.1,fun i => (e.symm i).val.2,G ∘ P,ha.comp_of_eq hP rfl,rfl,
    tendsto_pi_nhds.mpr (fun i => ht _ (e.symm i).property),?_⟩
  filter_upwards [he] with z hz
  simp only [Function.comp_apply,P,Equiv.symm_apply_apply]
  exact hz

end Speissegger.Puiseux
