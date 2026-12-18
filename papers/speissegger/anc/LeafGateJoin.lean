module
public import LeafGateQuestion
public import Speissegger.Answer.ClockImage
public import Speissegger.COne.Unique
public import Speissegger.Correspondence.Close

/-! # A local solution through the outgoing limit agrees with the run on a tail -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.LeafGate
open Question Leaf
set_option autoImplicit false

variable {X Y : Space → Space} {D H : Set Space} {a : Option ℝ} {γ η : ℝ → Space}
  {t : ℝ} {p : Space}

theorem no_extension (hY : AnalyticOnNhd ℝ Y sphere) (eq : EqOn X Y sphere)
    (hH : H ⊆ sphere) (hD : D ⊆ sphere) (disj : H ≠ D → Disjoint H D)
    (hi : (times a (some t)).Nonempty) (hg : RegularRun X H (times a (some t)) γ)
    (hm : Maximal X H (times a (some t)) γ) (hp : p ∈ sphere)
    (hl : Tendsto γ (𝓝[<] t) (𝓝 p)) (he : η t = p)
    (hh : ∀ᶠ u in 𝓝 t, HasDerivAt η (X (η u)) u ∧ X (η u) ≠ 0 ∧ η u ∈ D) : False := by
  obtain ⟨r,w,⟨hrt,htw⟩,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  have hv' : ∀ᶠ u in 𝓝[<] t, u ∈ times a (some t) := right_times hi
  obtain ⟨v,hv,hrv,hvt⟩ := (hv'.and (Ioo_mem_nhdsLT hrt)).exists
  have htail : Ioo v t ⊆ times a (some t) := after_sub hv
  have hprev : Icc v t ⊆ Ioo r w :=
    fun u hu => ⟨hrv.trans_le hu.1,hu.2.trans_lt htw⟩
  have hz (u) (hu : u ∈ times a (some t)) : γ u ∈ sphere := hH (hg u hu).2.2
  have hs (u) (hu : u ∈ times a (some t)) : HasDerivAt γ (Y (γ u)) u :=
    (hg u hu).1.congr_deriv (eq (hz _ hu))
  obtain ⟨ξ,hξv,hξt,hagree,hder⟩ := Speissegger.Endpoint.close hvt (fun u hu => hs u (htail hu))
    (hs _ hv).continuousAt.continuousWithinAt hl (hY _ (hz _ hv)).continuousAt (hY _ hp).continuousAt
  have hξ (u) (hu : u ∈ Icc v t) : COne.Solution Y ξ u := by
    have hmem : ξ u ∈ sphere := by
      rcases hu.1.eq_or_lt with rfl | hvu
      · rw [hξv]
        exact hz _ hv
      rcases hu.2.eq_or_lt with rfl | hut
      · rwa [hξt]
      rw [hagree ⟨hvu,hut⟩]
      exact hz _ (htail ⟨hvu,hut⟩)
    exact ⟨hder _ hu,(hY _ hmem).contDiffAt⟩
  have hη (u) (hu : u ∈ Icc v t) : COne.Solution Y η u := by
    obtain ⟨hd,_,hmem⟩ := hw (hprev hu)
    exact ⟨hd.congr_deriv (eq (hD hmem)),(hY _ (hD hmem)).contDiffAt⟩
  have hu := COne.Solution.uniqueOn ordConnected_Icc hξ hη (right_mem_Icc.mpr hvt.le)
    (hξt.trans he.symm)
  have agree : EqOn γ η (Ioo v t) :=
    fun _ h => (hagree h).symm.trans (hu (Ioo_subset_Icc_self h))
  have same : H = D := by
    by_contra hn
    obtain ⟨s,hs'⟩ := nonempty_Ioo.mpr hvt
    have h₁ := (hg _ (htail hs')).2.2
    rw [agree hs'] at h₁
    exact disjoint_left.mp (disj hn) h₁ (hw (hprev (Ioo_subset_Icc_self hs'))).2.2
  let ζ := fun u => if u < t then γ u else η u
  have hbefore : EqOn ζ γ (Iio t) := fun u h => ite_eq_left h
  have hafter : EqOn ζ η (Ioi v) := by
    intro u hvu
    by_cases h : u < t
    · exact (ite_eq_left h).trans (agree ⟨hvu,h⟩)
    exact ite_eq_right h
  let J := times a (some w)
  have hsub : times a (some t) ⊆ J :=
    fun _ h => ⟨h.1,(show _ < t from h.2).trans htw⟩
  have hreg : RegularRun X H J ζ := by
    intro u h
    rcases lt_or_ge u t with hut | htu
    · obtain ⟨hd,hg',hmem⟩ := hg u ⟨h.1,hut⟩
      rw [hbefore hut]
      exact ⟨hd.congr_of_eventuallyEq (eventually_of_mem (gt_mem_nhds hut) hbefore),hg',hmem⟩
    have hvu := hvt.trans_le htu
    obtain ⟨hd,hg',hmem⟩ := hw ⟨hrt.trans_le htu,h.2⟩
    rw [hafter hvu,same]
    exact ⟨hd.congr_of_eventuallyEq (eventually_of_mem (lt_mem_nhds hvu) hafter),hg',hmem⟩
  have hback := hm J ζ (times_open _ _) (times_ordered _ _) hsub (fun _ h => (hbefore h.2).symm) hreg
  have ht' : t ∈ J := by
    cases a with
    | none => exact ⟨mem_univ _,htw⟩
    | some a => exact ⟨(show a < v from hv.1).trans hvt,htw⟩
  exact lt_irrefl t (hback ht').2

end Speissegger.LeafGate
