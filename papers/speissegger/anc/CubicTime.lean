module
public import CubicQuestion
public import Speissegger.Recovery.Time
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Function Filter Topology
namespace Speissegger.Cubic
open Question
open FamilyQuestion (Segment)

variable {X Y : Plane → Plane} {U H : Set Plane} {γ : ℝ → Plane} {T : ℝ}
  {c : Plane → ℝ}

/-- Positive time change on the closed segment, preserving open interior tests. -/
theorem changeSpeed (hs : Segment X H U γ T)
    (hc : ContinuousOn c U) (hp : ∀ t ∈ Icc 0 T, 0 < c (γ t))
    (he : ∀ t ∈ Icc 0 T, Y (γ t) = c (γ t) • X (γ t)) :
    ∃ S η, Segment Y H U η S ∧ η 0 = γ 0 ∧ η S = γ T := by
  obtain ⟨ht,hd,hn,hh,hu⟩ := hs
  have hγ : ContinuousOn γ (Icc 0 T) := fun t hm => (hd t hm).continuousAt.continuousWithinAt
  obtain ⟨r,S,hS,h₀,h₁,hr⟩ := Recovery.finite_clock ht (hc.comp hγ hu) hp
  have hm : StrictMonoOn r (Icc 0 S) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 S)
      (fun u h => (hr u h).2.continuousAt.continuousWithinAt)
    intro u h
    have ht' := interior_subset h
    rw [(hr u ht').2.deriv]
    exact hp _ (hr u ht').1
  refine ⟨S,γ ∘ r,⟨hS,?_,?_,?_,?_⟩,by simp [h₀],by simp [h₁]⟩
  · intro u h
    obtain ⟨hi,hdu⟩ := hr u h
    exact ((hd _ hi).scomp u hdu).congr_deriv (he _ hi).symm
  · intro u h
    have hi := (hr _ h).1
    change Y (γ (r u)) ≠ 0
    rw [he _ hi]
    exact smul_ne_zero (hp _ hi).ne' (hn _ hi)
  · intro u h
    have hi := Ioo_subset_Icc_self h
    have hlt := hm (left_mem_Icc.mpr hS.le) hi h.1
    have hgt := hm hi (right_mem_Icc.mpr hS.le) h.2
    rw [h₀] at hlt
    rw [h₁] at hgt
    exact hh _ ⟨hlt,hgt⟩
  exact fun u h => hu _ (hr u h).1

theorem hit_speed (hc : ContinuousOn c U) (hp : ∀ z ∈ U, 0 < c z)
    (he : ∀ z ∈ U, Y z = c z • X z) {δ h k : ℝ} (hh : hit X δ U h k) :
    hit Y δ U h k := by
  obtain ⟨hx,hy,T,γ,hs,h₀,h₁⟩ := hh
  have hu := hs.2.2.2.2
  obtain ⟨S,η,hseg,hx',hy'⟩ := changeSpeed hs hc (fun t ht => hp _ (hu t ht))
    (fun t ht => he _ (hu t ht))
  exact ⟨hx,hy,S,η,hseg,hx'.trans h₀,hy'.trans h₁⟩

theorem factor_cont (s : Bool) (ε : ℝ) : Continuous (factor s ε) := by
  cases s
  · exact continuous_const.add ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  exact ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2)).add
    continuous_const

theorem factor_pos (s : Bool) {ε : ℝ} (hε : 0 < ε) (z : Plane) : 0 < factor s ε z := by
  cases s <;> dsimp [factor,normSq] <;> positivity

theorem hit_iff (s : Bool) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (D : Set Plane) (h k : ℝ) :
    hit (field s ε) δ D h k ↔ hit (Boundary.velocity ε) δ D h k := by
  have hc := (factor_cont s ε).continuousOn (s := D)
  have hp := factor_pos s hε
  refine ⟨hit_speed (hc.inv₀ (fun z _ => (hp z).ne'))
    (fun z _ => inv_pos.mpr (hp z)) ?_,hit_speed hc (fun z _ => hp z) (fun _ _ => rfl)⟩
  intro z _
  exact (inv_smul_smul₀ (hp z).ne' _).symm

end Speissegger.Cubic
