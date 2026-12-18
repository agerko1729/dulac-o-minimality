module
public import StrataSource
public import StrataSphere
public import Speissegger.AnswerCells

/-! # Selecting regular cells and their transverse gates -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {X : Space → Space} {V : Plane → Plane} {K : Set (Set Plane)} {g : Set Plane → Bool}
  {H : Set Plane} {f : Plane → ℝ} {z : Plane}

theorem sign.weak (h : sign H f) : unchanging H f := by
  rcases h with h | h | h
  · exact .inr (fun _ k => (h _ k).le)
  · exact .inl (fun _ k => (h _ k).ge)
  exact .inl (fun _ k => (h _ k).le)

theorem sign.zero (h : sign H f) (hz : z ∈ H) (he : f z = 0) : ∀ y ∈ H, f y = 0 := by
  rcases h with h | h | h
  · exact ((h _ hz).ne he).elim
  · exact h
  exact ((h _ hz).ne' he).elim

theorem Planar.regular (h : Planar V K g) (hk : H ∈ K) (hz : z ∈ H) (hr : V z ≠ 0) :
    ∀ y ∈ H, V y ≠ 0 := by
  intro y hy he
  obtain ⟨_,_,hp,hq⟩ := h.2.2.2 _ hk
  exact hr (Prod.ext (hp.zero hy (congrArg Prod.fst he) z hz) (hq.zero hy (congrArg Prod.snd he) z hz))

theorem Shape.cylinder (hs : Shape V H false) : Cylindrical H := by
  cases hs with
  | arc hi hf _ => exact .graph hi (fun _ h => (hf.1 _ h).continuousAt.continuousWithinAt)
  | band hi hl hu hne _ =>
    exact .band hi (fun f e _ h => ((hl f e).1 _ h).continuousAt.continuousWithinAt)
      (fun f e _ h => ((hu f e).1 _ h).continuousAt.continuousWithinAt) hne
  | vertical p hi _ => exact .vertical p hi

theorem Planar.adapted (hx : AnalyticField X) (h : Planar (planeField X) K g) :
    Adapted X (⋃₀ selected (planeField X) K g true) (selected (planeField X) K g false) := by
  let S := selected (planeField X) K g
  have hf (b) : (S b).Finite := h.1.1.subset fun _ k => k.1
  have hd : Orders.Defined (Strata.over (planeField X)) (⋃₀ S true) := by
    let _ := (hf true).to_subtype
    rw [sUnion_eq_iUnion]
    exact .finite_iUnion fun i => (h.2.2.2 _ i.property.1).1
  refine ⟨described hx hd,hf _,?_⟩
  rintro H ⟨hk,_,he⟩
  obtain ⟨hn,hs,hp,hq⟩ := h.2.2.2 H hk
  rw [he] at hs
  refine ⟨described hx hn,?_,hs.cylinder.homeo,hp.weak,hq.weak⟩
  apply disjoint_left.mpr
  rintro z ⟨D,⟨hD,_,e⟩,hz⟩ hz'
  have k : D ≠ H := by rintro rfl; simp [he] at e
  exact disjoint_left.mp (h.1.2.2.2 D hD H hk k) hz hz'

theorem gate_spec {T : Set Plane} {p : Space} :
    p ∈ gates T (decide (X omitted ≠ 0)) ↔ (p = omitted ∧ X omitted ≠ 0) ∨ p ∈ liftPoint '' T := by
  by_cases h : X omitted = 0 <;> simp [gates,h]

theorem Planar.cover (hx : AnalyticField X) (h : Planar (planeField X) K g) :
    gates (⋃₀ selected (planeField X) K g true) (decide (X omitted ≠ 0)) ∪
      ⋃₀ interiors (selected (planeField X) K g false) = {p ∈ sphere | X p ≠ 0} := by
  apply Subset.antisymm
  · intro p hp
    rcases hp with hp | ⟨D,⟨H,hH,rfl⟩,z,hz,rfl⟩
    · rcases gate_spec.mp hp with ⟨rfl,hn⟩ | ⟨z,⟨H,hH,hz⟩,rfl⟩
      · exact ⟨north_mem,hn⟩
      exact ⟨Sphere.embed_mem _,(lift_regular hx _).mp (hH.2.1 _ hz)⟩
    exact ⟨Sphere.embed_mem _,(lift_regular hx _).mp (hH.2.1 _ hz)⟩
  rintro p ⟨hp,hn⟩
  by_cases he : p = omitted
  · exact .inl (gate_spec.mpr (.inl ⟨he,he ▸ hn⟩))
  obtain ⟨z,rfl⟩ : ∃ z, liftPoint z = p := ⟨position p,position_inv hp he⟩
  obtain ⟨H,hH,hz⟩ := (show z ∈ ⋃₀ K by rw [h.1.2.1]; exact mem_univ z)
  have hm := h.regular hH hz ((lift_regular hx z).mpr hn)
  cases e : g H with
  | true => exact .inl (gate_spec.mpr (.inr ⟨z,⟨H,⟨hH,hm,e⟩,hz⟩,rfl⟩))
  | false => exact .inr ⟨liftPoint '' H,⟨H,⟨hH,hm,e⟩,rfl⟩,z,hz,rfl⟩

end Speissegger.Strata
