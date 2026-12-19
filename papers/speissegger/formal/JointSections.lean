module

public import UniformProof

/-! # Gates and regular cells in the family on the sphere -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open FamilyQuestion (fibre)

variable {v : Space → Space} {K : Set (Set Plane)} {g₀ : Set Plane → Bool}

/-- The regular-locus assertion only needs tangency, even if the
field is not analytic. -/
theorem tangent_cover (ht : ∀ p ∈ sphere, dot p (v p) = 0) (h : Planar (planeField v) K g₀) :
    start v K g₀ ∪ ⋃₀ through v K g₀ = {p ∈ sphere | v p ≠ 0} := by
  have hr (z) : planeField v z ≠ 0 ↔ v (liftPoint z) ≠ 0 := by
    rw [Example.ordinary_velocity]
    exact not_congr (Sphere.velocity_zero (ht _ (Sphere.embed_mem z)))
  apply Subset.antisymm
  · rintro p (hp | ⟨_,⟨H,hH,rfl⟩,z,hz,rfl⟩)
    · rcases gate_spec.mp hp with ⟨rfl,hn⟩ | ⟨z,⟨H,hH,hz⟩,rfl⟩
      · exact ⟨north_mem,hn⟩
      exact ⟨Sphere.embed_mem _,(hr _).mp (hH.2.1 _ hz)⟩
    exact ⟨Sphere.embed_mem _,(hr _).mp (hH.2.1 _ hz)⟩
  rintro p ⟨hp,hn⟩
  by_cases he : p = omitted
  · exact .inl (gate_spec.mpr (.inl ⟨he,he ▸ hn⟩))
  obtain ⟨z,rfl⟩ : ∃ z, liftPoint z = p := ⟨position p,position_inv hp he⟩
  obtain ⟨H,hH,hz⟩ := (show z ∈ ⋃₀ K by rw [h.1.2.1]; exact mem_univ z)
  have hm := h.regular hH hz ((hr z).mpr hn)
  cases e : g₀ H with
  | true => exact .inl (gate_spec.mpr (.inr ⟨z,⟨H,⟨hH,hm,e⟩,hz⟩,rfl⟩))
  | false => exact .inr ⟨liftPoint '' H,⟨H,⟨hH,hm,e⟩,rfl⟩,z,hz,rfl⟩

theorem avoids (h : Planar (planeField v) K g₀) {D : Set Space}
    (hd : D ∈ through v K g₀) : Disjoint (start v K g₀) D := by
  obtain ⟨H,⟨hH,_,e⟩,rfl⟩ := hd
  apply lift_disjoint
  apply disjoint_left.mpr
  rintro z ⟨T,⟨hT,_,e'⟩,hz⟩ hz'
  have hn : T ≠ H := by rintro rfl; simp [e] at e'
  exact disjoint_left.mp (h.1.2.2.2 T hT H hH hn) hz hz'

variable {A : Type} {m : ℕ} {X : A × Space → Space}
  {W : Fin m → Set (A × Plane)} {g : A → Set Plane → Bool}

theorem piece_shape {i : Fin m} {a : A} (h : Planar (planeField (atParam X a)) (cells W a) (g a)) :
    piece X W g false i a = ∅ ∨ Nonempty (ℝ ≃ₜ piece X W g false i a) ∨
      Nonempty (Plane ≃ₜ piece X W g false i a) := by
  rcases (piece X W g false i a).eq_empty_or_nonempty with he | hn
  · exact .inl he
  have hm := piece_mem hn
  rw [piece_eq hm]
  have hs := (h.2.2.2 _ hm.1).2.1
  rw [hm.2.2] at hs
  rcases hs.cylinder.homeo with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact .inr (.inr ⟨e.trans (lift_homeo _)⟩)
  exact .inr (.inl ⟨e.trans (lift_homeo _)⟩)

theorem start_iff (a : A) (p : Space) :
    p ∈ start (atParam X a) (cells W a) (g a) ↔
      (p = omitted ∧ X (a,omitted) ≠ 0) ∨ ∃ i, p ∈ piece X W g true i a := by
  rw [start,gate_spec]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨z,⟨H,hH,hz⟩,he⟩
    obtain ⟨i,rfl⟩ := hH.1.2
    exact ⟨i,hH.2.1,hH.2.2,z,hz,he⟩
  rintro ⟨i,hi⟩
  obtain ⟨z,hz,he⟩ := hi.2.2
  exact ⟨z,⟨_,piece_mem ⟨p,hi⟩,hz⟩,he⟩

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem start_named (hx : Defined L (graph (univ ×ˢ sphere) X))
    (h : Uniform L (fun w => planeField (atParam X w.1) w.2) W g) :
    Defined L (family fun a => start (atParam X a) (cells W a) (g a)) := by
  let p := Orders.Map.var (L := L) (X := A × Space)
  have ho : Defined L {w : A × Space | X (w.1,omitted) = 0} := by
    have hm := ((p.fst.pair (.const omitted)).pair (.const (0:Space))).test hx
    convert hm using 1
    ext w
    exact ⟨fun k => ⟨⟨mem_univ _,north_mem⟩,k⟩,And.right⟩
  have he : (family fun a => start (atParam X a) (cells W a) (g a)) =
      {w : A × Space | w.2 = omitted ∧ X (w.1,omitted) ≠ 0} ∪ ⋃ i, family (piece X W g true i) := by
    ext w
    simp only [family,mem_ofPred_eq,mem_union,mem_iUnion,start_iff]
  rw [he]
  exact ((p.snd.eq (.const omitted)).inter ho.compl).union
    (.finite_iUnion fun i => piece_named (chart_named hx) h true i)

end Speissegger.Strata.Family
