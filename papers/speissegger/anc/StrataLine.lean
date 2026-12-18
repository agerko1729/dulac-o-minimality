module
public import StrataQuestion
public import AlgebraicIntervals

/-! # Intervals between a finite set of cuts -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
open AlgebraicSections (band rank cuts)
set_option autoImplicit false

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  {E I J : Set ℝ}

def breaks (S : Set ℝ) := (S \ interior S) ∪ (Sᶜ \ interior Sᶜ)

def intervals (E : Set ℝ) := {I | I.Nonempty ∧ I ∈ range (band Eᶜ)}

theorem cut_subset (E : Set ℝ) : cuts Eᶜ ⊆ E := by
  simp only [cuts,compl_compl]
  exact sdiff_subset

theorem intervals_finite (h : E.Finite) : (intervals E).Finite := by
  apply ((finite_Iic E.ncard).image (band Eᶜ)).subset
  rintro _ ⟨⟨x,hx⟩,n,rfl⟩
  exact ⟨n,hx.2 ▸ ncard_le_ncard (inter_subset_left.trans (cut_subset E)) h,rfl⟩

theorem intervals_open (h : E.Finite) (hi : I ∈ intervals E) : openInterval I := by
  obtain ⟨hne,n,rfl⟩ := hi
  exact ⟨AlgebraicSections.band_open h.isClosed.isOpen_compl n,
    AlgebraicSections.band_interval h.isClosed.isOpen_compl (h.subset (cut_subset E)) n,hne⟩

theorem intervals_sub (hi : I ∈ intervals E) : I ⊆ Eᶜ := by
  obtain ⟨_,n,rfl⟩ := hi
  exact fun _ h => h.1

theorem intervals_cover {x : ℝ} (hx : x ∉ E) : ∃ I ∈ intervals E, x ∈ I := by
  let n := rank (cuts Eᶜ) x
  have h : x ∈ band Eᶜ n := ⟨hx,rfl⟩
  exact ⟨band Eᶜ n,⟨⟨x,h⟩,n,rfl⟩,h⟩

theorem intervals_unique (h : I ∈ intervals E) (k : J ∈ intervals E) {x : ℝ}
    (hi : x ∈ I) (hj : x ∈ J) : I = J := by
  obtain ⟨_,n,rfl⟩ := h
  obtain ⟨_,m,rfl⟩ := k
  rw [hi.2.symm.trans hj.2]

theorem intervals_touch (h : E.Finite) (hi : I ∈ intervals E) (hj : J ∈ intervals E)
    {x : ℝ} (hx : x ∈ I) (hk : x ∈ closure J) : I = J := by
  obtain ⟨y,hy,hz⟩ := mem_closure_iff.mp hk I (intervals_open h hi).1 hx
  exact intervals_unique hi hj hy hz

theorem finite_named {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S : Set X} (h : S.Finite) : Defined L S := by
  let _ := h.to_subtype
  have he : S = ⋃ x : S, {x.val} := by ext x; simp
  rw [he]
  exact .finite_iUnion fun _ => .singleton _

theorem intervals_named (h : E.Finite) (hi : I ∈ intervals E) : Defined L I := by
  obtain ⟨_,n,rfl⟩ := hi
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : Defined L (q ⁻¹' Eᶜ) := (finite_named h).compl.pull q
  exact (AlgebraicSections.band_named hu (fun _ => h.subset (cut_subset E)) n).fibre 0

theorem agrees {S : Set ℝ} (h : I.OrdConnected) (he : ∀ x ∈ I, x ∉ breaks S)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hm : x ∈ S) : y ∈ S := by
  have hs : I ⊆ interior S ∪ interior Sᶜ := by
    intro z hz
    by_cases ht : z ∈ S
    · left
      by_contra k
      exact he _ hz (.inl ⟨ht,k⟩)
    right
    by_contra k
    exact he _ hz (.inr ⟨ht,k⟩)
  by_contra hn
  obtain ⟨z,_,h₁,h₂⟩ := h.isPreconnected _ _ isOpen_interior isOpen_interior hs
    ⟨x,hx,(hs hx).resolve_right (fun h' => interior_subset h' hm)⟩
    ⟨y,hy,(hs hy).resolve_left (fun h' => hn (interior_subset h'))⟩
  exact interior_subset h₂ (interior_subset h₁)

end Speissegger.Strata
