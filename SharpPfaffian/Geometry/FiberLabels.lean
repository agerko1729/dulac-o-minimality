module

public import SharpPfaffian.Geometry.SelectedOpen
public import SharpPfaffian.Geometry.Incidence
public import SharpLN.RankStrata

@[expose] public section

/-!
# Constancy of selected labels above a base cell

A label present at a given parameter remains present nearby:
take the continuous section of its cell and use openness
of the selected set. One common label propagates all the
others if the fiber incidences are unchanged. This gives
a locally constant choice on the base cell.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n p : ℕ} {ι : Type*} [Finite ι]

def firstBlock (h : p ≤ n) := linearProject (Fin.castLEEmb h)

theorem firstBlock_eq (h : p ≤ n) : ⇑(firstBlock h) = front h := rfl

def incidence (h : p ≤ n) (Z W : Set (RealSpace n)) :=
  {x | (vertical (front h) Z x ∩ closure (vertical (front h) W x)).Nonempty}

theorem fiber_labels {C : ι → Set (RealSpace n)} {E : Set (RealSpace n)} {B : Set (RealSpace p)}
    {g : RealSpace p → RealSpace n} (hp : p ≤ n)
    (hc : ∀ i, CellShape (C i)) (hE : E = ⋃ i, C i) (hb : IsConnected B)
    (hg : ∀ x ∈ B, g x ∈ vertical (front hp) E x)
    (ho : IsOpen (selected (firstBlock hp) E g))
    (hi : ∀ x ∈ B, ∀ y ∈ B, ∀ i j, x ∈ incidence hp (C i) (C j) → y ∈ incidence hp (C i) (C j)) :
    ∀ i, C i ∩ front hp ⁻¹' B ⊆ selected (firstBlock hp) E g ∨
      Disjoint (C i ∩ front hp ⁻¹' B) (selected (firstBlock hp) E g) := by
  classical
  let π := firstBlock hp
  let Z := selected π E g
  let S x i := vertical π (C i) x
  let V x := vertical π Z x
  let mark x i := (S x i ∩ V x).Nonempty
  have he (x) : vertical π E x = ⋃ i, S x i := by rw [hE]; exact iUnion_inter _ _
  have hs (x) (i) : S x i ⊆ vertical π E x := by rw [he]; exact subset_iUnion _ _
  have hm (x) (i) (h : mark x i) : S x i ⊆ Z :=
    selected_of_slice (cell_vertical (hc i) hp x) (hs x i)
      (h.mono (inter_subset_inter_right _ inter_subset_left))
  have hprop (x y) (hx : x ∈ B) (hy : y ∈ B) (k) (hk : mark x k) (hk' : mark y k) :
      ∀ i, mark x i → mark y i := by
    have hcon : IsPreconnected (V x) := by
      unfold V Z; rw [selected_vertical]; exact isPreconnected_connectedComponentIn
    have hcov : V x ⊆ ⋃ i, S x i := by
      rw [← he]
      exact inter_subset_inter_left _ (selected_sub _ _ _)
    refine propagate_incidence hcon hcov (fun i => cell_vertical (hc i) hp y) ?_ (hi x hx y hy) hk hk'
    intro A hA ha hne
    have hss : A ⊆ vertical π E y := by rw [he]; exact ha
    have hz := selected_of_slice hA hss (hne.mono (inter_subset_inter_right _ inter_subset_left))
    exact fun _ h => ⟨hz h,(hss h).2⟩

  have hlocal (x) (hx : x ∈ B) : ∀ᶠ y in 𝓝[B] x, ∀ i, mark x i ↔ mark y i := by
    have hg' : g x ∈ vertical π E x := hg x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (he x ▸ hg')
    have hk' : mark x k := ⟨g x,hk,selected_point hg',hg'.2⟩
    have hsub : B ⊆ front hp '' C k := by
      intro y hy
      obtain ⟨w,hw,_⟩ := hi x hx y hy k k ⟨g x,hk,subset_closure hk⟩
      exact ⟨w,hw.1,hw.2⟩
    obtain ⟨_,t,ht,hsec⟩ := cell_front (hc k) hp hsub hb
    have htx : t x ∈ Z := hm x k hk' (hsec _ hx)
    filter_upwards [self_mem_nhdsWithin,(ht x hx) (ho.mem_nhds htx)] with y hy hty
    have hk'' : mark y k := ⟨t y,hsec y hy,hty,(hsec y hy).2⟩
    exact fun i => ⟨hprop x y hx hy k hk' hk'' i,hprop y x hy hx k hk'' hk' i⟩
  intro i
  let b : RealSpace p → ℕ := fun x => if mark x i then 1 else 0
  have hb' : ContinuousOn b B := by
    intro x hx
    have hconst : (fun _ => b x) =ᶠ[𝓝[B] x] b := by
      filter_upwards [hlocal x hx] with y hy
      simp only [b,hy i]
    exact tendsto_const_nhds.congr' hconst
  by_cases h : Disjoint (C i ∩ front hp ⁻¹' B) Z
  · exact Or.inr h
  left
  obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := Set.not_disjoint_iff_nonempty_inter.mp h
  have hmk : mark (front hp z) i := ⟨z,⟨hz,rfl⟩,hz'',rfl⟩
  intro w hw
  have hconst := hb.2.constant hb' hz' hw.2
  have hh : mark (front hp w) i := by
    by_contra hn
    simp [b,hmk,hn] at hconst
  exact hm _ _ hh ⟨hw.1,rfl⟩

end
end SharpLN.Triangular
