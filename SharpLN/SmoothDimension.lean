module

public import SharpLN.SmoothCritical

@[expose] public section

/-!
# Dimension bounds using generic projections

A set has dimension less than k when its linear images
in dimensions at least k avoid a residual set. On smooth
semialgebraic pieces this agrees with tangent dimension.
-/

namespace SharpLN.SmoothSA

open Set Function Filter FiberDescent
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m k l D : ℕ} {S T : Set (Space m)} {a : ℕ → ℕ}

def DimLT (S : Set (Space m)) (k : ℕ) : Prop :=
  ∀ l, k ≤ l → ∀ L : Space m →L[ℝ] Space l, ∀ᵇ y, y ∉ L '' S

theorem DimLT.mono (h : DimLT S k) (hs : T ⊆ S) (hk : k ≤ l) : DimLT T l :=
  fun n hn L => (h n (hk.trans hn) L).mono fun _ hy he => hy (image_mono hs he)

theorem DimLT.union (h : DimLT S k) (h' : DimLT T k) : DimLT (S ∪ T) k := by
  intro n hn L
  rw [image_union]
  filter_upwards [h n hn L,h' n hn L] with y hy hy'
  exact not_or.mpr ⟨hy,hy'⟩

theorem DimLT.iUnion {ι : Type} [Finite ι] {s : ι → Set (Space m)}
    (h : ∀ i, DimLT (s i) k) : DimLT (⋃ i, s i) k := by
  intro n hn L
  rw [image_iUnion]
  filter_upwards [eventually_all.mpr (fun i => h i n hn L)] with y hy
  simpa using hy

theorem DimLT.empty (k : ℕ) : DimLT (∅ : Set (Space m)) k := by simp [DimLT]

theorem DimLT.zero (h : DimLT S 0) : S = ∅ := by
  let L : Space m →L[ℝ] Space 0 := 0
  obtain ⟨y,hy,_⟩ := (dense_of_mem_residual (h 0 le_rfl L)).exists_mem_open isOpen_univ univ_nonempty
  exact eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨x,hx,Subsingleton.elim _ _⟩

theorem Patch.dim_lt (P : Patch m D) (ha : SmoothCover a) (hq : QE) (hk : m < P.r+k) :
    DimLT P.source k := by
  intro n hn L
  filter_upwards [P.regular_projection L ha hq] with y hy
  rintro ⟨x,hx,hxy⟩
  have hd := LinearMap.finrank_le_finrank_of_surjective
    (f := (L.comp (P.plane x).subtypeL).toLinearMap) (hy x hx hxy)
  have hh : n ≤ Module.finrank ℝ (P.plane x) := by simpa [Space] using hd
  have := P.dim hx
  omega

theorem Patch.projected_interior (P : Patch m D) {x : Space m} (hx : x ∈ P.source) :
    ∃ L : Space m →L[ℝ] Space (Module.finrank ℝ (P.plane x)), (interior (L '' P.source)).Nonempty := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  let z : P.sourceE := ⟨e.symm x,hx⟩
  let A := fderiv ℝ (level P.polys) z.val
  let K := ContinuousLinearMap.id ℝ (E m)
  let k := Module.finrank ℝ (P.plane x)
  obtain ⟨_,s,hs⟩ := complete_rank A K (P.rank_E z.prop) (fun _ _ h => h) (P.dim hx)
  let J := (Minors.projection s).comp K
  have h₁ : ∀ᶠ y in 𝓝 z.val, level P.polys y = 0 → y ∈ P.sourceE :=
    (e.continuous.tendsto z.val).eventually (P.local_eq x hx)
  obtain ⟨g,_,_,hin,_,_⟩ := inverse_slice z (level P.polys) J (level_smooth _)
    (fun _ hu => P.zero _ hu) h₁ (complete_bijective A K s (P.dim hx) hs)
  let e' := EuclideanSpace.equiv (Fin k) ℝ
  let L := e'.toContinuousLinearMap.comp (J.comp e.symm.toContinuousLinearMap)
  let f := fun y => e'.symm y - J z.val
  have hf : Tendsto f (𝓝 (L x)) (𝓝 0) := by
    have he : f (L x) = 0 := by simp [f,L,z]
    exact he ▸ (e'.symm.continuous.sub continuous_const).tendsto (L x)
  refine ⟨L,L x,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hf.eventually hin] with y hy
  refine ⟨e (g (f y)),hy.1,?_⟩
  have h' : J (g (f y)) = e'.symm y := sub_left_injective hy.2
  simp [L,h']

theorem DimLT.patch (h : DimLT S k) (P : Patch m D) (hs : P.source ⊆ S)
    {x : Space m} (hx : x ∈ P.source) : Module.finrank ℝ (P.plane x) < k := by
  by_contra! hn
  obtain ⟨L,hL⟩ := P.projected_interior hx
  obtain ⟨y,hy,hy'⟩ := (dense_of_mem_residual (h _ hn L)).exists_mem_open isOpen_interior hL
  exact hy (image_mono hs (interior_subset hy'))

theorem SA.dimension (hs : SA (· ∈ S)) (ha : SmoothCover a) (hq : QE) : DimLT S (m+1) := by
  obtain ⟨d,n,c,hc⟩ := hs.patches ha
  rw [hc]
  exact DimLT.iUnion fun i => (c i).dim_lt ha hq (by omega)

end
end SharpLN.SmoothSA
