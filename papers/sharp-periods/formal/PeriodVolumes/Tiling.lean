module

public import PeriodVolumes.Signs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# An endpoint description of bounded one-dimensional sets

One closed hull per connected component suffices. Its interior
lies in the set. A degenerate interval accounts for an isolated
point, and its contribution to every integral is zero.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Line

variable {N k D : ℕ} {S : Set ℝ} {a b : RealSpace N}

structure Tiling (S : Set ℝ) (a b : RealSpace N) : Prop where
  order : ∀ i, a i ≤ b i
  inside : ∀ i, Ioo (a i) (b i) ⊆ S
  outside : S ⊆ ⋃ i, Icc (a i) (b i)
  disjoint : ∀ i j, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))

theorem tiling_exists (h : ENat.card (ConnectedComponents S) ≤ N)
    (hl : BddBelow S) (hu : BddAbove S) : ∃ a b : RealSpace N, Tiling S a b := by
  classical
  let T := ConnectedComponents S
  have : Finite T := by
    rcases finite_or_infinite T with hf | hi
    · exact hf
    · rw [ENat.card_eq_top_of_infinite] at h
      simp at h
  let _ := Fintype.ofFinite T
  have ht : Fintype.card T ≤ N := by
    simpa only [ENat.card_eq_coe_fintype_card,Nat.cast_le] using h
  let index (t : T) := ((Fintype.equivFin T) t).castLE ht
  have hi : Function.Injective index := (Fin.castLE_injective ht).comp (Fintype.equivFin T).injective
  let U (i : Fin N) := {x : ℝ | ∃ hx : x ∈ S, index (ConnectedComponents.mk (⟨x,hx⟩ : S)) = i}
  have hS (i) : U i ⊆ S := fun _ hx => hx.choose
  have hconn (i) (hne : (U i).Nonempty) : IsConnected (U i) := by
    obtain ⟨x,hx,hxi⟩ := hne
    let t : S := ⟨x,hx⟩
    have he : U i = Subtype.val '' connectedComponent t := by
      ext y
      constructor
      · rintro ⟨hy,hyi⟩
        have hm := hi (hyi.trans hxi.symm)
        exact ⟨⟨y,hy⟩,ConnectedComponents.coe_eq_coe'.mp hm,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.property,(congrArg index (ConnectedComponents.coe_eq_coe'.mpr hz)).trans hxi⟩
    rw [he]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  let a (i) := if (U i).Nonempty then sInf (U i) else 0
  let b (i) := if (U i).Nonempty then sSup (U i) else 0
  have hlo (i) : BddBelow (U i) := hl.mono (hS i)
  have hup (i) : BddAbove (U i) := hu.mono (hS i)
  have hout (i) : U i ⊆ Icc (a i) (b i) := by
    intro x hx
    have hne : (U i).Nonempty := ⟨x,hx⟩
    simp only [a,b,ite_eq_left hne]
    exact ⟨csInf_le (hlo i) hx,le_csSup (hup i) hx⟩
  have hin (i) : Ioo (a i) (b i) ⊆ U i := by
    by_cases hne : (U i).Nonempty
    · simp only [a,b,ite_eq_left hne]
      exact (hconn i hne).Ioo_csInf_csSup_subset (hlo i) (hup i)
    · simp [a,b,hne]
  refine ⟨a,b,?_,fun i => (hin i).trans (hS i),?_,?_⟩
  · intro i
    by_cases hne : (U i).Nonempty
    · obtain ⟨x,hx⟩ := hne
      exact (hout i hx).1.trans (hout i hx).2
    · simp [a,b,hne]
  · intro x hx
    let i := index (ConnectedComponents.mk (⟨x,hx⟩ : S))
    exact mem_iUnion_of_mem i (hout i ⟨hx,rfl⟩)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,hi⟩ := hin i hx
    obtain ⟨_,hj⟩ := hin j hy
    exact hij (hi.symm.trans hj)

theorem Tiling.almost (h : Tiling S a b) : S =ᵐ[volume] ⋃ i, Ioo (a i) (b i) := by
  have he : ∀ᵐ x : ℝ ∂volume, ∀ i, (x ∈ Ioo (a i) (b i) ↔ x ∈ Icc (a i) (b i)) :=
    eventually_all.mpr fun i => (Ioo_ae_eq_Icc (a := a i) (b := b i)).mono fun x hx => iff_of_eq hx
  filter_upwards [he] with x hx
  apply propext
  constructor
  · intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.outside hm)
    exact mem_iUnion_of_mem i ((hx i).mpr hi)
  · intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact h.inside i hi

theorem Tiling.integral (h : Tiling S a b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : ∀ x, HasDerivAt g (f x) x) :
    ∫ x in S, f x = ∑ i, (g (b i) - g (a i)) := by
  have hi (i : Fin N) : IntervalIntegrable f volume (a i) (b i) := hf.intervalIntegrable _ _
  have hj (i : Fin N) : IntegrableOn f (Ioo (a i) (b i)) := (hi i).1.mono_set Ioo_subset_Ioc_self
  rw [setIntegral_congr_set h.almost,integral_iUnion_fintype (fun _ => measurableSet_Ioo) h.disjoint hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (h.order i)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hi i)

def fiber (Q : Set (RealSpace (k+1))) (t : RealSpace k) : Set ℝ :=
  {x | Fin.snoc t x ∈ Q}

theorem fiber_components {Q : Set (RealSpace (k+1))} (h : Signs Q D) (t : RealSpace k) :
    ENat.card (ConnectedComponents (fiber Q t)) ≤ ((D+2)^4 : ℕ) := by
  have he : PolyMap (fun _ : RealSpace 1 => t) 1 :=
    ⟨fun i => MvPolynomial.C (t i), fun _ => by simp, fun _ _ => by simp⟩
  obtain ⟨s,hs,hb⟩ := h.pull (he.snoc 0 le_rfl) le_rfl
  rw [mul_one] at hb
  let e : ℝ ≃ₜ RealSpace 1 := {
    toFun := fun x _ => x
    invFun := fun x => x 0
    left_inv := fun _ => rfl
    right_inv := fun x => funext fun i => by rw [Fin.eq_zero i]
    continuous_toFun := continuous_pi fun _ => continuous_id
    continuous_invFun := continuous_apply 0 }
  have hc : SharpLN.FiberDescent.SignBudget e (fiber Q t) D :=
    ⟨s,hb.card,hb.degree,fun x y hxy => hs (e x) (e y) (fun p hp => (hxy p hp).1)⟩
  exact hc.polynomial_bound e

theorem fiber_tiling {Q : Set (RealSpace (k+1))} (h : Signs Q D) (t : RealSpace k)
    (hl : BddBelow (fiber Q t)) (hu : BddAbove (fiber Q t)) :
    ∃ a b : RealSpace ((D+2)^4), Tiling (fiber Q t) a b :=
  tiling_exists (fiber_components h t) hl hu

end Line

end SharpPeriods.Volumes
