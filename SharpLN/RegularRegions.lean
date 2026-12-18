module

public import SharpLN.TriangularRank

/-!
# Regular presentation of each sign region

The defining tuple is selected from the sign list. It is fixed
on the entire region and has independent rows at every point.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set Filter SmoothSA MvPolynomial Function
open scoped Topology

noncomputable section

variable {n r D : ℕ} {t : Finset (Pol n)} {s : Finset (Pol (n+1))}

def RegularEquations (t : Finset (Pol n)) (x : Space n) : Prop :=
  ∃ (r : ℕ) (p : Fin r → Pol n), (∀ i, p i ∈ t) ∧ ∀ y ∈ region t x,
    equations p y = 0 ∧ Surjective (fderiv ℝ (equations p) y) ∧
      ∀ᶠ z in 𝓝 y, equations p z = 0 → z ∈ region t x

private theorem nearby {B : Set (Space n)} {x : Space (n+1)} (hx : Fin.init x ∈ B)
    {P : Space n → ℝ → Prop}
    (h : ∀ᶠ z : B × ℝ in 𝓝 (⟨Fin.init x,hx⟩, x (Fin.last n)), P z.1.val z.2) :
    ∀ᶠ y : Space (n+1) in 𝓝 x, Fin.init y ∈ B → P (Fin.init y) (y (Fin.last n)) := by
  let a : B := ⟨Fin.init x,hx⟩
  obtain ⟨U,hU,V,hV,he⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨W,hW,hsub⟩ := (mem_nhds_subtype B a U).mp hU
  filter_upwards [((initMap n).continuous.tendsto x) hW,
    ((continuous_apply (Fin.last n)).tendsto x) hV] with y hw hv hy
  exact he (a := (⟨Fin.init y,hy⟩, y (Fin.last n))) ⟨hsub hw,hv⟩

theorem tower_mem {z w : Space (n+1)} :
    w ∈ region (tower s D t) z ↔ Fin.init w ∈ region t (Fin.init z) ∧
      profile (lifting s D) (Fin.init z) (z (Fin.last n)) (Fin.init w) (w (Fin.last n)) := by
  simpa only [Fin.snoc_init_self] using (tower_iff (s := s) (t := t) (D := D)
    (x := Fin.init z) (u := z (Fin.last n)) (y := Fin.init w) (v := w (Fin.last n)))

theorem eval_flat (p : Family (Fin n)) (x : Space (n+1)) :
    eval x (flatten p) = (fiber p (Fin.init x)).eval (x (Fin.last n)) := by
  simpa only [Fin.snoc_init_self] using flatten_eval p (Fin.init x) (x (Fin.last n))

theorem tower_regular (hs : ListBound s D) (ht : project (lifting s D) (D+1) ⊆ t)
    (he : ∀ x, RegularEquations t x) (z : Space (n+1)) : RegularEquations (tower s D t) z := by
  let P := lifting s D
  let B := region t (Fin.init z)
  let H := on_region hs ht (Fin.init z)
  have hP := lifting_full hs.degree
  obtain ⟨r,p,hpm,hp⟩ := he (Fin.init z)
  have hi : ∀ i, raise p i ∈ tower s D t := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hpm i))
  by_cases hz : z (Fin.last n) ∈ realRoots P (Fin.init z)
  · obtain ⟨q,hq,h₀,h₁⟩ := hP.pivot hz
    refine ⟨r+1,addRow p q,?_,fun y hy => ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [addRow,Fin.snoc_last]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
      · simpa only [addRow,Fin.snoc_castSucc] using hi k
    obtain ⟨hb,hf⟩ := tower_mem.mp hy
    obtain ⟨hpy,hr,hnear⟩ := hp _ hb
    have hzy := (hf q hq).2.mp h₀
    have hry := (hf _ (hP.der _ hq)).2.not.mp h₁
    refine ⟨addRow_zero.mpr ⟨hpy, by rwa [eval_flat]⟩, addRow_rank p q y hr hry, ?_⟩
    have hh := H.equation (x := (⟨Fin.init y,hb⟩ : B)) (t := y (Fin.last n)) hq hzy hry
    have hl := nearby (x := y) hb (P := fun a b => (fiber q a).eval b = 0 →
      profile P (Fin.init y) (y (Fin.last n)) a b) hh
    filter_upwards [((initMap n).continuous.tendsto y).eventually hnear, hl] with w hw hw' hzero
    obtain ⟨h₁,h₂⟩ := addRow_zero.mp hzero
    rw [eval_flat] at h₂
    exact tower_mem.mpr ⟨hw h₁, hf.trans (hw' (hw h₁) h₂)⟩
  · refine ⟨r,raise p,hi,fun y hy => ?_⟩
    obtain ⟨hb,hf⟩ := tower_mem.mp hy
    obtain ⟨hpy,hr,hnear⟩ := hp _ hb
    refine ⟨(raised p y).trans hpy, raised_rank p y hr, ?_⟩
    have hn : y (Fin.last n) ∉ realRoots P (Fin.init y) := by
      intro he
      obtain ⟨q,hq,h₀,h₁⟩ := realRoots_iff.mp he
      apply hz
      refine realRoots_iff.mpr ⟨q,hq,?_,(hf q hq).2.mpr h₁⟩
      have hh := (H.single _ hq).null ⟨Fin.init z, reg_refl _ _⟩ ⟨Fin.init y,hb⟩
      simpa [specialize_eq] using hh.not.mpr (by simpa [specialize_eq] using h₀)
    have hh := H.fixed (x := (⟨Fin.init y,hb⟩ : B)) (s := y (Fin.last n)) hn
    have hl := nearby (x := y) hb (P := profile P (Fin.init y) (y (Fin.last n))) hh
    filter_upwards [((initMap n).continuous.tendsto y).eventually hnear, hl] with w hw hw' hzero
    rw [raised] at hzero
    exact tower_mem.mpr ⟨hw hzero, hf.trans (hw' (hw hzero))⟩

theorem Cylindrical.regular {t : Finset (Pol n)} (h : Cylindrical t) :
    ∀ x, RegularEquations t x := by
  induction h with
  | point s =>
    intro x
    refine ⟨0,Fin.elim0,fun i => i.elim0,fun y _ => ⟨Subsingleton.elim _ _,?_,?_⟩⟩
    · exact fun _ => ⟨0, Subsingleton.elim _ _⟩
    · exact Eventually.of_forall fun z _ => by rw [Subsingleton.elim z x]; exact reg_refl s x
  | step hs ht _ ih => exact tower_regular hs ht ih

end
end SharpLN.Delineation
