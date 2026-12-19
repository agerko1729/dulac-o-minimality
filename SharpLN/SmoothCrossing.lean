module

public import SharpLN.SmoothSections
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Choosing transverse cuts

For a new wall, avoid the critical values on every
intersection of the old walls. Any infinite set of
permitted levels contains an allowable choice.
-/

namespace SharpLN.SmoothSA

open Set Filter Function Ordinary

noncomputable section

set_option autoImplicit false

variable {m d D : ℕ} {ι : Type} {a : ℕ → ℕ}

def offset (p : Pol m) (t : ℝ) := p - MvPolynomial.C t

theorem offset_degree (p : Pol m) (t : ℝ) : (offset p t).totalDegree ≤ p.totalDegree := by
  simpa [offset] using MvPolynomial.totalDegree_sub p (MvPolynomial.C t)

theorem offset_eval (p : Pol m) (t : ℝ) (x : Space m) :
    MvPolynomial.eval x (offset p t) = MvPolynomial.eval x p - t := by simp [offset]

theorem offset_gradient (p : Pol m) (t : ℝ) (x : Space m) : gradient (offset p t) x = gradient p x := by
  simp [offset,gradient]

namespace Patch

variable {P : Patch m d} {f : ι → Pol m} [Fintype ι]

theorem Crossing.cofinite (h : P.Crossing f) (ha : SmoothCover a) (hq : QE) (p : Pol m) :
    ∀ᶠ t in Filter.cofinite, ∀ x ∈ P.source, MvPolynomial.eval x p = t → ∃ v ∈ P.plane x,
      gradient p x v = 1 ∧ ∀ i, MvPolynomial.eval x (f i) = 0 → gradient (f i) x v = 0 := by
  classical
  let D := Finset.univ.sup fun i => (f i).totalDegree
  let e (s : Finset ι) := (Fintype.equivFin ↥s).symm
  let g (s : Finset ι) := f ∘ Subtype.val ∘ e s
  have hc (s : Finset ι) : P.Crossing (g s) := h.pullback (Subtype.val_injective.comp (e s).injective)
  have hd (s : Finset ι) (j) : (g s j).totalDegree ≤ D := Finset.le_sup (f := fun i => (f i).totalDegree)
    (Finset.mem_univ _)
  let T (s : Finset ι) := P.cut (g s) (hc s) (hd s)
  filter_upwards [eventually_all.mpr (fun s => (T s).regular_cofinite p ha hq)] with t ht x hx hp
  let s := Finset.univ.filter fun i => MvPolynomial.eval x (f i) = 0
  have hs (i) : i ∈ s ↔ MvPolynomial.eval x (f i) = 0 := by simp [s]
  have he : equations (g s) x = 0 := funext fun j => (hs _).mp (e s j).prop
  obtain ⟨v,hv,hp'⟩ := ht s x ⟨hx,he⟩ hp
  obtain ⟨hv',hv''⟩ := (P.cut_plane _ _ _ x v).mp hv
  refine ⟨v,hv',hp',fun i hi => ?_⟩
  simpa [g] using hv'' ((e s).symm ⟨i,(hs i).mpr hi⟩)

theorem Crossing.update [DecidableEq ι] (h : P.Crossing f) (ha : SmoothCover a) (hq : QE)
    (i : ι) (p : Pol m) : ∀ᶠ t in Filter.cofinite, P.Crossing (Function.update f i (offset p t)) := by
  filter_upwards [h.cofinite ha hq p] with t ht x hx w
  obtain ⟨v,hv,hv'⟩ := h x hx w
  by_cases he : MvPolynomial.eval x p = t
  · obtain ⟨u,hu,hp',hf'⟩ := ht x hx he
    let z := w i - gradient p x v
    refine ⟨v + z • u,(P.plane x).add_mem hv ((P.plane x).smul_mem z hu),fun j hj => ?_⟩
    by_cases hj' : j = i
    · subst j
      simp [offset_gradient,map_add,map_smul,hp',z]
    · simp only [Function.update_of_ne hj'] at hj ⊢
      simp [hv' j hj,hf' j hj]
  · refine ⟨v,hv,fun j hj => ?_⟩
    have hj' : j ≠ i := by rintro rfl; simp [offset_eval,sub_eq_zero,he] at hj
    simp only [Function.update_of_ne hj'] at hj ⊢
    exact hv' j hj

theorem Crossing.choose (h : P.Crossing f) (ha : SmoothCover a) (hq : QE)
    (s : Finset ι) (p : ι → Pol m) (U : ι → Set ℝ) (hU : ∀ i ∈ s, (U i).Infinite) :
    ∃ g, P.Crossing g ∧ (∀ i ∈ s, ∃ t ∈ U i, g i = offset (p i) t) ∧ ∀ i ∉ s, g i = f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f,h,by simp,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hg',hg''⟩ := ih fun j hj => hU j (Finset.mem_insert_of_mem hj)
    have hh := hg.update ha hq i (p i)
    obtain ⟨t,ht,ht'⟩ := ((hU i (Finset.mem_insert_self _ _)).frequently_cofinite.and_eventually hh).exists
    refine ⟨_,ht',?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨t,ht,by simp⟩
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      simpa [hji] using hg' j hj
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      simp [hj.1,hg'' j hj.2]

end Patch
end
end SharpLN.SmoothSA
