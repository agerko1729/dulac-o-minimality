module

public import SharpPfaffian.Geometry.Relative
public import SharpLN.FormulaSigns
public import SharpLN.SignRegions

@[expose] public section

/-!
# Sharp costs of arbitrary polynomial sign conditions

A Boolean combination can have an arbitrarily long description.
Use only the sign patterns that actually occur. Their number
is polynomial in the sign budget for fixed dimension.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set FiberDescent Delineation

set_option autoImplicit false

noncomputable section

variable {m n F D : ℕ} {A : Assignment}

theorem cost_union {ι : Type*} (s : Finset ι) (X : ι → Set (RealSpace m))
    (hm : m ≤ F) (h : ∀ i ∈ s, Cost A m (X i) F D) :
    Cost A m (⋃ i ∈ s, X i) F (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (cost_univ (A := A) (D := 0) hm).compl
  | @insert i t hi ih =>
    have hp := (h i (by simp)).union (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    simpa [hi,Nat.add_mul,add_comm] using hp

theorem cost_inter {ι : Type*} (s : Finset ι) (X : ι → Set (RealSpace m))
    (hm : m ≤ F) (h : ∀ i ∈ s, Cost A m (X i) F D) :
    Cost A m (⋂ i ∈ s, X i) F (s.card * D) := by
  simpa only [compl_iUnion,compl_compl] using
    (cost_union s (fun i => (X i)ᶜ) hm (fun i hi => (h i hi).compl)).compl

theorem cost_every {ι : Type*} [Fintype ι] (X : ι → RealSpace m → Prop)
    (hm : m ≤ F) (h : ∀ i, Cost A m {x | X i x} F D) :
    Cost A m {x | ∀ i, X i x} F (Fintype.card ι * D) := by
  have he : {x | ∀ i, X i x} = ⋂ i ∈ Finset.univ, {x | X i x} := by ext; simp
  rw [he]
  exact cost_inter Finset.univ _ hm (fun i _ => h i)

theorem exists_vector {p : RealSpace m → RealSpace n → Prop}
    (h : Cost A (m+n) {z | p (project (left m n) z) (project (right m n) z)} F D) :
    Cost A m {x | ∃ y, p x y} F D := by
  have he : {x | ∃ y, p x y} = Formula.front (Nat.le_add_right m n) ''
      {z | p (project (left m n) z) (project (right m n) z)} := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨join (x,y),by simpa using hy,left_join _ _⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,hz⟩
  rw [he]; exact Formula.project_many _ _ h

theorem cost_truth {s : Set (RealSpace m)} (h : Cost A m s F D) (p : Prop) :
    Cost A m {x | p ↔ x ∈ s} F D := by
  by_cases hp : p
  · simpa [hp] using h
  · simp only [hp,false_iff]; exact h.compl

private theorem region_cost {s : Finset (MvPolynomial (Fin m) ℝ)}
    (h : ListBound s D) (x : RealSpace m) :
    Cost A m (region s x) (m+1) (D * (2*(D+2))) := by
  let S (p : MvPolynomial (Fin m) ℝ) :=
    {y | (0 < MvPolynomial.eval x p ↔ 0 < MvPolynomial.eval y p) ∧
         (MvPolynomial.eval x p = 0 ↔ MvPolynomial.eval y p = 0)}
  have he : region s x = ⋂ p ∈ s, S p := by
    ext; simp only [mem_iInter]; rfl
  have hc (p) (hp : p ∈ s) : Cost A m (S p) (m+1) (2*(D+2)) := by
    have hd := h.degree p hp
    have h₁ := cost_truth (Formula.positive_cost (A := A) p) (0 < MvPolynomial.eval x p)
    have h₂ := cost_truth (Cost.poly (A := A) p) (MvPolynomial.eval x p = 0)
    exact (h₁.inter h₂).enlarge (by omega) (by omega)
  rw [he]
  exact (cost_inter s S (by omega) hc).enlarge le_rfl (Nat.mul_le_mul_right _ h.card)

theorem signs_cost {S : Set (RealSpace m)} (h : Signs S D) :
    Cost A m S (m+1) ((D+2)^(componentExponent m+3)) := by
  classical
  obtain ⟨s,hn,hd,he⟩ := h
  have hb : ListBound s D := ⟨hn,hd⟩
  obtain ⟨hf,hc⟩ := encard_le_coe_iff_finite_ncard_le.mp
    ((encard_le_encard (image_subset_range _ S)).trans (region_count hb))
  have hR : S = ⋃ T ∈ hf.toFinset, T := by
    ext x
    constructor
    · exact fun hx => mem_iUnion₂_of_mem (hf.mem_toFinset.mpr (mem_image_of_mem _ hx)) (reg_refl _ _)
    · intro hx
      obtain ⟨T,hT,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨y,hy,rfl⟩ := hf.mem_toFinset.mp hT
      exact (he y x hx).mp hy
  have ht (T) (hT : T ∈ hf.toFinset) : Cost A m T (m+1) (D * (2*(D+2))) := by
    obtain ⟨y,_,rfl⟩ := hf.mem_toFinset.mp hT
    exact region_cost hb y
  rw [hR]
  refine (cost_union hf.toFinset _ (by omega) ht).enlarge le_rfl ?_
  rw [← ncard_eq_toFinset_card _ hf, pow_add]
  exact Nat.mul_le_mul hc (by nlinarith [Nat.zero_le (D^3)])

end
end SharpLN.Triangular
