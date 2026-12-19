module

public import SharpLN.SmoothTangent
public import SharpLN.SmoothLabels

@[expose] public section

/-!
# Simultaneous tests on tangent spaces

A label may depend on both the point and its tangent space.
A common sign family determines all labels of a fixed piece.
The labels are reevaluated whenever the dimension drops.
-/

namespace SharpLN.SmoothSA

open Set Function Filter FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

variable {m d D n : ℕ} {ι β : Type} {S : Set (Space m)}

abbrev Color (m : ℕ) (β : Type) := Space m → Submodule ℝ (Space m) → β

def PatternBudget (S : Set (Space m)) (g : Space m → β) (d : ℕ) : Prop :=
  ∃ p : Finset (Pol m), p.card ≤ d ∧ (∀ f ∈ p, f.totalDegree ≤ d) ∧
    ∀ x ∈ S, ∀ y ∈ S, SameSigns p x y → g x = g y

theorem PatternBudget.mono {g : Space m → β} (h : PatternBudget S g d) (hd : d ≤ D) : PatternBudget S g D := by
  obtain ⟨t,hn,he,hs⟩ := h
  exact ⟨t,hn.trans hd,fun f hf => (he f hf).trans hd,hs⟩

theorem PatternBudget.of_tests [Fintype ι] {p : Space m → ι → Prop}
    (h : ∀ i, SignBudget id {x | x ∈ S ∧ p x i} d) :
    PatternBudget S p (Fintype.card ι * d) := by
  classical
  choose t hn hd hs using h
  let u := Finset.univ.biUnion t
  have hu (i) : t i ⊆ u := fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  refine ⟨u,?_,?_,?_⟩
  · exact Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hn i)
  · intro f hf
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hf
    exact (hd i f hi).trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨i⟩))
  · intro x hx y hy he
    funext i
    apply propext
    have hh := hs i x y fun f hf => he f (hu i hf)
    exact ⟨fun hp => (hh.mp ⟨hx,hp⟩).2,fun hp => (hh.mpr ⟨hy,hp⟩).2⟩

theorem LabeledCover.determined {a : ℕ → ℕ} (ha : LabeledCover a) {g : Space m → β}
    (hs : SignBudget id S D) (hg : PatternBudget S g d) :
    ∃ n ≤ (D+d+2)^a m, ∃ c : Fin n → Patch m ((D+d+2)^a m),
      S = ⋃ i, (c i).source ∧ ∀ i x, x ∈ (c i).source → ∀ y ∈ (c i).source, g x = g y := by
  classical
  obtain ⟨p,hp,hpd,hps⟩ := hs
  obtain ⟨t,ht,htd,hts⟩ := hg
  have hcost (f) (hf : f ∈ p ∪ t) : f.totalDegree ≤ D+d := by
    rcases Finset.mem_union.mp hf with h | h
    · exact (hpd _ h).trans (Nat.le_add_right _ _)
    · exact (htd _ h).trans (Nat.le_add_left _ _)
  obtain ⟨n,hn,c,hc,he⟩ := ha m (D+d) (p ∪ t)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hp ht)) hcost
  let I := {i : Fin n // (c i).source ⊆ S}
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, (show Fintype.card I ≤ n from ?_).trans hn, fun i => c (e.symm i).val, ?_,?_⟩
  · simpa using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := hc x
      let j : I := ⟨i,fun y hy => (hps x y (fun f hf => he i x hi y hy f (Finset.mem_union_left _ hf))).mp hx⟩
      exact mem_iUnion.mpr ⟨e j,by simpa using hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (e.symm i).prop hi
  · intro i x hx y hy
    exact hts _ ((e.symm i).prop hx) _ ((e.symm i).prop hy)
      fun f hf => he _ x hx y hy f (Finset.mem_union_right _ hf)

def Patch.raise (P : Patch m d) (h : d ≤ D) : Patch m D :=
  { P with cost := budget_mono P.cost h, degree := fun i => (P.degree i).trans h }

theorem Patch.plane_eq (P : Patch m d) (T : Patch m D) (h : P.source ⊆ T.source)
    (hr : P.r ≤ T.r) {x : Space m} (hx : x ∈ P.source) : P.plane x = T.plane x := by
  apply Submodule.eq_of_le_of_finrank_le (P.plane_mono T h hx)
  have := P.dim hx
  have := T.dim (h hx)
  omega

def Patch.constant (P : Patch m d) (g : Color m β) : Prop :=
  ∀ x ∈ P.source, ∀ y ∈ P.source, g x (P.plane x) = g y (P.plane y)

def Colored (g : Color m β) (S : Set (Space m)) (D : ℕ) : Prop :=
  ∃ n ≤ D, ∃ c : Fin n → Patch m D, S = ⋃ i, (c i).source ∧ ∀ i, (c i).constant g

theorem Colored.mono {g : Color m β} (h : Colored g S d) (hd : d ≤ D) : Colored g S D := by
  obtain ⟨n,hn,c,hc,he⟩ := h
  exact ⟨n,hn.trans hd,fun i => (c i).raise hd,hc,he⟩

theorem Colored.single {g : Color m β} {P : Patch m d} (h : P.constant g) (hd : d ≤ D) (hD : 1 ≤ D) :
    Colored g P.source D :=
  ⟨1,hD,fun _ => P.raise hd,(iUnion_const P.source).symm,fun _ => h⟩

theorem Colored.combine {g : Color m β} {s : Fin n → Set (Space m)}
    (h : ∀ i, Colored g (s i) d) (hn : n*d ≤ D) (hd : d ≤ D) : Colored g (⋃ i, s i) D := by
  classical
  choose u hu c hc he using h
  let T := Σ i, Fin (u i)
  let f := Fintype.equivFin T
  have ht : Fintype.card T ≤ n*d := by
    simp only [T, Fintype.card_sigma, Fintype.card_fin]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  let C (j : T) := (c j.1 j.2).raise hd
  refine ⟨Fintype.card T,ht.trans hn,fun i => C (f.symm i),?_,fun i => he (f.symm i).1 (f.symm i).2⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [hc i] at hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    refine mem_iUnion.mpr ⟨f ⟨i,j⟩,?_⟩
    simpa [C,Patch.raise] using hj
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion_of_mem (f.symm i).1 ?_
    rw [hc]
    exact mem_iUnion_of_mem (f.symm i).2 hi

end
end SharpLN.SmoothSA
