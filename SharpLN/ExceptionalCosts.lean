module

public import SharpLN.TestWindows
public import SharpLN.CellFrontier

@[expose] public section

/-!
# Costs and genericity of the regular loci (§9.3)

The qualitative argument tests countably many real
intervals. The effective estimate only charges for
a fixed formula on the original finite-fiber relation.
-/

namespace SharpLN.Presentation.HeightTest

open LN Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {A : Assignment} {s : RealSpace n → Finset ℝ} {x : RealSpace n}

private theorem interval_test {P : Set ℝ → Prop} (h : ∀ U V, U ⊆ V → P V → P U) {t : ℝ} :
    (∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ P V) ↔ ∃ a b, t ∈ Ioo a b ∧ P (Ioo a b) := by
  constructor
  · rintro ⟨V,hv,ht,hp⟩
    obtain ⟨a,b,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.mem_nhds ht)
    exact ⟨a,b,h₁,h _ _ h₂ hp⟩
  · rintro ⟨a,b,ht,hp⟩; exact ⟨_,isOpen_Ioo,ht,hp⟩

private theorem hit_mono {U V : Set ℝ} (h : U ⊆ V) : windowHit s U ⊆ windowHit s V :=
  fun _ ⟨u,hu,hv⟩ => ⟨u,hu,h hv⟩

private theorem double_mono {U V : Set ℝ} (h : U ⊆ V) :
    windowDouble s U ⊆ windowDouble s V :=
  fun _ hd hu => hd (fun _ a _ b => hu ⟨a.1,h a.2⟩ ⟨b.1,h b.2⟩)

private theorem regular_test : RegularHeight s x ↔
    (∀ t, t ∈ s x ∨ ∃ a b, t ∈ Ioo a b ∧ ∀ᶠ y in 𝓝 x, y ∉ windowHit s (Ioo a b)) ∧
    (∀ t, t ∉ s x ∨ ∃ a b, t ∈ Ioo a b ∧ ∀ᶠ y in 𝓝 x, y ∉ windowDouble s (Ioo a b)) ∧
    (∀ t, t ∉ s x ∨ ¬ ∃ a b, t ∈ Ioo a b ∧ ¬ ∀ᶠ y in 𝓝 x, y ∈ windowHit s (Ioo a b)) := by
  constructor
  · intro hr
    refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
    · by_cases ht : t ∈ s x
      · exact .inl ht
      right
      exact (interval_test (P := fun U => ∀ᶠ y in 𝓝 x, y ∉ windowHit s U)
        (fun _ _ h hp => hp.mono fun _ hh hu => hh (hit_mono h hu))).mp (hr.avoid t ht)
    · by_cases ht : t ∈ s x
      · right
        exact (interval_test (P := fun U => ∀ᶠ y in 𝓝 x, y ∉ windowDouble s U)
          (fun _ _ h hp => hp.mono fun _ hh hu => hh (double_mono h hu))).mp (hr.isolate t ht)
      · exact .inl ht
    · by_cases ht : t ∈ s x
      · right
        rintro ⟨a,b,hh,hn⟩; exact hn (hr.persist t ht _ isOpen_Ioo hh)
      · exact .inl ht
  · rintro ⟨h₁,h₂,h₃⟩
    constructor
    · intro t ht
      obtain ⟨a,b,hh,hv⟩ := (h₁ t).resolve_left ht
      exact ⟨_,isOpen_Ioo,hh,hv⟩
    · intro t ht
      obtain ⟨a,b,hh,hv⟩ := (h₂ t).resolve_left (not_not.mpr ht)
      exact ⟨_,isOpen_Ioo,hh,hv⟩
    · intro t ht V ho hv
      obtain ⟨a,b,hv,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hv)
      have hh : ∀ᶠ y in 𝓝 x, y ∈ windowHit s (Ioo a b) :=
        by_contra fun hn => (h₃ t).resolve_left (not_not.mpr ht) ⟨a,b,hv,hn⟩
      exact hh.mono fun _ hy => hit_mono hsub hy

theorem regularHeight_cost (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D) :
    Cost A n {x | RegularHeight s x} (F+4*n+12) (9*D+18*n+84) := by
  let H := heights s
  let P := hitWindow s
  let Q := doubleWindow s
  have he : {x | RegularHeight s x} = Formula.forallLast (H ∪ P.neg.nearby.someAt) ∩
      (Formula.forallLast (Hᶜ ∪ Q.neg.nearby.someAt) ∩
      Formula.forallLast (Hᶜ ∪ (P.nearby.neg.someAt)ᶜ)) := by
    ext x
    simp only [mem_inter_iff,Formula.forallLast,H,P,Q,mem_ofPred_eq,mem_compl_iff,
      Set.mem_union,heights,Window.neg,Window.someAt,Window.nearby,hitWindow,doubleWindow,
      Fin.snoc_last,Fin.init_snoc]
    exact regular_test
  have hh := hitBudget hn h
  have hd := doubleBudget hn h
  have h₁ := Formula.forallLast_cost (h.union hh.neg.nearby.someAt)
  have h₂ := Formula.forallLast_cost (h.compl.union hd.neg.nearby.someAt)
  have h₃ := Formula.forallLast_cost (h.compl.union hh.nearby.neg.someAt.compl)
  rw [he]
  exact (h₁.inter (h₂.inter h₃)).enlarge (by omega) (by omega)

theorem locallyBoundedHeight_cost (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D) :
    Cost A n {x | locallyBoundedHeight s x} (F+4*n+12) (9*D+18*n+84) :=
  (boundBudget hn h).nearby.some.enlarge (by omega) (by omega)

/-- The only genericity input comes from the preceding
arity, and involves no components in higher dimension. -/
theorem dense_of_base (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D)
    (hb : ∀ Y : Set (RealSpace n), Cost A n Y (F+2*n+5) (2*D+21) → Dense (frontier Y)ᶜ) :
    Dense {x | RegularHeight s x} ∧ Dense {x | locallyBoundedHeight s x} := by
  have hd {T : Window n} (hT : T.Budget A 1 (F+3) (2*D+19)) (a b : ℝ) :
      Dense (frontier (T a b))ᶜ := hb _ ((hT.fixed a b).enlarge (by omega) (by omega))
  exact ⟨dense_regular_intervals (hd (hitBudget hn h)) (hd (doubleBudget hn h)),
    dense_bounded_heights (hd (boundBudget hn h))⟩

end

end SharpLN.Presentation.HeightTest
