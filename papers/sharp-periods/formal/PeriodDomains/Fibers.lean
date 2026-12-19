module

public import PeriodDomains.Branches
public import SharpLN.RecursiveCylinders
public import SharpLN.BandCosts

@[expose] public section

/-!
# Sections and fibers of a cylindrical cell

Fixing any number of initial coordinates leaves a cell, provided
the fiber is nonempty. There is a continuous section over the
entire projection. In particular finite fibers consist of a single
point, varying continuously with the parameters.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Delineation
open SharpLN.SmoothSA (Pol)

namespace SharpPeriods.Boxes

variable {k n a q : ℕ}

private theorem point_definable (x : RealSpace n) : Definable {x} := by
  let p (i : Fin n) : Pol n := MvPolynomial.X i - MvPolynomial.C (x i)
  let s := Finset.univ.image p
  have he : {x} = region s x := by
    ext y
    constructor
    · rintro rfl
      exact reg_refl _ _
    · intro hy
      apply mem_singleton_iff.mpr
      funext i
      have h := (hy (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))).2
      simpa [p, sub_eq_zero] using h
  rw [he]
  exact ⟨_, _, signRegion_cost s x id⟩

private theorem point_cell (x : RealSpace n) : IsCell {x} := by
  induction n with
  | zero =>
    rw [show {x} = univ from eq_univ_of_forall (fun y => mem_singleton_iff.mpr (Subsingleton.elim y x))]
    exact .start
  | succ n ih =>
    have he : sectionGraph {Fin.init x} (fun _ => x (Fin.last n)) = {x} := by
      ext y
      constructor
      · rintro ⟨hy, hv⟩
        change Fin.init y = Fin.init x at hy
        change y (Fin.last n) = x (Fin.last n) at hv
        rw [← Fin.snoc_init_self y, hy, hv, Fin.snoc_init_self]
        exact mem_singleton _
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [← he]
    exact .graph (ih _) ⟨continuousOn_const, he.symm ▸ point_definable x⟩

/-- Keep the fixed prefix in the fiber so its dimension in Lean
is unchanged. -/
def slice (h : k ≤ n) (C : Set (RealSpace n)) (x : RealSpace k) :=
  {y ∈ C | Formula.front h y = x}

theorem slice_cell (h : k ≤ n) {C : Set (RealSpace n)} (hc : IsCell C)
    {x : RealSpace k} (hx : x ∈ Formula.front h '' C) : IsCell (slice h C x) := by
  induction n, h using Nat.le_induction with
  | base =>
    change x ∈ id '' C at hx
    rw [image_id] at hx
    have he : slice (le_rfl : k ≤ k) C x = {x} := by
      ext y
      change (y ∈ C ∧ y = x) ↔ y = x
      exact ⟨And.right, fun he => ⟨he.symm ▸ hx, he⟩⟩
    rw [he]
    exact point_cell _
  | succ n h ih =>
    let B := Fin.init '' C
    have hbase := hc.above_initial
    have hx' : x ∈ Formula.front h '' B := by
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨Fin.init z, mem_image_of_mem _ hz, rfl⟩
    have hs := ih hbase.1 hx'
    have he : slice (show k ≤ n+1 by omega) C x = C ∩ Fin.init ⁻¹' slice h B x := by
      ext z
      exact ⟨fun hz => ⟨hz.1, mem_image_of_mem _ hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
    rw [he]
    exact (hbase.2.restrict (fun _ hy => hy.1) hs.definable).cell hs

/-- Initial projection of a cell has a continuous right inverse
defined on the image. -/
theorem cell_section (h : k ≤ n) {C : Set (RealSpace n)} (hc : IsCell C) :
    ∃ g : RealSpace k → RealSpace n, ContinuousOn g (Formula.front h '' C) ∧
      ∀ x ∈ Formula.front h '' C, g x ∈ C ∧ Formula.front h (g x) = x := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨id, continuousOn_id, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩
  | succ n h ih =>
    obtain ⟨hbase, habove⟩ := hc.above_initial
    obtain ⟨g, hg, he⟩ := ih hbase
    obtain ⟨f, hf, hmem⟩ := habove.exists_section
    have hp : Formula.front (show k ≤ n+1 by omega) '' C = Formula.front h '' (Fin.init '' C) :=
      image_comp (Formula.front h) (Fin.init : RealSpace (n+1) → RealSpace n) C
    rw [hp]
    refine ⟨fun x => Fin.snoc (g x) (f (g x)), ?_, fun x hx => ?_⟩
    · apply continuousOn_pi.mpr
      refine Fin.lastCases ?_ (fun j => ?_)
      · simp only [Fin.snoc_last]
        exact hf.comp hg (fun x hx => (he x hx).1)
      · simp only [Fin.snoc_castSucc]
        exact (continuous_apply _).comp_continuousOn hg
    · refine ⟨hmem _ (he x hx).1, ?_⟩
      change Formula.front h (Fin.init (Fin.snoc (g x) (f (g x)) : RealSpace (n+1))) = x
      rw [Fin.init_snoc]
      exact (he x hx).2

def valueFiber (R : Set (RealSpace (a+q))) (c : RealSpace a) : Set (RealSpace q) :=
  {v | Fin.append c v ∈ R}

theorem continuous_suffix : Continuous (suffix : RealSpace (a+q) → RealSpace q) :=
  continuous_pi fun _ => continuous_apply _

/-- Finiteness is needed only at the slots being used. The
continuous section exists even on the rest of the projection. -/
theorem finite_sheet {C : Set (RealSpace (a+q))} (hc : IsCell C) :
    ∃ g : RealSpace a → RealSpace q, ContinuousOn g (initial '' C) ∧
      ∀ c ∈ initial '' C, g c ∈ valueFiber C c ∧
        ((valueFiber C c).Finite → ∀ v ∈ valueFiber C c, v = g c) := by
  let h := Nat.le_add_right a q
  obtain ⟨f, hf, he⟩ := cell_section h hc
  refine ⟨suffix ∘ f, continuous_suffix.comp_continuousOn hf, fun c hc' => ?_⟩
  have hf' := he c hc'
  have hm : suffix (f c) ∈ valueFiber C c := by
    change Fin.append c (suffix (f c)) ∈ C
    have heq : Fin.append c (suffix (f c)) = f c := by
      conv_lhs => arg 1; rw [← hf'.2]
      exact append_split _
    rw [heq]
    exact hf'.1
  refine ⟨hm, fun hfin v hv => ?_⟩
  have heq : suffix '' slice h C c = valueFiber C c := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, he⟩, rfl⟩
      change Fin.append c (suffix z) ∈ C
      change initial z = c at he
      rwa [← he, append_split]
    · exact fun hw => ⟨Fin.append c w, ⟨hw, initial_append _ _⟩, suffix_append _ _⟩
  have hp := (slice_cell h hc hc').connected.2.image suffix continuous_suffix.continuousOn
  rw [heq] at hp
  exact (hp.isDiscrete_iff_subsingleton.mp hfin.isDiscrete) hv hm

end SharpPeriods.Boxes
