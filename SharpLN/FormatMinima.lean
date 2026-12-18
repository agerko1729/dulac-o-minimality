module

public import SharpLN.RecursiveFormat

/-!
# Equality with the recursive minima

The upper-bound predicates recover the numerical recursion (18).
Equation (19) can use the exact supremum of the family. No
optimization over continuous parameters is required to attain
the resulting least integer cost.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.RecursiveFormat

open SharpLN.Polynomial (norm₁)
open OriginalCost (Family)

noncomputable section

variable {n N c k : ℕ} {B : Cell n} {F : Fiber n} {f : Space n → ℂ} {s : Convention}

def cellMinimum (s : Convention) (B : Cell n) : ℕ := sInf {t | cell s B t}

def radiusMinimum (s : Convention) (F : Fiber n) (B : Cell n) : ℕ := match F with
  | .point => 0
  | .disc r => minimum s B (fun _ => r)
  | .punctured r => minimum s B r
  | .annulus l r => minimum s B l + minimum s B r

theorem cellMinimum_le (h : cell s B c) : cellMinimum s B ≤ c := Nat.sInf_le h

theorem cellMinimum_mem (h : B.budget c) (s : Convention) : cell s B (cellMinimum s B) :=
  Nat.sInf_mem (s := {t | cell s B t}) (cell_exists h s)

theorem chainCost_mono (s : Convention) : Monotone (chainCost s) := by
  intro a b h
  unfold chainCost
  split
  · exact Nat.cast_le.mpr (Nat.ceil_mono h)
  · exact h

theorem output_reduce (h : output s B c f k) {c' : ℕ} (hc : c' ≤ c) : output s B c' f k := by
  by_cases hn : n = 0
  · rw [output,ite_eq_left hn] at h ⊢
    exact h
  rw [output,ite_eq_right hn] at h ⊢
  obtain ⟨N,G,p,hN,he,hk⟩ := h
  have hd := chainCost_mono s (add_le_add_left (Nat.cast_le.mpr hc) G.weight)
  exact ⟨N,G,p,hN,he,(Nat.ceil_mono (add_le_add_left (add_le_add_left hd _) _)).trans hk⟩

theorem output_minimum (h : B.budget c) (hf : Representable B f) (s : Convention) :
    output s B (cellMinimum s B) f (minimum s B f) := by
  obtain ⟨_,hu,hf⟩ := minimum_mem h hf s
  exact output_reduce hf (cellMinimum_le hu)

theorem radiusMinimum_le (hc : cell s B c) (h : radii s F B c k) : radiusMinimum s F B ≤ k := by
  cases F with
  | point => exact Nat.zero_le k
  | disc | punctured => exact minimum_le ⟨c,hc,h⟩
  | annulus l r =>
    obtain ⟨i,j,hi,hj,h⟩ := h
    exact (Nat.add_le_add (minimum_le ⟨c,hc,hi⟩) (minimum_le ⟨c,hc,hj⟩)).trans h

theorem radii_minimum (h : B.budget c) (hf : F.radiiLN B) (s : Convention) :
    radii s F B (cellMinimum s B) (radiusMinimum s F B) := by
  cases F with
  | point => exact trivial
  | disc | punctured => exact output_minimum h hf s
  | annulus => exact ⟨_,_,output_minimum h hf.1 s,output_minimum h hf.2 s,le_rfl⟩

theorem cellMinimum_nil (s : Convention) : cellMinimum s .nil = 1 :=
  le_antisymm (cellMinimum_le (show cell s .nil 1 from le_rfl))
    (cellMinimum_mem (show Cell.nil.budget 1 from le_rfl) s)

theorem minimum_nil (s : Convention) (g : Space 0 → ℂ) : minimum s .nil g = ⌈‖g 0‖⌉₊ := by
  have h : function s .nil g ⌈‖g 0‖⌉₊ :=
    ⟨1,le_rfl,fun z _ => by rw [show z = 0 from Subsingleton.elim z 0]⟩
  have hu := Nat.sInf_mem (s := {t | function s .nil g t}) ⟨_,h⟩
  obtain ⟨_,_,hv⟩ := hu
  exact le_antisymm (minimum_le h) (hv _ (Set.mem_univ _))

theorem cellMinimum_snoc (h : (B.snoc F).budget c) (s : Convention) :
    cellMinimum s (B.snoc F) = 1 + cellMinimum s B + radiusMinimum s F B := by
  obtain ⟨ho,u,v,hu,hv,hk⟩ := cellMinimum_mem h s
  have hB := cell_budget hu
  have hF := (Fiber.radiiLN_iff u).mpr ⟨_,radii_budget hv hB⟩
  exact le_antisymm (cellMinimum_le ⟨ho,_,_,cellMinimum_mem hB s,radii_minimum hB hF s,le_rfl⟩)
    ((Nat.add_le_add (Nat.add_le_add_left (cellMinimum_le hu) 1) (radiusMinimum_le hu hv)).trans hk)

/-- Inserting zero gives supremum zero for the empty list. -/
def magnitudes (G : Family B N) : Set ℝ :=
  insert 0 {t | ∃ z ∈ B.domain, ∃ i, ‖G.value z i‖ = t}

theorem bound_magnitudes (G : Family B N) : G.supBound ∈ upperBounds (magnitudes G) := by
  rintro t (rfl|⟨z,hz,i,rfl⟩)
  · exact G.sup_nonneg
  · exact G.bounded z hz i

theorem exact_supremum (G : Family B N) (hc : B.budget c) (hN : 0 < N) :
    sSup (magnitudes G) = sSup {t | ∃ z ∈ B.domain, ∃ i, ‖G.value z i‖ = t} := by
  let S := {t | ∃ z ∈ B.domain, ∃ i, ‖G.value z i‖ = t}
  have ht : BddAbove (magnitudes G) := ⟨_,bound_magnitudes G⟩
  have hu : S ⊆ magnitudes G := Set.subset_insert _ _
  have hb : BddAbove S := ht.mono hu
  obtain ⟨x,hx⟩ := (Cell.shape_budget hc).connected.1
  let a := ‖G.value (liftReal x) ⟨0,hN⟩‖
  have ha : a ∈ S := ⟨_,real_mem_domain _ hx,_,rfl⟩
  apply le_antisymm
  · apply csSup_le (show (magnitudes G).Nonempty from ⟨0,.inl rfl⟩)
    rintro b (rfl|h)
    · exact (norm_nonneg _).trans (le_csSup hb ha)
    · exact le_csSup hb h
  · exact csSup_le ⟨a,ha⟩ (fun b h => le_csSup ht (hu h))

def tighten (G : Family B N) : Family B N where
  value := G.value
  rule := G.rule
  supBound := sSup (magnitudes G)
  sup_nonneg := le_csSup ⟨_,bound_magnitudes G⟩ (.inl rfl)
  bounded z hz i := le_csSup ⟨_,bound_magnitudes G⟩ (.inr ⟨z,hz,i,rfl⟩)
  analytic := G.analytic
  eqn := G.eqn

theorem tighten_le (G : Family B N) : (tighten G).weight ≤ G.weight := by
  have hs := csSup_le (show (magnitudes G).Nonempty from ⟨0,.inl rfl⟩) (bound_magnitudes G)
  exact add_le_add_right hs _

theorem minimum_positive (hn : n ≠ 0) (h : B.budget c) (hf : Representable B f) (s : Convention) :
    ∃ (N : ℕ) (G : Family B N) (p : MvPolynomial (Fin N) ℂ),
      (s.nonempty = true → 0 < N) ∧ G.supBound = sSup (magnitudes G) ∧
      (∀ z ∈ B.domain, f z = MvPolynomial.eval (G.value z) p) ∧
      minimum s B f = ⌈chainCost s (cellMinimum s B + G.weight) + p.totalDegree + norm₁ p⌉₊ := by
  have hv := output_minimum h hf s
  rw [output,ite_eq_right hn] at hv
  obtain ⟨N,G,p,hN,he,ht⟩ := hv
  refine ⟨N,tighten G,p,hN,rfl,he,le_antisymm ?_ ?_⟩
  · apply minimum_le
    refine ⟨_,cellMinimum_mem h s,?_⟩
    rw [output,ite_eq_right hn]
    exact ⟨N,tighten G,p,hN,he,le_rfl⟩
  · have hd := chainCost_mono s (add_le_add_right (tighten_le G) (cellMinimum s B : ℝ))
    exact (Nat.ceil_mono (add_le_add_left (add_le_add_left hd _) _)).trans ht

end

end SharpLN.LN.RecursiveFormat
