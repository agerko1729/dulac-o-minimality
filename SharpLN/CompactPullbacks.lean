module

public import SharpLN.FamilyGaps
public import SharpLN.CompactPatchSigns
public import SharpLN.FormulaCopy
import all SharpLN.FormulaCopy

@[expose] public section

/-!
# Restricted inverse images of compact presentations (§8.3)

Enforce coordinate copying on the product by cutting
at level zero of a nonnegative quadratic polynomial.
The enclosing compact support remains explicit.
-/

namespace SharpLN.Presentation

open LN Set MvPolynomial

set_option autoImplicit false

noncomputable section

variable {n k F D : ℕ} {R : Blocks} {E : ℕ → ℕ}

def copyPoly (e : Fin k ↪ Fin n) := Formula.copying (fun i => .inl (e i))

theorem copyPoly_levels (e : Fin k ↪ Fin n) :
    LevelCosts (fun z => eval z (copyPoly e)) 3 := by
  have h := levels_polynomial (copyPoly e)
  have hd : (copyPoly e).totalDegree ≤ 2 := Formula.copying_degree _
  exact ⟨h.continuous,fun _ => (h.lower _).mono (by omega),fun _ => (h.upper _).mono (by omega)⟩

private theorem copyPoly_iff (e : Fin k ↪ Fin n) (x : RealSpace n) (y : RealSpace k) :
    eval (join (x,y)) (copyPoly e) ≤ 0 ↔ y = project e x := by
  have h : 0 ≤ eval (join (x,y)) (copyPoly e) := by
    simp only [copyPoly,Formula.copying,map_sum,eval_pow]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : eval (join (x,y)) (copyPoly e) ≤ 0 ↔ eval (join (x,y)) (copyPoly e) = 0 :=
    ⟨fun h' => le_antisymm h' h,fun h' => h'.le⟩
  rw [he]
  change join (x,y) ∈ Filtration.zeros (Formula.copying (fun i => .inl (e i))) ↔ _
  rw [Formula.copying_iff]
  simp only [join,Formula.back_append,Formula.front_append]
  rfl

def compactPull (K : Compact n) (e : Fin k ↪ Fin n) (L : Compact k) :=
  projectSet (left n k) (cut _ (copyPoly_levels e).continuous 0 (product K L))

theorem coe_compactPull (K : Compact n) (e : Fin k ↪ Fin n) (L : Compact k) :
    (compactPull K e L : Set (RealSpace n)) = (K : Set (RealSpace n)) ∩ project e ⁻¹' (L : Set (RealSpace k)) := by
  ext x
  constructor
  · rintro ⟨z,⟨hz,hh⟩,rfl⟩
    obtain ⟨h₁,h₂⟩ := (mem_product K L z).mp hz
    have he : project (right n k) z = project e (project (left n k) z) :=
      (copyPoly_iff _ _ _).mp (by rw [join_split]; exact hh)
    exact ⟨h₁,show project e (project (left n k) z) ∈ L from he ▸ h₂⟩
  · rintro ⟨hx,hy⟩
    let z := join (x,project e x)
    have hz : z ∈ product K L := by
      rw [mem_product]
      simpa only [z,left_join,right_join] using And.intro (show x ∈ K from hx) (show project e x ∈ L from hy)
    exact ⟨z,⟨hz,(copyPoly_iff _ _ _).mpr rfl⟩,left_join _ _⟩

theorem SourceEstimate.compactPull_cost (h : SourceEstimate R E)
    {K : Compact n} {L : Compact k} (hk : K ∈ family (sources R) n F D)
    (hl : L ∈ family (sources R) k F D) (e : Fin k ↪ Fin n) :
    compactPull K e L ∈ family (sources R) n (F+F)
      (levelDegree E (F+F) (productDegree D (D+D)) 3) := by
  have ht := family_product hk hl le_rfl sources_product
  exact family_projection (h.family_lower ht (copyPoly_levels e) 0) _

end

end SharpLN.Presentation
