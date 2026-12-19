module

public import SharpLN.HeightPairs
public import SharpLN.FamilyGaps
import all SharpLN.CompressCylinders
import all SharpLN.HeightPairs
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Vertical extrusions of compact graphs (§8.2)

Keep the base and the second of two heights. A weak
one-sided inequality with a free real margin produces
a compact subgraph or supergraph.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {R : Blocks} {E : ℕ → ℕ} {K : Compact (n+1)}

def secondHeight (n : ℕ) := (left (n+1) 1).trans (heightSwap n)

theorem secondHeight_eq (x : RealSpace n) (t u : ℝ) :
    project (secondHeight n) (Fin.snoc (Fin.snoc x t) u) = Fin.snoc x u := by
  change Fin.init (project (heightSwap n) (Fin.snoc (Fin.snoc x t) u)) = _
  rw [heightSwap_apply,Fin.init_snoc]

def gapSign (above : Bool) (z : RealSpace (n+1+1)) :=
  if above then - heightGap z else heightGap z

theorem gapSign_levels (n : ℕ) (above : Bool) : LevelCosts (gapSign (n := n) above) 2 := by
  cases above
  · exact heightGap_levels n
  · exact (heightGap_levels n).neg

def extrude (K : Compact (n+1)) (above : Bool) (d : ℝ) :=
  projectSet (secondHeight n) (cut _ (gapSign_levels n above).continuous (-d) (product K (cube 1)))

def extrudeDegree (E : ℕ → ℕ) (F D : ℕ) := levelDegree E (F+F) (cylinderDegree D) 2

theorem SourceEstimate.extrude_cost (h : SourceEstimate R E) (hn : n+1+1 ≤ F)
    (hk : K ∈ family (sources R) (n+1) F D) (above : Bool) (d : ℝ) :
    extrude K above d ∈ family (sources R) (n+1) (F+F) (extrudeDegree E F D) :=
  family_projection (h.family_lower (product_interval hk hn).1 (gapSign_levels n above) _) _

private theorem gap_eq (x : RealSpace n) (u t d : ℝ) (above : Bool) :
    gapSign above (Fin.snoc (Fin.snoc x t) u) ≤ -d ↔ (if above then t+d ≤ u else u+d ≤ t) := by
  cases above <;> simp only [gapSign, Bool.false_eq_true, ↓reduceIte,heightGap,
    Fin.snoc_castSucc,Fin.snoc_last] <;> constructor <;> intro h <;> linarith

theorem mem_extrude (z : RealSpace (n+1)) (b : Bool) (d : ℝ) :
    z ∈ extrude K b d ↔ z (Fin.last n) ∈ Icc 0 1 ∧ ∃ t, Fin.snoc (Fin.init z) t ∈ K ∧
      if b then t+d ≤ z (Fin.last n) else z (Fin.last n)+d ≤ t := by
  constructor
  · rintro ⟨w,⟨hw,ht⟩,rfl⟩
    let x := Fin.init (Fin.init w)
    let t := Fin.init w (Fin.last n)
    let u := w (Fin.last (n+1))
    have he : w = Fin.snoc (Fin.snoc x t) u := by simp [x,t,u]
    have hpair : Fin.snoc (Fin.snoc x t) u ∈ product K (cube 1) := he ▸ hw
    obtain ⟨hk,hu⟩ := (mem_cyl _ _).mp hpair
    have hgap : gapSign b (Fin.snoc (Fin.snoc x t) u) ≤ -d := he ▸ ht
    rw [he,secondHeight_eq,Fin.init_snoc,Fin.snoc_last]
    exact ⟨hu,t,hk,(gap_eq _ _ _ _ _).mp hgap⟩
  · rintro ⟨hu,t,ht,hg⟩
    refine ⟨Fin.snoc (Fin.snoc (Fin.init z) t) (z (Fin.last n)),⟨?_,?_⟩,?_⟩
    · exact (mem_cyl _ _).mpr ⟨ht,hu⟩
    · exact (gap_eq _ _ _ _ _).mpr hg
    · rw [secondHeight_eq,Fin.snoc_init_self]

theorem extrude_graph {B : Set (RealSpace n)} {f : RealSpace n → ℝ}
    (h : (K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = sectionGraph B f)
    {z : RealSpace (n+1)} (hz : Fin.init z ∈ B) (b : Bool) (d : ℝ) :
    z ∈ extrude K b d ↔ z (Fin.last n) ∈ Icc 0 1 ∧
      if b then f (Fin.init z)+d ≤ z (Fin.last n) else z (Fin.last n)+d ≤ f (Fin.init z) := by
  rw [mem_extrude]
  have he (t : ℝ) : Fin.snoc (Fin.init z) t ∈ K ↔ t = f (Fin.init z) := by
    simpa [sectionGraph,hz] using Set.ext_iff.mp h (Fin.snoc (Fin.init z) t)
  simp [he]

end

end SharpLN.Presentation
