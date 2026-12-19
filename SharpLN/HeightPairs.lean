module

public import SharpLN.CompactPatchSigns
public import SharpLN.CompressCylinders
public import SharpLN.VerticalLabels
import all SharpLN.CompressCylinders

@[expose] public section

/-!
# Pairs of heights over a common base (§8.1)

Intersect two compact cylinders after interchanging
their final coordinates. This construction on limit
sets is used to detect collisions of heights.
-/

namespace SharpLN.Presentation

open LN Set

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {R : Blocks} {E : ℕ → ℕ} {K : Compact (n+1)}

def heightSwap (n : ℕ) : Fin (n+1+1) ↪ Fin (n+1+1) :=
  (Equiv.swap (Fin.last n).castSucc (Fin.last (n+1))).toEmbedding

theorem heightSwap_apply (x : RealSpace n) (t u : ℝ) :
    project (heightSwap n) (Fin.snoc (Fin.snoc x t) u) = Fin.snoc (Fin.snoc x u) t := by
  refine funext (Fin.lastCases ?_ (Fin.lastCases ?_ (fun i => ?_)))
  · simp [project,heightSwap]
  · simp [project,heightSwap]
  · have hi : i.castSucc.castSucc ≠ (Fin.last n).castSucc := by simp
    have hi' : i.castSucc.castSucc ≠ Fin.last (n+1) := by simp
    simp [project,heightSwap,Equiv.swap_apply_of_ne_of_ne hi hi']

def heightPair (K : Compact (n+1)) : Compact (n+1+1) :=
  product K (cube 1) ⊓ projectSet (heightSwap n) (product K (cube 1))

private theorem mem_cyl (x : RealSpace (n+1)) (t : ℝ) :
    Fin.snoc x t ∈ product K (cube 1) ↔ x ∈ K ∧ t ∈ Icc 0 1 := by
  have he : project (left (n+1) 1) (Fin.snoc x t) = x := Fin.init_snoc _ _
  have he' : project (right (n+1) 1) (Fin.snoc x t) = fun _ => t := by
    funext i
    rw [Fin.eq_zero i]
    have hi : right (n+1) 1 0 = Fin.last (n+1) := by apply Fin.ext; simp [right]
    simp only [project,Function.comp_apply,hi,Fin.snoc_last]
  rw [mem_product,he,he']
  exact and_congr_right fun _ => ⟨fun h => ⟨h.1 0,h.2 0⟩,fun h => ⟨fun _ => h.1,fun _ => h.2⟩⟩

theorem mem_heightPair (x : RealSpace n) (t u : ℝ) :
    Fin.snoc (Fin.snoc x t) u ∈ heightPair K ↔
      (Fin.snoc x t ∈ K ∧ u ∈ Icc 0 1) ∧ (Fin.snoc x u ∈ K ∧ t ∈ Icc 0 1) := by
  let q := product K (cube 1)
  have he (z : RealSpace (n+1+1)) : project (heightSwap n) (project (heightSwap n) z) = z := by
    funext i; simp [project,heightSwap]
  have hr (z : RealSpace (n+1+1)) : z ∈ projectSet (heightSwap n) q ↔ project (heightSwap n) z ∈ q := by
    constructor
    · rintro ⟨w,hw,rfl⟩; rwa [he]
    · exact fun h => ⟨_,h,he z⟩
  change (_ ∈ q ∧ _ ∈ projectSet (heightSwap n) q) ↔ _
  rw [hr,heightSwap_apply]
  exact and_congr (mem_cyl _ _) (mem_cyl _ _)

def heightGap (z : RealSpace (n+1+1)) := z (Fin.last (n+1)) - z (Fin.last n).castSucc

theorem heightGap_levels (n : ℕ) : LevelCosts (heightGap (n := n)) 2 := by
  let p : MvPolynomial (Fin (n+1+1)) ℝ := .X (Fin.last (n+1)) - .X (Fin.last n).castSucc
  have he : (fun z => MvPolynomial.eval z p) = heightGap := by funext z; simp [p,heightGap]
  have hd : p.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have hh := levels_polynomial p
  rw [he] at hh
  exact ⟨hh.continuous,fun r => (hh.lower r).mono (by omega),fun r => (hh.upper r).mono (by omega)⟩

theorem SourceEstimate.heightPair (h : SourceEstimate R E) (hn : n+1+1 ≤ F)
    (hk : K ∈ family (sources R) (n+1) F D) :
    heightPair K ∈ family (sources R) (n+1+1) ((F+F)+(F+F)) (interDegree E (F+F) (cylinderDegree D)) := by
  have ht := (product_interval hk hn).1
  exact h.inter (by omega) ht (family_projection ht (heightSwap n))

end

end SharpLN.Presentation
