module

public import SharpLN.CompressGraph

@[expose] public section

/-!
# Cylinders for compact presentations (§9)

Use the fact that the changed coordinates lie in the closed cube.
Cylinders at either end require the same format and degree.
-/

namespace SharpLN.Presentation

open LN Filtration FiberDescent Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n m F D G d : ℕ} {A : Assignment} {X : Set (RealSpace n)} {R : Blocks}

/-- Transport a table when each individual compact test lifts. -/
theorem table_preimage (h : table compress A n X F D) (f : RealSpace m → RealSpace n)
    (hm : m ≤ G) (hd : D ≤ d) (q : Compact n → Compact m)
    (hc : ∀ K ∈ family A n F D, q K ∈ family A m G d)
    (he : ∀ K x, mapped compress x ∈ q K ↔ mapped compress (f x) ∈ K) :
    table compress A m (f ⁻¹' X) G d := by
  classical
  obtain ⟨_, s, hs, ht, hX⟩ := h
  refine ⟨hm, s.image q, Finset.card_image_le.trans (hs.trans hd), ?_, ?_⟩
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    exact hc _ (ht _ hL)
  · intro x y h
    exact hX _ _ fun K hK => (he K x).symm.trans
      ((h _ (Finset.mem_image_of_mem _ hK)).trans (he K y))

/-- One fixed cost suffices for the compact interval. -/
def intervalDegree := 6^4 * 6 + 1

theorem interval_family : cube 1 ∈ family (sources R) 1 1 intervalDegree :=
  subset_closure (polynomial_primitive (cube 1) (signs_box (n := 1) 0 1))

def cylinderDegree (D : ℕ) := D + (D + intervalDegree + 2)^4

private theorem product_interval {K : Compact n} (h : K ∈ family (sources R) n F D)
    (hn : n+1 ≤ F) :
    product K (cube 1) ∈ family (sources R) (n+1) (F+F) (cylinderDegree D) ∧
    product (cube 1) K ∈ family (sources R) (1+n) (F+F) (cylinderDegree D) := by
  let d := D + intervalDegree
  have hK : K ∈ family (sources R) n F d := family_mono le_rfl (Nat.le_add_right _ _) h
  have hI : cube 1 ∈ family (sources R) 1 F d := family_mono (by omega) (Nat.le_add_left _ _) interval_family
  have hd : productDegree d (d+d) ≤ cylinderDegree D :=
    ((Nat.le_succ _).trans (product_degree d)).trans (Nat.le_add_left _ _)
  exact ⟨family_mono le_rfl hd (family_product hK hI le_rfl sources_product),
    family_mono le_rfl hd (family_product hI hK le_rfl sources_product)⟩

theorem table_last (h : table compress (sources R) n X F D) (hn : n+1 ≤ F) :
    table compress (sources R) (n+1) (Fin.init ⁻¹' X) (F+F) (cylinderDegree D) := by
  refine table_preimage h Fin.init (by omega) (Nat.le_add_right _ _) (fun K => product K (cube 1))
    (fun _ hK => (product_interval hK hn).1) ?_
  intro K x
  rw [mem_product]
  have hb : project (right n 1) (mapped compress x) ∈ cube 1 := mapped_box (project (right n 1) x)
  exact and_iff_left hb

private def swapDim (n : ℕ) : Fin (n+1) ≃ Fin (1+n) := finCongr (add_comm n 1)

private theorem cast_preimage (K : Compact (1+n)) (x : RealSpace (n+1)) :
    x ∈ projectSet (swapDim n).toEmbedding K ↔ project (swapDim n).symm.toEmbedding x ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have he : project (swapDim n).symm.toEmbedding (project (swapDim n).toEmbedding y) = y := by
      funext i
      exact congrArg y ((swapDim n).apply_symm_apply i)
    rwa [he]
  · intro hx
    refine ⟨_, hx, funext fun i => ?_⟩
    exact congrArg x ((swapDim n).symm_apply_apply i)

theorem table_first (h : table compress (sources R) n X F D) (hn : n+1 ≤ F) :
    table compress (sources R) (n+1) (Fin.tail ⁻¹' X) (F+F) (cylinderDegree D) := by
  refine table_preimage h Fin.tail (by omega) (Nat.le_add_right _ _)
    (fun K => projectSet (swapDim n).toEmbedding (product (cube 1) K))
    (fun _ hK => family_projection (product_interval hK hn).2 _) ?_
  intro K x
  rw [cast_preimage, mem_product]
  let z := project (swapDim n).symm.toEmbedding (mapped compress x)
  have hb : project (left 1 n) z ∈ cube 1 :=
    mapped_box (project (left 1 n) (project (swapDim n).symm.toEmbedding x))
  have he : project (right 1 n) z = mapped compress (Fin.tail x) := by
    funext i
    have hi : (swapDim n).symm (right 1 n i) = i.succ :=
      Fin.ext (show 1+i.val = i.val+1 by omega)
    exact congrArg (mapped compress x) hi
  exact (and_iff_right hb).trans (by rw [he])

end

end SharpLN.Presentation
