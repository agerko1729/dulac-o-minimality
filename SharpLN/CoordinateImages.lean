module

public import SharpLN.FormulaCopy
import all SharpLN.FormulaCopy

@[expose] public section

/-!
# Costs of images by coordinate maps (§§8–9)

Copy any list of coordinates into an initial block
and discard the original variables. A single quadratic
enforces all the equations, even with repeated indices.
-/

namespace SharpLN.Formula

open LN Filtration Set MvPolynomial

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {n k F D : ℕ} {S : Set (RealSpace n)}

private def imagePoly (e : Fin k → Fin n) : MvPolynomial (Fin (k+n)) ℝ :=
  ∑ i, (X (rightIndex (Nat.le_add_left n k) (e i)) - X (Fin.castLE (Nat.le_add_right k n) i))^2

private theorem imagePoly_degree (e : Fin k → Fin n) : (imagePoly e).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  let p : MvPolynomial (Fin (k+n)) ℝ :=
    X (rightIndex (Nat.le_add_left n k) (e i)) - X (Fin.castLE (Nat.le_add_right k n) i)
  have hp : p.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have hh := totalDegree_pow p 2
  change (p^2).totalDegree ≤ 2
  omega

theorem image_cost (h : Cost A n S F D) (hn : n ≤ F) (e : Fin k → Fin n) :
    Cost A k ((fun x => x ∘ e) '' S) (F+k) (D+2) := by
  let b := back (Nat.le_add_left n k)
  let a := front (Nat.le_add_right k n)
  have hp (z : RealSpace (k+n)) : z ∈ zeros (imagePoly e) ↔ b z ∘ e = a z := by
    change eval z (imagePoly e) = 0 ↔ _
    simp only [imagePoly,map_sum,eval_pow,eval_sub,eval_X]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [Finset.mem_univ,true_implies,sq_eq_zero_iff,sub_eq_zero,funext_iff,
      Function.comp_apply,a,b,back,front]
  have he : (fun x => x ∘ e) '' S = a '' (b ⁻¹' S ∩ zeros (imagePoly e)) := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨Fin.append (x ∘ e) x,⟨?_,?_⟩,front_append _ _⟩
      · simpa only [mem_preimage,b,back_append] using hx
      · simp only [hp,b,a,front_append,back_append]
    · rintro ⟨z,⟨hz,he⟩,rfl⟩
      exact ⟨b z,hz,(hp z).mp he⟩
  rw [he]
  have hB := first_many (Nat.le_add_left n k) S h
  have hi := hB.inter (Cost.poly (imagePoly e))
  have hd := imagePoly_degree e
  exact (project_many (Nat.le_add_right k n) _ hi).enlarge (by omega) (by omega)

end

end SharpLN.Formula
