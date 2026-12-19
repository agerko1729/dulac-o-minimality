module

public import PeriodRoots.Families
public import PeriodVolumes.Region

@[expose] public section

/-!
# Polynomial substitution in sign tests and images of analytic graphs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset SharpLN SharpLN.Formula MvPolynomial Set Boxes Volumes

variable {a n d b F D : ℕ} {f : RealSpace n → RealSpace a}

private theorem degree_subst {σ τ : Type} (p : MvPolynomial σ ℝ) (f : σ → MvPolynomial τ ℝ)
    {k : ℕ} (hf : ∀ i, (f i).totalDegree ≤ k) :
    (p.eval₂ C f).totalDegree ≤ p.totalDegree * k := by
  classical
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, d i * k := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right k (le_totalDegree hd)

theorem sign_pull {W : Set (RealSpace a)} (hs : FiberDescent.SignBudget id W d)
    (hp : ∀ i, Rep (fun x => f x i) b) :
    FiberDescent.SignBudget id (f ⁻¹' W) (d+d*b) := by
  classical
  choose g hg he using hp
  obtain ⟨t,ht,hh,hi⟩ := hs
  let p (q : Boxes.RPoly a) := q.eval₂ C g
  have hv (q : Boxes.RPoly a) (x) : eval x (p q) = eval (f x) q := by
    have ec : (eval x).comp C = RingHom.id ℝ := by ext; simp
    unfold p
    rw [eval_eval₂,ec,funext (fun i => he i x),eval₂_id]
  refine ⟨t.image p, Finset.card_image_le.trans (ht.trans (by omega)),?_,?_⟩
  · intro q hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
    have hk := degree_subst w g hg
    have hy := Nat.mul_le_mul_right b (hh w hw)
    unfold p
    omega
  · intro x y h
    exact hi _ _ (fun q hq => by simpa [hv] using h (p q) (Finset.mem_image_of_mem p hq))

theorem rep_image {S : Set (RealSpace n)} (h : Psi n S F D) (hp : ∀ i, Rep (fun x => f x i) d) :
    Psi a (f '' S) (F+a) (D+2*max 1 d) := by
  choose p hd hh using hp
  let q (i : Fin a) : Boxes.RPoly (a+n) :=
    X (Fin.castAdd n i) - rename (Fin.natAdd a) (p i)
  have hq (i) : (q i).totalDegree ≤ max 1 d :=
    (totalDegree_sub ..).trans (max_le_max (by simp) ((totalDegree_rename_le ..).trans (hd i)))
  let W := back (Nat.le_add_left n a) ⁻¹' S ∩ {z | ∀ i, eval z (q i) = 0}
  have he : f '' S =
      {x | ∃ y, Fin.append x y ∈ W} := by
    ext x
    have hv (y : RealSpace n) : Fin.append x y ∈ W ↔ y ∈ S ∧ x = f y := by
      have hy : Fin.append x y ∘ Fin.natAdd a = y := funext fun i => Fin.append_right ..
      simp only [W, mem_inter_iff, Set.mem_preimage, back_app, mem_ofPred_eq, q, eval_sub, eval_X,
        Fin.append_left, eval_rename, hy, hh, sub_eq_zero, _root_.funext_iff]
    simp only [mem_ofPred_eq, Set.mem_image, hv, eq_comm]
  rw [he]
  have ha := psi_arity h
  exact project_app (((first_block h a).inter (equations_cost q hq)).enlarge (by omega) le_rfl)

end SharpPeriods.Roots
