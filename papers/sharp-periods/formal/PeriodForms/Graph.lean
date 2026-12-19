module

public import PeriodForms.Polynomial
public import PeriodTriangulation.Input

@[expose] public section

/-!
# A uniform graph bound for all ambient coefficients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Volumes

variable {a k n m d l : ℕ}

theorem quotient_graph {u : RealSpace k → RealSpace l} {p : Fin l → RealSpace k → ℝ}
    {q : RealSpace k → ℝ} (hp : ∀ i, Rep (p i) d) (hq : Rep q d)
    (hu : ∀ x i, u x i = p i x / q x) :
    Signs (mapGraph {x | 0 < q x} u) (3*(d+1)) := by
  have hi : Copy (initial : RealSpace (k+l) → RealSpace k) := ⟨Fin.castAdd l,fun _ _ => rfl⟩
  have hs : Copy (suffix : RealSpace (k+l) → RealSpace l) := Copy.right k l
  have hd := rep_copy hq hi
  have h₁ := Tests.positive (hd.mono (Nat.le_succ d)) (Nat.succ_pos _)
  have h₂ := Tests.equations (fun i => hd.mul (Rep.coordinate hs i))
    (fun i => (rep_copy (hp i) hi).mono (Nat.le_succ d)) (Nat.succ_pos _)
  have he : mapGraph {x | 0 < q x} u =
      {z | 0 < q (initial z)} ∩ {z | ∀ i, q (initial z)*suffix z i = p i (initial z)} := by
    ext z
    simp only [mapGraph,mem_ofPred_eq,mem_inter_iff,funext_iff,hu]
    apply and_congr_right
    intro hz
    exact forall_congr' fun i => (eq_div_iff hz.ne').trans (by rw [mul_comm])
  rw [he]
  exact (h₁.inter h₂).mono (by omega)

namespace Charts

variable {A : Charts (a+m) n m}

theorem Bounded.graph (h : A.Bounded d) (L : ℂ →L[ℝ] ℝ) :
    Signs (mapGraph {x | 0 < A.sq x} (coefficients A.blended L)) (3*(2*d+1)) :=
  quotient_graph (fun i => h.weight (Cycles.frame m ∘ (rowIndex n m).symm i) L) h.square
    (fun _ _ => blended_apply _ _ _)

theorem Bounded.on_image {X : Type} [TopologicalSpace X] {F : Triangulating.Frame X m}
    {S : RealSpace a → Set X} {U : Set (RealSpace a)} (h : A.Bounded d)
    (hc : ∀ t ∈ U, (A.fiber t).Covers (F.map '' S t)) :
    Triangulating.Regular F U S A.blended (3*(2*d+1)) := by
  refine ⟨fun t ht x hx => ?_,fun i => ⟨_,h.graph (Cycles.coord i),?_⟩⟩
  · exact ((A.fiber t).smooth_blended (h.regular.fiber t) (hc t ht) hx).continuousAt.continuousWithinAt
  · intro t ht x hx
    obtain ⟨j,hj⟩ := hc t ht _ (mem_image_of_mem _ hx)
    exact (A.fiber t).sq_pos hj

end Charts

end SharpPeriods.Forms
