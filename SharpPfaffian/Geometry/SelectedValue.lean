module

public import SharpPfaffian.Geometry.AnalyticLift
public import SharpPfaffian.Geometry.FiberLabels

@[expose] public section

/-!
# One value of the analytic row on selected components

Freeze the independent variables before applying the
identity principle. Distinct components of the same
fiber may carry different germs.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {p n k : ℕ}

def baseProjection (p n : ℕ) := linearProject (left p n)

theorem baseProjection_eq (p n : ℕ) :
    baseProjection p n = firstBlock (Nat.le_add_right p n) := rfl

def FiberAnalytic (i : Fin n) (E : Set (RealSpace (p+n))) (q : RealSpace (p+n) → RealSpace k) :=
  ∀ x y, join (x,y) ∈ E →
    let r := fun w => q (join (x,w))
    AnalyticAt ℝ (r ∘ coordinateLine i y) (y i) ∧ independentAt i r y

theorem FiberAnalytic.one_value {i : Fin n} {E : Set (RealSpace (p+n))}
    {q : RealSpace (p+n) → RealSpace k} {g : RealSpace p → RealSpace (p+n)}
    (h : FiberAnalytic i E q) (ho : IsOpen E) {z w : RealSpace (p+n)}
    (hz : z ∈ selected (baseProjection p n) E g) (hw : w ∈ selected (baseProjection p n) E g)
    (hb : project (left p n) z = project (left p n) w) (hi : z (right p n i) = w (right p n i)) :
    q z = q w := by
  let π := baseProjection p n
  let x := project (left p n) z
  let t := fun y : RealSpace n => join (x,y)
  let b := project (right p n)
  let U := t ⁻¹' E
  let K := vertical π (selected π E g) x
  have hK : IsPreconnected K := by
    unfold K; rw [selected_vertical]; exact isPreconnected_connectedComponentIn
  have ht : Continuous t := continuous_join.comp (continuous_const.prodMk continuous_id)
  have hu : IsOpen U := ho.preimage ht
  have he (a : RealSpace (p+n)) (ha : a ∈ K) : t (b a) = a := by
    have he : project (left p n) a = x := ha.2
    change join (x,b a) = a
    rw [← he]
    exact join_split a
  have hz' : z ∈ K := ⟨hz,rfl⟩
  have hw' : w ∈ K := ⟨hw,hb.symm⟩
  have hs : b '' K ⊆ U := by
    rintro _ ⟨a,ha,rfl⟩
    change t (b a) ∈ E
    rw [he a ha]
    exact selected_sub _ _ _ ha.1
  have hh := (hK.image b (continuous_project _).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hz') hs (mem_image_of_mem _ hw')
  have hv := Triangular.one_value (r := q ∘ t) i hu (fun y hy => (h x y hy).1)
    (fun y hy => (h x y hy).2) (hs (mem_image_of_mem _ hz')) hh hi
  simpa only [Function.comp_apply,he _ hz',he _ hw'] using hv

end
end SharpLN.Triangular
