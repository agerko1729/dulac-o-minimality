module

public import SharpLN.SmoothRegularValues
public import SharpLN.SmoothLabels

@[expose] public section

/-!
# Regular intersections with polynomial walls

Crossing means independent normal coordinates at every
simultaneous zero. Each ordered subset then defines a
regular subpiece with the expected tangent kernel.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Ordinary Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m d r s : ℕ} {ι : Type}

theorem append_level (p : Fin r → Pol m) (q : Fin s → Pol m) (x : Space m) :
    equations (Fin.append p q) x = 0 ↔ equations p x = 0 ∧ equations q x = 0 := by
  simp only [funext_iff,equations,Pi.zero_apply,Fin.forall_fin_add,Fin.append_left,Fin.append_right]

theorem append_gradient (p : Fin r → Pol m) (q : Fin s → Pol m) (x v : Space m) (w : Space (r+s)) :
    fderiv ℝ (equations (Fin.append p q)) x v = w ↔
      fderiv ℝ (equations p) x v = head r s w ∧ fderiv ℝ (equations q) x v = tail r s w := by
  simp only [funext_iff,deriv_equations,Fin.forall_fin_add,Fin.append_left,Fin.append_right,head,tail,comp_apply]

namespace Patch

variable (P : Patch m d) (f : ι → Pol m)

def Crossing : Prop :=
  ∀ x ∈ P.source, ∀ w : ι → ℝ, ∃ v ∈ P.plane x,
    ∀ i, MvPolynomial.eval x (f i) = 0 → gradient (f i) x v = w i

theorem Crossing.pullback {τ : Type} {f : ι → Pol m} {P : Patch m d}
    (h : P.Crossing f) {e : τ → ι} (he : Injective e) : P.Crossing (f ∘ e) := by
  intro x hx w
  obtain ⟨v,hv,hv'⟩ := h x hx (extend e w 0)
  refine ⟨v,hv,fun j hj => ?_⟩
  exact (hv' _ hj).trans (he.extend_apply _ _ _)

variable (q : Fin s → Pol m) {D : ℕ}

def zeros := {x | x ∈ P.source ∧ equations q x = 0}

theorem zeros_cost (hd : ∀ i, (q i).totalDegree ≤ D) : SignBudget id (P.zeros q) (d+(s+D)) := by
  have he : P.zeros q = P.source ∩ {x | ∀ i, MvPolynomial.eval x (q i) = 0} := by
    ext; simp [zeros,equations,funext_iff]
  rw [he]
  exact budget_inter P.cost (by simpa using budget_zero (c := id) q hd)

theorem append_rank (hc : P.Crossing q) {x : Space m} (hx : x ∈ P.zeros q) :
    Surjective (fderiv ℝ (equations (Fin.append P.polys q)) x) := by
  intro w
  obtain ⟨u,hu⟩ := P.rank x hx.1 (head P.r s w)
  obtain ⟨v,hv,hv'⟩ := hc x hx.1 (fun i => tail P.r s w i - gradient (q i) x u)
  refine ⟨u+v,(append_gradient _ _ _ _ _).mpr ⟨?_,?_⟩⟩
  · change fderiv ℝ (equations P.polys) x v = 0 at hv
    rw [map_add,hu,hv,add_zero]
  · funext i
    rw [deriv_equations,map_add,hv' _ (congrFun hx.2 i)]
    abel

def cut (hc : P.Crossing q) (hd : ∀ i, (q i).totalDegree ≤ D) : Patch m (d+(s+D)) where
  source := P.zeros q
  cost := P.zeros_cost q hd
  r := P.r+s
  polys := Fin.append P.polys q
  degree := by
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right]
    exact ⟨fun i => (P.degree i).trans (by omega),fun i => (hd i).trans (by omega)⟩
  zero := fun x hx => (append_level _ _ _).mpr ⟨P.zero x hx.1,hx.2⟩
  local_eq := fun x hx => (P.local_eq x hx.1).mono fun y hy he =>
    ⟨hy ((append_level _ _ _).mp he).1,((append_level _ _ _).mp he).2⟩
  rank := fun _ hx => P.append_rank q hc hx

theorem cut_plane (hc : P.Crossing q) (hd : ∀ i, (q i).totalDegree ≤ D) (x v : Space m) :
    v ∈ (P.cut q hc hd).plane x ↔ v ∈ P.plane x ∧ ∀ i, gradient (q i) x v = 0 := by
  change fderiv ℝ (equations (Fin.append P.polys q)) x v = 0 ↔ _
  rw [append_gradient]
  change v ∈ P.plane x ∧ fderiv ℝ (equations q) x v = 0 ↔ _
  simp only [funext_iff,deriv_equations,Pi.zero_apply]

end Patch
end
end SharpLN.SmoothSA
