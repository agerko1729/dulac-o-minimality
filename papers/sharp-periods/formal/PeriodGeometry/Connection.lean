module

public import PeriodGeometry.Equation

@[expose] public section

/-!
# Horizontal sections of a flat holomorphic connection

The coefficient matrices act on the left. Add one equation at
a time by solving from its coordinate hyperplane. Zero curvature
shows that the defect in each previously solved equation itself
satisfies the new homogeneous equation with zero initial value.
-/

noncomputable section

set_option autoImplicit false

open Matrix Set SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U : Set (Space n)} {A : Fin n → Space n → Mat r}

def Flat (A : Fin n → Space n → Mat r) (U : Set (Space n)) : Prop :=
  ∀ x ∈ U, ∀ i j, dm i (A j) x + A j x * A i x = dm j (A i) x + A i x * A j x

structure Connection (A : Fin n → Space n → Mat r) (U : Set (Space n)) : Prop where
  isOpen : IsOpen U
  stable : ∀ i, Stable i U
  origin : (0 : Space n) ∈ U
  analytic : ∀ i, HolMat (A i) U
  flat : Flat A U

def Section (U : Set (Space n)) (A : Fin n → Space n → Mat r)
    (X : Space n → Vector r) : Prop :=
  HolVec X U ∧ ∀ j, Equation U j (A j) X

namespace Connection

variable (h : Connection A U) {X Y : Space n → Vector r}

def defect (A : Fin n → Space n → Mat r) (X : Space n → Vector r) (i : Fin n) (x : Space n) :=
  dv i X x - A i x *ᵥ X x

include h in
theorem defect_analytic (hX : HolVec X U) (i : Fin n) : HolVec (defect A X i) U :=
  (hX.dv i).sub ((h.analytic i).act hX)

include h in
theorem defect_eqn (hX : HolVec X U) {j : Fin n} (hj : Equation U j (A j) X) (i : Fin n) :
    Equation U j (A j) (defect A X i) := by
  intro x hx
  have hf := congrArg (fun C : Mat r => C *ᵥ X x) (h.flat x hx i j)
  simp only [add_mulVec,← mulVec_mulVec] at hf
  have he : EqOn (dv j X) (fun y => A j y *ᵥ X y) U := fun _ hy => hj _ hy
  unfold defect
  rw [dv_sub (hX.dv i) ((h.analytic i).act hX) hx, dv_swap hX hx, dv_congr h.isOpen he hx,
    dv_act (h.analytic j) hX hx,dv_act (h.analytic i) hX hx,hj x hx,mulVec_sub,← hf]
  abel

include h in
theorem propagate (hX : HolVec X U) (hY : HolVec Y U) {i j : Fin n} (hn : i ≠ j)
    (hi : Equation U i (A i) Y) (hj : Equation U j (A j) X)
    (he : ∀ x ∈ U, x j = 0 → X x = Y x) : Equation U i (A i) X := by
  intro x hx
  let z := ray j x 0
  have hz : z ∈ U := (h.stable j).zero hx
  have hjz : z j = 0 := by simp [z,ray_eval]
  have h0 : defect A X i z = 0 := by
    unfold defect
    rw [dv_slice_congr h.isOpen hX hY he hn hz hjz,he z hz hjz,hi z hz,sub_self]
  exact sub_eq_zero.mp ((h.defect_eqn hX hj i).zero (h.stable j)
    (h.analytic j) (h.defect_analytic hX i) hx h0)

include h in
theorem solve_subset (v : Vector r) (S : Finset (Fin n)) :
    ∃ X, HolVec X U ∧ X 0 = v ∧ ∀ j ∈ S, Equation U j (A j) X := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => v, fun _ _ _ => analyticAt_const, rfl, by simp⟩
  | insert j S hn ih =>
    obtain ⟨Y,hY,h0,hE⟩ := ih
    obtain ⟨X,hX,hj,he⟩ := solve_axis h.isOpen (h.stable j) (h.analytic j) hY
    refine ⟨X,hX,(he _ h.origin rfl).trans h0,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj
    · exact h.propagate hX hY (by intro eq; subst i; exact hn hi) (hE i hi) hj he

include h in
theorem solve (v : Vector r) : ∃ X, Section U A X ∧ X 0 = v := by
  obtain ⟨X,hX,h0,he⟩ := h.solve_subset v Finset.univ
  exact ⟨X,⟨hX,fun i => he i (Finset.mem_univ _)⟩,h0⟩

include h in
theorem unique (hX : Section U A X) (hY : Section U A Y) (he : X 0 = Y 0) : EqOn X Y U := by
  have hs := origin_induction (P := fun x => X x = Y x) h.stable he
    (fun x hx j hj => (hX.2 j).unique (hY.2 j) (h.stable j) (h.analytic j) hX.1 hY.1 hx hj)
  exact fun _ hx => hs _ hx

end Connection

end SharpPeriods.Horizontal