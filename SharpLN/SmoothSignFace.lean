module

public import SharpLN.SmoothSections
public import SharpLN.DegreeCuts

@[expose] public section

/-!
# Faces of a transverse polynomial arrangement

Each face is an open sign condition on a regular
section. Its equations are the original equations
followed by one cut per active wall.
-/

namespace SharpLN.SmoothSA

open Set Function Filter FiberDescent Degree Ordinary
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m d D n : ℕ} {ι X : Type} [DecidableEq ι] {a : ι → ℕ}
  (u : Word a n) (H : ι → X → ℝ)

theorem signed_zero (i : ι) (x : X) : u.signed H i x = 0 ↔ H i x = 0 := by
  unfold Word.signed
  split <;> simp

theorem closed_zero {x : X} (hx : x ∈ u.closed H) (i : Fin n) : H (u.pick i) x = 0 :=
  (signed_zero u H _ x).mp (congrFun hx.1 i)

def strictSide := {x | ∀ i, a i ≤ n → i ∉ u.active n → 0 < u.signed H i x}

theorem face_iff (x : X) : x ∈ u.face H ↔ (∀ i, H (u.pick i) x = 0) ∧ x ∈ strictSide u H := by
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨closed_zero u H hx, fun i hi hi' => lt_of_le_of_ne (hx.2 i hi) ?_⟩
    exact fun h => hy i hi hi' ((signed_zero u H _ x).mp h.symm)
  · rintro ⟨hz,hp⟩
    have h (j) : u.signed H (u.pick j) x = 0 := (signed_zero u H _ x).mpr (hz j)
    refine ⟨⟨funext h,fun i hi => ?_⟩,fun i hi hi' he => (hp i hi hi').ne' ((signed_zero u H _ x).mpr he)⟩
    by_cases hi' : i ∈ u.active n
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi'
      exact (h j).ge
    · exact (hp i hi hi').le

def values (f : ι → Pol m) (i : ι) (x : Space m) := MvPolynomial.eval x (f i)

variable (f : ι → Pol m) [Fintype ι]

theorem strictSide_open : IsOpen (strictSide u (values f)) := by
  have h (i : ι) : Continuous (u.signed (values f) i) := by
    unfold Word.signed
    split
    · exact (smooth_polynomial _).continuous.neg
    · exact (smooth_polynomial _).continuous
  unfold strictSide
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (h i)

theorem strictSide_cost (hd : ∀ i, (f i).totalDegree ≤ D) :
    SignBudget id (strictSide u (values f)) (Fintype.card ι+D) := by
  refine budget_tests f hd fun x y h => ?_
  have he (i : ι) : (0 < u.signed (values f) i x ↔ 0 < u.signed (values f) i y) := by
    obtain ⟨h₁,h₂⟩ := h i
    simp only [id_eq] at h₁ h₂
    unfold Word.signed values
    split <;> grind
  simp only [strictSide,mem_ofPred_eq,he]

def Patch.openPart (P : Patch m d) {U : Set (Space m)} (ho : IsOpen U)
    (hs : SignBudget id U D) : Patch m (d+D) where
  source := P.source ∩ U
  cost := budget_inter P.cost hs
  r := P.r
  polys := P.polys
  degree := fun i => (P.degree i).trans (Nat.le_add_right _ _)
  zero := fun x hx => P.zero x hx.1
  local_eq := fun x hx => ((P.local_eq x hx.1).and (ho.mem_nhds hx.2)).mono fun _ hy hz => ⟨hy.1 hz,hy.2⟩
  rank := fun x hx => P.rank x hx.1

def faceCost (d n D N : ℕ) := d+(n+D)+(N+D)

variable (P : Patch m d) (hc : P.Crossing f) (hd : ∀ i, (f i).totalDegree ≤ D)

def Patch.facePatch : Patch m (faceCost d n D (Fintype.card ι)) :=
  (P.cut _ (hc.pullback u.unique) (fun i => hd (u.pick i))).openPart
    (strictSide_open u f) (strictSide_cost u f hd)

theorem Patch.facePatch_mem (x : Space m) :
    x ∈ (P.facePatch u f hc hd).source ↔ x ∈ P.source ∧ x ∈ u.face (values f) := by
  rw [face_iff]
  change (x ∈ P.source ∧ equations (f ∘ u.pick) x = 0) ∧ _ ↔ _
  simp only [and_assoc,funext_iff,equations,comp_apply,Pi.zero_apply,values]

theorem Patch.facePatch_plane (x v : Space m) :
    v ∈ (P.facePatch u f hc hd).plane x ↔ v ∈ P.plane x ∧ ∀ i, gradient (f (u.pick i)) x v = 0 :=
  P.cut_plane _ (hc.pullback u.unique) (fun i => hd (u.pick i)) x v

end
end SharpLN.SmoothSA
