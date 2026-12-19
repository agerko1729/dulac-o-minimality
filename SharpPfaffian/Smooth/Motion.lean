module

public import SharpPfaffian.Smooth.Dimension
public import SharpPfaffian.Geometry.Relative

@[expose] public section

/-!
# Recognizing every coordinate rank of every prefix

Mobility is expressed by one tangent vector and the base predicates
for the row kernels. The coloring uses only finitely many yes/no
answers. It also fixes the ranks on all coordinate cuts.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Contact Triangular


namespace Smooth

variable {m k : ℕ} {W S : Set (RealSpace m)} {P : Model W}
variable {e : Fin k ↪ Fin m} {x : RealSpace m}

abbrev Rows (m : ℕ) := Fin m → Set (RealSpace (m+m))
abbrev Flag (m : ℕ) := Fin (m+1) × CoordinateRanks.Label m
abbrev Color (m : ℕ) := Finset (Flag m)

def givesRows (K : Rows m) (P : Model W) :=
  ∀ i x, x ∈ W → ∀ v, join (x,v) ∈ K i ↔ P.row i x v = 0

/-- An ambient vector is read from a common parameter velocity. -/
def velocity (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (x v : RealSpace m) : Prop :=
  ∃ u : RealSpace k, ∀ i, ∃ p, coefficient S e i x p ∧ dot p u = v i

def motion (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (K : Rows m)
    (b : Flag m) (x : RealSpace m) : Prop :=
  ∃ v, velocity S e x v ∧ (∀ i, i.val < b.1.val → join (x,v) ∈ K i) ∧
    (∀ i ∈ b.2.1, v i = 0) ∧ v b.2.2 ≠ 0

def colorSet (S : Set (RealSpace m)) (e : Fin k ↪ Fin m) (K : Rows m) (a : Color m) :=
  {x | ∀ b : Flag m, motion S e K b x ↔ b ∈ a}

theorem color_covers (e : Fin k ↪ Fin m) (K : Rows m) (x : RealSpace m) :
    ∃ a, x ∈ colorSet S e K a := by
  classical
  refine ⟨Finset.univ.filter (fun b => motion S e K b x), fun b => ?_⟩
  simp

theorem velocity_iff {T : Set (RealSpace m)} (hx : x ∈ piece S e T) (v : RealSpace m) :
    velocity S e x v ↔ v ∈ (tangent S e x).range := by
  obtain ⟨B, hb, _, ⟨c⟩⟩ := sheet_piece hx
  have hr := (relative_mem hx).1
  have he (i) : coefficient S e i x (row S e i x) := row_spec ⟨_, (hr.2.2 i).choose_spec.1⟩
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, funext fun i => ?_⟩
    obtain ⟨p, hp, hv⟩ := hu i
    have h := ((c.coeff_iff hb i p).mp hp).2
    change dot (row S e i x) u = v i
    rw [← ((c.coeff_iff hb i _).mp (he i)).2, h]
    exact hv
  · rintro ⟨u, hu⟩
    exact ⟨u, fun i => ⟨_, he i, congrFun hu i⟩⟩

theorem motion_iff {T : Set (RealSpace m)} (hx : x ∈ piece S e T) (hs : S ⊆ W)
    {K : Rows m} (hk : givesRows K P) (b : Flag m) :
    motion S e K b x ↔ CoordinateRanks.label
      (P.plane (fun y => (tangent S e y).range) b.1 x) b.2 := by
  change _ ↔ ∃ v, (v ∈ P.plane _ b.1 x ∧ (∀ i ∈ b.2.1, v i = 0)) ∧ v b.2.2 ≠ 0
  simp only [motion, velocity_iff hx, hk _ x (hs hx.1), Model.mem_plane, and_assoc]

def patch (hs : S ⊆ W) {K : Rows m} (hk : givesRows K P) (e : Fin k ↪ Fin m)
    (a : Color m) : Patch P where
  source := piece S e (colorSet S e K a)
  subset := fun _ hx => hs hx.1
  plane := fun y => (tangent S e y).range
  charts := fun _ hx => ⟨k, piece_sheet hx⟩
  labels := by
    intro j hj x hx y hy
    funext b
    let t : Flag m := (⟨j, Nat.lt_succ_of_le hj⟩, b)
    apply propext
    exact ((motion_iff hx hs hk t).symm.trans ((relative_mem hx).2 t)).trans
      (((relative_mem hy).2 t).symm.trans (motion_iff hy hs hk t))

end Smooth

end SharpLN.Extension
