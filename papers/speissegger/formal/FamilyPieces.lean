module

public import FamilyTests
public import JointQuestion

/-! # Jointly definable spherical cells, padded with empty fibres -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open FamilyQuestion (fibre)

variable {A : Type} {m : ℕ} {X : A × Space → Space}
  {W : Fin m → Set (A × Plane)} {g : A → Set Plane → Bool}

def piece (X : A × Space → Space) (W : Fin m → Set (A × Plane))
    (g : A → Set Plane → Bool) (b : Bool) (i : Fin m) (a : A) : Set Space :=
  let H := fibre (W i) a
  {y | (∀ z ∈ H, planeField (atParam X a) z ≠ 0) ∧ g a H = b ∧ y ∈ liftPoint '' H}

theorem piece_eq {b : Bool} {i : Fin m} {a : A}
    (h : fibre (W i) a ∈ selected (planeField (atParam X a)) (cells W a) (g a) b) :
    piece X W g b i a = liftPoint '' fibre (W i) a :=
  Set.ext fun _ => ⟨fun t => t.2.2,fun t => ⟨h.2.1,h.2.2,t⟩⟩

theorem piece_mem {b : Bool} {i : Fin m} {a : A} (h : (piece X W g b i a).Nonempty) :
    fibre (W i) a ∈ selected (planeField (atParam X a)) (cells W a) (g a) b := by
  obtain ⟨_,hn,hb,z,hz,_⟩ := h
  exact ⟨⟨⟨z,hz⟩,i,rfl⟩,hn,hb⟩

theorem through_iff (a : A) (H : Set Space) :
    H ∈ through (atParam X a) (cells W a) (g a) ↔
      H.Nonempty ∧ ∃ i, piece X W g false i a = H := by
  constructor
  · rintro ⟨D,hD,rfl⟩
    obtain ⟨i,rfl⟩ := hD.1.2
    exact ⟨hD.1.1.image _,i,piece_eq hD⟩
  rintro ⟨hne,i,rfl⟩
  have h := piece_mem hne
  exact ⟨_,h,(piece_eq h).symm⟩

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem lift_named : Orders.Map L liftPoint := by
  let z := Orders.Map.var (L := L) (X := Plane)
  let two := Orders.Map.const (L := L) (X := Plane) (2:ℝ)
  let s := ((Orders.Map.const 1).add (z.fst.mul z.fst)).add (z.snd.mul z.snd)
  exact (((two.mul z.fst).div s).pair ((two.mul z.snd).div s)).pair
    ((Orders.Map.const 1).sub (two.div s))

theorem piece_named (hv : Orders.Map L (fun w : A × Plane => planeField (atParam X w.1) w.2))
    (h : Uniform L (fun w => planeField (atParam X w.1) w.2) W g) (b : Bool) (i : Fin m) :
    Defined L (family (piece X W g b i)) := by
  obtain ⟨hd,hg⟩ := h.1 i
  have hr : Defined L {a | ∀ z ∈ fibre (W i) a, planeField (atParam X a) z ≠ 0} := by
    have k : Defined L {w : A × Plane | w ∈ W i} := hd
    exact (k.imp (hv.test .origin).compl).every
  have hf : Defined L {a | g a (fibre (W i) a) = b} := by
    cases b
    · simp only [← Bool.not_eq_true]
      exact hg.compl
    exact hg
  let t := Orders.Map.var (L := L) (X := (A × Space) × Plane)
  have hm : Defined L {p : (A × Space) × Plane | (p.1.1,p.2) ∈ W i ∧ liftPoint p.2 = p.1.2} :=
    ((t.fst.fst.pair t.snd).test hd).inter ((t.snd.map lift_named).eq t.fst.snd)
  let p := Orders.Map.var (L := L) (X := A × Space)
  exact (p.fst.test hr).inter ((p.fst.test hf).inter hm.ex)

end Speissegger.Strata.Family
