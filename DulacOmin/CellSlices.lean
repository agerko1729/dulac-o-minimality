module

public import Wilkie.CharbonnelCellBoundaryCompatibility
public import Wilkie.WilkieBoundedCompactification

@[expose] public section

/-!
# Fibres of a cell

This extends the preconnectedness argument in Chernikov's
`CharbonnelCellBoundaryCompatibility` to a prescribed initial block of
coordinates. It also transports the result back from Wilkie's open cube.
-/

noncomputable section
open Set Wilkie

namespace DulacOmin.Cells

def agrees {n : ℕ} (r : ℕ) (x z : RealEuclidean n) : Prop :=
  ∀ i : Fin n, i.val < r → x i = z i

def cut {n : ℕ} (S : Set (RealEuclidean n)) (r : ℕ) (z : RealEuclidean n) :
    Set (RealEuclidean n) :=
  {x | x ∈ S ∧ agrees r x z}

theorem cut_subset {n : ℕ} {S : Set (RealEuclidean n)} {r : ℕ} {z : RealEuclidean n} :
    cut S r z ⊆ S := fun _ h => h.1

theorem cut_full {n r : ℕ} (hr : n ≤ r) (S : Set (RealEuclidean n)) (z : RealEuclidean n) :
    IsPreconnected (cut S r z) := by
  have he (u : RealEuclidean n) (h : u ∈ cut S r z) : u = z :=
    funext fun i => h.2 i (lt_of_lt_of_le i.isLt hr)
  exact (show (cut S r z).Subsingleton from fun _ hx _ hy => (he _ hx).trans (he _ hy).symm).isPreconnected

theorem agrees_left {n k r : ℕ} (hr : r ≤ n) (x z : RealEuclidean (n+k)) :
    agrees r x z ↔ agrees r (realEuclideanTakeLeft x) (realEuclideanTakeLeft z) := by
  constructor
  · exact fun h i hi => h (Fin.castAdd k i) hi
  · intro h i hi
    exact h ⟨i.val,lt_of_lt_of_le hi hr⟩ hi

theorem cut_lift {n r : ℕ} (hr : r ≤ n) (z : RealEuclidean (n+1))
    (S : Set (RealEuclidean n)) (R : RealEuclidean (n+1) → Prop) :
    cut {v | realEuclideanTakeLeft v ∈ S ∧ R v} r z =
      {v | realEuclideanTakeLeft v ∈ cut S r (realEuclideanTakeLeft z) ∧ R v} := by
  ext v
  change ((_ ∧ _) ∧ agrees r v z) ↔ ((_ ∧ _) ∧ _)
  rw [agrees_left hr]
  tauto

theorem cut_conn {n : ℕ} {s : Set (RealEuclidean n)} (h : CharbonnelCellShape n s)
    (r : ℕ) (z : RealEuclidean n) : IsPreconnected (cut s r z) := by
  induction h with
  | unary p =>
      by_cases hn : 1 ≤ r
      · exact cut_full hn _ z
      have hr : r = 0 := by omega
      simpa [cut, agrees, hr] using unaryPiece_isPreconnected p
  | @graph n base _ _ f hf ih =>
      by_cases hr : r ≤ n
      · unfold charbonnelRestrictedGraph
        rw [cut_lift hr]
        exact isPreconnected_charbonnelRestrictedGraph (ih _) f (hf.mono cut_subset)
      exact cut_full (by omega) _ z
  | @band n base _ _ f g hf hg hfg ih =>
      by_cases hr : r ≤ n
      · unfold charbonnelOpenBand
        rw [cut_lift hr]
        exact isPreconnected_charbonnelOpenBand (ih _) f g
          (hf.mono cut_subset) (hg.mono cut_subset) (fun x hx => hfg x hx.1)
      exact cut_full (by omega) _ z
  | @lowerRay n base _ _ g hg ih =>
      by_cases hr : r ≤ n
      · unfold charbonnelLowerRayCell
        rw [cut_lift hr]
        exact isPreconnected_charbonnelLowerRayCell (ih _) g (hg.mono cut_subset)
      exact cut_full (by omega) _ z
  | @upperRay n base _ _ f hf ih =>
      by_cases hr : r ≤ n
      · unfold charbonnelUpperRayCell
        rw [cut_lift hr]
        exact isPreconnected_charbonnelUpperRayCell (ih _) f (hf.mono cut_subset)
      exact cut_full (by omega) _ z
  | @cylinder n base _ _ ih =>
      by_cases hr : r ≤ n
      · have he : cut (charbonnelCylinderCell base) r z =
            charbonnelCylinderCell (cut base r (realEuclideanTakeLeft z)) := by
          ext v
          exact and_congr_right fun _ => agrees_left hr v z
        rw [he]
        exact isPreconnected_charbonnelCylinderCell (ih _)
      exact cut_full (by omega) _ z

theorem bounded_open (n : ℕ) : IsOpenMap (wilkieBoundedMap n) := by
  have ho : IsOpen (wilkieOpenCube n) := by
    simp only [wilkieOpenCube, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have he : wilkieBoundedMap n = Subtype.val ∘ wilkieBoundedHomeomorph n :=
    funext fun x => (wilkieBoundedHomeomorph_coe_apply n x).symm
  rw [he]
  exact ho.isOpenMap_subtype_val.comp (wilkieBoundedHomeomorph n).isOpenMap

theorem fixed_block {p q : ℕ} (x z : RealEuclidean (p+q)) :
    agrees p x z ↔ realEuclideanTakeLeft x = realEuclideanTakeLeft z := by
  rw [agrees_left (le_refl p)]
  exact ⟨fun h => funext fun i => h i i.isLt, fun h => by rw [h]; exact fun _ _ => rfl⟩

theorem free_fibre {p q : ℕ} {s : Set (RealEuclidean (p+q))}
    (hs : CharbonnelCellShape (p+q) s) (hin : s ⊆ wilkieOpenCube (p+q))
    (t : RealEuclidean p) :
    IsPreconnected {v : RealEuclidean q | realEuclideanAppend t v ∈ wilkieBoundedPreimage s} := by
  let z := realEuclideanAppend (wilkieBoundedMap p t) (0 : RealEuclidean q)
  let A := cut s p z
  have hA : IsPreconnected A := cut_conn hs p z
  have hr : A ⊆ range (wilkieBoundedMap (p+q)) := by
    intro u hu
    obtain ⟨v,_,hv⟩ := wilkieBoundedMap_surjOn_openCube (p+q) (hin hu.1)
    exact ⟨v,hv⟩
  have hc := hA.preimage_of_isOpenMap (wilkieBoundedMap_injective (p+q))
    (bounded_open (p+q)) hr
  let R : RealEuclidean (p+q) → RealEuclidean q := realEuclideanTakeRight
  have hR : Continuous R := continuous_pi fun i => continuous_apply _
  have he : {v : RealEuclidean q | realEuclideanAppend t v ∈ wilkieBoundedPreimage s} =
      R '' (wilkieBoundedMap (p+q) ⁻¹' A) := by
    ext v
    constructor
    · intro hv
      refine ⟨_, ⟨hv, (fixed_block _ _).mpr ?_⟩, realEuclideanTakeRight_append t v⟩
      simp [z, wilkieBoundedMap_append]
    · rintro ⟨u,⟨hu,hp⟩,rfl⟩
      have heq : realEuclideanTakeLeft u = t := by
        apply wilkieBoundedMap_injective p
        have e := (fixed_block _ _).mp hp
        simp only [z,realEuclideanTakeLeft_append] at e
        exact e
      change wilkieBoundedMap _ (realEuclideanAppend t (realEuclideanTakeRight u)) ∈ s
      rwa [← heq, realEuclideanAppend_takeLeft_takeRight]
  rw [he]
  exact hc.image R hR.continuousOn

end DulacOmin.Cells
