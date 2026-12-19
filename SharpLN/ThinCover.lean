module

public import SharpLN.CoverIndices
public import SharpLN.LiftPieces

@[expose] public section

/-!
# The compact cover over a thin base (§8.3)

The two projected cylinders determine the chart
image by a difference of compact tests. Intersect
each input with the enclosing cylinder and project
it to the smaller arity before taking a cover.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {f g b n k d : ℕ} {R : Blocks}
variable {B : Set (RealSpace n)} {X : Finset (Compact (n+1))}

def lowerTests (hB : Piece R b f B) (c : CellChart B k) (X : Finset (Compact (n+1))) :
    Bool ⊕ X → Compact (k+1)
  | .inl false => product (projectSet c.index hB.outer) (cube 1)
  | .inl true => product (projectSet c.index hB.gap) (cube 1)
  | .inr K => projectSet c.extendIndex (restrictCompact K.val hB.outer)

private theorem cyl_test (K : Compact k) (z : RealSpace (k+1)) (hz : z ∈ openBox (k+1)) :
    z ∈ product K (cube 1) ↔ Fin.init z ∈ K := by
  have hb := openBox_sub (k+1) hz
  rw [mem_product]
  exact ⟨fun hh => hh.1,fun hh => ⟨hh,fun _ => hb.1 _,fun _ => hb.2 _⟩⟩

theorem strip_test (hB : Piece R b f B) (c : CellChart B k)
    (z : RealSpace (k+1)) (hz : z ∈ openBox (k+1)) :
    z ∈ stripOver (project c.index '' B) ↔
      z ∈ lowerTests hB c X (.inl false) ∧ z ∉ lowerTests hB c X (.inl true) := by
  simp only [lowerTests,cyl_test _ _ hz]
  have ht := (openBox_strip k ▸ hz).2
  change (Fin.init z ∈ project c.index '' B ∧ _) ↔
    Fin.init z ∈ project c.index '' (hB.outer : Set (RealSpace n)) ∧
      Fin.init z ∉ project c.index '' (hB.gap : Set (RealSpace n))
  rw [hB.outer_eq,hB.gap_eq,c.image_difference]
  exact ⟨fun h => h.1,fun h => ⟨h,ht⟩⟩

theorem lower_test_iff (hB : Piece R b f B) (c : CellChart B k)
    (K : X) {z : RealSpace (n+1)} (hz : z ∈ stripOver B) :
    project c.extendIndex z ∈ lowerTests hB c X (.inr K) ↔ z ∈ K.val := by
  have hs := c.backedBy_strip (c.backedBy_closure hB.outer_eq)
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,he⟩
    have hp : y ∈ stripOver B := hs.2 _ hy' ⟨z,hz,he.symm⟩
    have hu := c.stripChart.recover y hp
    have hv := c.stripChart.recover z hz
    have he' : y = z := hu.symm.trans ((congrArg c.stripChart.decode he).trans hv)
    exact he' ▸ hy
  · exact fun hy => ⟨z,⟨hy,hs.1 hz⟩,rfl⟩

theorem Estimates.thin_cover (h : Estimates R H E U V) (hb : 2 ≤ b) (hB : Piece R b f B)
    (ho : ¬ IsOpen B) (hx : X.card ≤ b^f) (hm : ∀ K ∈ X, Fits R b f K)
    (hr : Ready R H b n d) : Nonempty (Cover R b (iter H f (2+d+5)) X (stripOver B)) := by
  classical
  obtain ⟨k,hk,⟨c⟩⟩ := hB.thin ho
  let a := iter H f 2
  let g := iter H a d
  let T := lowerTests hB c X
  have hfa : f ≤ a := iter_le _ _ _
  have hag : a ≤ g := iter_le _ _ _
  have h₁ : grow H f ≤ a := grow_le _ _
  have ha : k+1+2 ≤ a := by have := hB.room; omega
  have hcnt : Fintype.card (Bool ⊕ X) ≤ b^a := by
    have hi := expand_linear H hb f
    have hu := power_le hb h₁
    simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_coe]
    omega
  have ht (i) : Fits R b a (T i) := by
    rcases i with v | K
    · cases v
      · exact (h.cylinder hb (hB.outer_cost.project _)).mono hb h₁
      · exact (h.cylinder hb (hB.gap_cost.project _)).mono hb h₁
    · exact (h.restrict hb (hm _ K.property) hB.outer_cost).project _
  obtain ⟨Q⟩ := hr.array (by omega : k+1 ≤ n) T ha hcnt ht
  let W := stripOver (project c.index '' B)
  let I := {i : Fin Q.m // Q.part i ⊆ W}
  let P (i : I) := c.stripChart.lift (Q.part i)
  have hu (i : I) := h.lift_strip hb c (hB.mono hb (hfa.trans hag)) i.property (Q.piece i) (Q.base i)
  have hi : Fintype.card I ≤ b^iter H g 5 := calc
    _ ≤ Q.m := by simpa using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
    _ ≤ _ := Q.count.trans (power_le hb (iter_le H g 5))
  have hc (z : RealSpace (n+1)) (hz : z ∈ stripOver B) : ∃ i, z ∈ P i := by
    let x := project c.extendIndex z
    have hw : x ∈ W := by
      unfold W
      rw [← c.project_strip]
      exact mem_image_of_mem _ hz
    have hbox : z ∈ openBox (n+1) := by rw [openBox_strip]; exact ⟨hB.inside hz.1,hz.2⟩
    have hbox' : x ∈ openBox (k+1) := fun i => hbox _
    obtain ⟨j,hj⟩ := Q.covers x hbox'
    have hs : Q.part j ⊆ W := by
      intro y hy
      have hm (v) := Q.same j (mem_testFamily T (.inl v)) hj hy
      obtain ⟨h₁,h₂⟩ := (strip_test (X := X) hB c x hbox').mp hw
      exact (strip_test (X := X) hB c y ((Q.piece j).inside hy)).mpr
        ⟨(hm false).mp h₁,fun hh => h₂ ((hm true).mpr hh)⟩
    exact ⟨⟨j,hs⟩,hz,hj⟩
  have hp (i : I) (K : Compact (n+1)) (hK : K ∈ X) :
      P i ⊆ K ∨ Disjoint (P i) (K : Set (RealSpace (n+1))) := by
    let v : X := ⟨K,hK⟩
    rcases Q.compatible i.val _ (mem_testFamily T (.inr v)) with hh | hh
    · exact .inl fun z hz => (lower_test_iff hB c v hz.1).mp (hh hz.2)
    · exact .inr (Set.disjoint_left.mpr fun z hz hm =>
        Set.disjoint_left.mp hh hz.2 ((lower_test_iff hB c v hz.1).mpr hm))
  rw [iter_append,iter_append H f 2 d]
  exact ⟨.ofIndex hi P (fun i => (hu i).1) (fun i => (hu i).2) hc hp⟩

end

end SharpLN.Presentation.CompactInduction
