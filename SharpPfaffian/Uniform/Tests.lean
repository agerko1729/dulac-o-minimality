module

public import SharpPfaffian.Uniform.Pieces
public import SharpLN.ThinCover
public import SharpLN.CoverTests

@[expose] public section

/-!
# Bounds on the tests of the two base covers

Thin pieces use the lower-dimensional coordinate chart. Above
open pieces the first cover supplies the limiting walls and the
second cover tests their order and labels.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity
open Presentation.CompactInduction (lowerTests testFamily mem_testFamily lower_test_iff strip_test collect_walls)

set_option autoImplicit false

noncomputable section

variable {U H : ℕ → ℕ} {f g b n k d : ℕ} {R : Blocks}
variable {B : Set (RealSpace n)} {X : Finset (Compact (n+1))}

theorem Estimates.thin_cover (h : Estimates R U H) (hb : 2 ≤ b) (hB : Piece R H b f B)
    (ho : ¬ IsOpen B) (hx : X.card ≤ size H b f) (hm : ∀ K ∈ X, Fits R H b f K)
    (hr : Ready R U H b n d) : Nonempty (Cover R H b (iter U f (2+d+5)) X (stripOver B)) := by
  classical
  obtain ⟨k,hk,⟨c⟩⟩ := hB.thin ho
  let a := iter U f 2
  let g := iter U a d
  let T := lowerTests hB c X
  have hfa : f ≤ a := iter_le _ _ _
  have hag : a ≤ g := iter_le _ _ _
  have h₁ : grow U f ≤ a := grow_le _ _
  have ha : k+1+2 ≤ a := by have := hB.room; omega
  have hcnt : Fintype.card (Bool ⊕ X) ≤ size H b a := by
    have hi := linear h.monoH hb U f
    have hu := size_mono h.monoH hb h₁
    simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_coe]
    omega
  have ht (i) : Fits R H b a (T i) := by
    rcases i with v | K
    · cases v
      · exact fits_mono (h.cylinder hb (hB.outer_cost.project _)) h.monoH hb h₁
      · exact fits_mono (h.cylinder hb (hB.gap_cost.project _)) h.monoH hb h₁
    · exact (h.restrict hb (hm _ K.property) hB.outer_cost).project _
  obtain ⟨Q⟩ := hr.array (by omega : k+1 ≤ n) T ha hcnt ht
  let W := stripOver (project c.index '' B)
  let I := {i : Fin Q.m // Q.part i ⊆ W}
  let P (i : I) := c.stripChart.lift (Q.part i)
  have hu (i : I) := h.lift_strip hb c (piece_mono hB h.monoH hb (hfa.trans hag)) i.property (Q.piece i) (Q.base i)
  have hi : Fintype.card I ≤ size H b (iter U g 5) := calc
    _ ≤ Q.m := by simpa using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
    _ ≤ _ := Q.count.trans (size_mono h.monoH hb (iter_le U g 5))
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
  rw [iter_append,iter_append U f 2 d]
  exact ⟨.ofIndex hi P (fun i => (hu i).1) (fun i => (hu i).2) hc hp⟩

open MeasureTheory in
theorem Estimates.first_cover (h : Estimates R U H) (hb : 2 ≤ b) (hn : n+1+2 ≤ f)
    (hc : X.card ≤ size H b f) (hx : ∀ K ∈ X, Fits R H b f K) (hr : Ready R U H b n d) :
    Nonempty (ArrayCover R H b (iter U f (6+d+3)) X) := by
  classical
  let a := iter U f 6
  let g := iter U a d
  let t := iter U g 2
  have hfa : f ≤ a := iter_le U f 6
  have hag : a ≤ g := iter_le U a d
  have hgt : g ≤ t := iter_le U g 2
  have hft : f ≤ t := hfa.trans (hag.trans hgt)
  choose Z hz hnull hwall using fun K : X => h.open_estimate hb (hx K.val K.property)
  have hcnt : Fintype.card X ≤ size H b a := by simpa using hc.trans (size_mono h.monoH hb hfa)
  obtain ⟨P⟩ := hr.array le_rfl Z (show n+2 ≤ a by omega) hcnt hz
  have hget (i : Fin P.m) (ho : IsOpen (P.part i)) : Nonempty (WallArray R H b (grow U t) X (P.part i)) := by
    have hdis (K : X) : Disjoint (P.part i) (Z K : Set (RealSpace n)) := by
      rcases P.compatible i (Z K) (mem_testFamily Z K) with hu | hu
      · have hv := measure_mono_null hu (hnull K)
        have hp := ho.measure_pos volume (P.piece i).connected.1
        rw [hv] at hp
        exact hp.false.elim
      · exact hu
    have hwi (K : X) : Nonempty (WallList R K.val (P.part i) t (size H b t)) :=
      hwall K _ g hag (P.piece i).levels (P.piece i).connected (hdis K)
    obtain ⟨M⟩ := collect_walls U (radix_large hb H t) (hn.trans hft)
      (hc.trans (size_mono h.monoH hb hft)) (P.piece i).inside (fun K => (hwi K).some)
    exact ⟨move_array M (Nat.pow_le_pow_left (radix_mono h.monoH hb (grow_le U t)) _)⟩
  have he : iter U f (6+d+3) = grow U t := by rw [iter_append,iter_append U f 6 d]; rfl
  rw [he]
  have hu := hgt.trans (grow_le U t)
  exact ⟨⟨P.m,P.count.trans (size_mono h.monoH hb hu),P.part,fun i => piece_mono (P.piece i) h.monoH hb hu,
    P.covers,hget⟩⟩

variable (A : ArrayCover R H b f X)

theorem tests_cost (h : Estimates R U H) (hb : 2 ≤ b)
    (hx : ∀ K ∈ X, Fits R H b f K) (i : A.Tests) : Fits R H b (iter U f 2) (A.tests i) := by
  have hg (i : A.WallIndex) : Fits R H b f (A.graphAt i) := (A.familyAt i.1).fits i.2
  have ht (a b' : Compact (n+1)) (ha : Fits R H b f a) (hb' : Fits R H b f b') :
      Fits R H b (iter U f 2) (wallTest a b') :=
    fits_mono ((h.inter hb ha hb').project (left n 1)) h.monoH hb (grow_le _ _)
  rcases i with ⟨i,v⟩ | ⟨i,j | K⟩
  · cases v
    · exact fits_mono (A.data i).outer_cost h.monoH hb (iter_le U f 2)
    · exact fits_mono (A.data i).gap_cost h.monoH hb (iter_le U f 2)
  · exact ht _ _ (hg i) (hg j)
  · exact ht _ _ (hg i) (hx _ K.property)

variable (Q : Cover R H b g (testFamily A.tests) (openBox n))

/-- Each nonempty new piece lies in a single old piece.
Open new pieces must lie in open old pieces. -/
private theorem inside_open (j : Fin Q.m) (ho : IsOpen (Q.part j)) :
    ∃ i : A.OpenIndex, Q.part j ⊆ A.part i := by
  obtain ⟨x,hx⟩ := (Q.piece j).connected.1
  obtain ⟨i,hi⟩ := A.covers x ((Q.piece j).inside hx)
  have hsub : Q.part j ⊆ A.part i := by
    intro y hy
    have h (v) := Q.same j (mem_testFamily A.tests (.inl (i,v))) hx hy
    rw [(A.data i).difference] at hi ⊢
    exact ⟨(h false).mp hi.1,fun hh => hi.2 ((h true).mpr hh)⟩
  exact ⟨⟨i,(A.data i).open_of_contains hsub ho (Q.piece j).connected.1⟩,hsub⟩

theorem covers_open (h : Estimates R U H) (hb : 2 ≤ b) (hfg : f ≤ g)
    (j : Fin Q.m) (ho : IsOpen (Q.part j)) :
    Nonempty (Cover R H b (iter U g 6) X (stripOver (Q.part j))) := by
  obtain ⟨i,hi⟩ := inside_open A Q j ho
  refine h.ordered_cover hb (Q.piece j) (A.familyAt i) hfg hi ?_ ?_
  · intro u v
    exact Q.compatible j _ (mem_testFamily A.tests (.inr (⟨i,u⟩,.inl ⟨i,v⟩)))
  · intro u K hK
    exact Q.compatible j _ (mem_testFamily A.tests (.inr (⟨i,u⟩,.inr ⟨K,hK⟩)))

end

end SharpLN.Uniform
