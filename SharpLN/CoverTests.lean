module

public import SharpLN.FirstCover
public import SharpLN.OrderedCover

@[expose] public section

/-!
# The second family of base tests (§8.2)

Keep the two compact sets describing each piece of
the first cover. Add pairwise comparisons and input
labels on the compact graphs of its open pieces.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {f g b n : ℕ} {R : Blocks} {X : Finset (Compact (n+1))}

namespace ArrayCover

variable (A : ArrayCover R b f X)

abbrev OpenIndex := {i : Fin A.m // IsOpen (A.part i)}

noncomputable instance : Fintype A.OpenIndex := Fintype.ofFinite _

def familyAt (i : A.OpenIndex) : WallArray R X (A.part i) b f := (A.array i i.property).some

abbrev WallIndex := Σ i : A.OpenIndex, Fin (A.familyAt i).m

def graphAt (j : A.WallIndex) := (A.familyAt j.1).support j.2

abbrev Tests := (Fin A.m × Bool) ⊕ (A.WallIndex × (A.WallIndex ⊕ X))

def tests : A.Tests → Compact n
  | .inl (i,false) => (A.data i).outer
  | .inl (i,true) => (A.data i).gap
  | .inr (i,.inl j) => wallTest (A.graphAt i) (A.graphAt j)
  | .inr (i,.inr K) => wallTest (A.graphAt i) K.val

theorem tests_count (H : ℕ → ℕ) (hb : 2 ≤ b) (hx : X.card ≤ b^f) :
    Fintype.card A.Tests ≤ b^iter H f 2 := by
  let g := grow H f
  let t := Fintype.card A.WallIndex
  have ha : Fintype.card A.OpenIndex ≤ b^f := calc
    _ ≤ A.m := by simpa using Fintype.card_le_of_injective (fun i : A.OpenIndex => i.val) Subtype.val_injective
    _ ≤ _ := A.count
  have hc : t ≤ b^g := (card_sigma (fun j => (A.familyAt j).count)).trans
    ((Nat.le_add_right _ 2).trans (mul_bound H hb ha le_rfl))
  have hq : b^f ≤ b^g := power_le hb (grow_le H f)
  have hx' := hx.trans hq
  have hm := A.count.trans hq
  have he : Fintype.card A.Tests = A.m*2 + t*(t+X.card) := by
    simp only [Tests,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,t]
  rw [he,mul_add]
  have h₁ := Nat.mul_le_mul hc hc
  have h₂ := Nat.mul_le_mul hc hx'
  have h₃ : b^g ≤ b^g*b^g := Nat.le_mul_of_pos_right _ (by positivity)
  have h₄ := expand_product H hb g
  change A.m*2+(t*t+t*X.card) ≤ b^grow H g
  omega

theorem tests_cost (h : Estimates R H E U V) (hb : 2 ≤ b)
    (hx : ∀ K ∈ X, Fits R b f K) (i : A.Tests) : Fits R b (iter H f 2) (A.tests i) := by
  have hg (i : A.WallIndex) : Fits R b f (A.graphAt i) := (A.familyAt i.1).fits i.2
  have ht (a b' : Compact (n+1)) (ha : Fits R b f a) (hb' : Fits R b f b') :
      Fits R b (iter H f 2) (wallTest a b') :=
    ((h.inter hb ha hb').project (left n 1)).mono hb (grow_le _ _)
  rcases i with ⟨i,v⟩ | ⟨i,j | K⟩
  · cases v
    · exact (A.data i).outer_cost.mono hb (iter_le H f 2)
    · exact (A.data i).gap_cost.mono hb (iter_le H f 2)
  · exact ht _ _ (hg i) (hg j)
  · exact ht _ _ (hg i) (hx _ K.property)

variable (Q : Cover R b g (testFamily A.tests) (openBox n))

/-- Each nonempty new piece lies in a single old piece.
Open new pieces must lie in open old pieces. -/
theorem inside_open (j : Fin Q.m) (ho : IsOpen (Q.part j)) :
    ∃ i : A.OpenIndex, Q.part j ⊆ A.part i := by
  obtain ⟨x,hx⟩ := (Q.piece j).connected.1
  obtain ⟨i,hi⟩ := A.covers x ((Q.piece j).inside hx)
  have hsub : Q.part j ⊆ A.part i := by
    intro y hy
    have h (v) := Q.same j (mem_testFamily A.tests (.inl (i,v))) hx hy
    rw [(A.data i).difference] at hi ⊢
    exact ⟨(h false).mp hi.1,fun hh => hi.2 ((h true).mpr hh)⟩
  exact ⟨⟨i,(A.data i).open_of_contains hsub ho (Q.piece j).connected.1⟩,hsub⟩

theorem covers_open (h : Estimates R H E U V) (hb : 2 ≤ b) (hfg : f ≤ g)
    (j : Fin Q.m) (ho : IsOpen (Q.part j)) :
    Nonempty (Cover R b (iter H g 6) X (stripOver (Q.part j))) := by
  obtain ⟨i,hi⟩ := A.inside_open Q j ho
  refine h.ordered_cover hb (Q.piece j) (A.familyAt i) hfg hi ?_ ?_
  · intro u v
    exact Q.compatible j _ (mem_testFamily A.tests (.inr (⟨i,u⟩,.inl ⟨i,v⟩)))
  · intro u K hK
    exact Q.compatible j _ (mem_testFamily A.tests (.inr (⟨i,u⟩,.inr ⟨K,hK⟩)))

end ArrayCover

end

end SharpLN.Presentation.CompactInduction
