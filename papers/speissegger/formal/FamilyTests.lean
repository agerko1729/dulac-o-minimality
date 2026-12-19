module

public import FamilyHeights
public import StrataBase

/-! # Horizontal cuts with the parameters held fixed -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open FamilyQuestion (fibre)

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {n : ℕ} {V : A × Plane → Plane} {F : Fin n → A × ℝ → ℝ}

def family {X : Type} (S : A → Set X) : Set (A × X) := {p | p.2 ∈ S p.1}

abbrev Template (n : ℕ) := Fin n ⊕ (Option (Fin n) × Option (Fin n))

def template (f : Fin n → Height) : Template n → Set Plane
  | .inl i => graph univ (f i)
  | .inr (l,u) => strip univ (l.map f) (u.map f)

theorem template_cover (f : Fin n → Height) : templates (range f) ⊆ range (template f) := by
  have h (v) (hv : v ∈ levels (range f)) : ∃ i : Option (Fin n), i.map f = v := by
    rcases hv with rfl | ⟨_,⟨i,rfl⟩,rfl⟩
    · exact ⟨none,rfl⟩
    exact ⟨some i,rfl⟩
  rintro _ (⟨_,⟨i,rfl⟩,rfl⟩ | ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  obtain ⟨i,rfl⟩ := h _ ha
  obtain ⟨j,rfl⟩ := h _ hb
  exact ⟨.inr (i,j),rfl⟩

def atHeights (F : Fin n → A × ℝ → ℝ) (a : A) (i : Fin n) := atParam (F i) a

theorem template_named (hf : ∀ i, Orders.Map L (F i)) (s : Template n) :
    Defined L (family fun a => template (atHeights F a) s) := by
  let p := Orders.Map.var (L := L) (X := A × Plane)
  let t := p.fst.pair p.snd.fst
  rcases s with i | ⟨l,u⟩
  · exact Defined.univ.inter ((t.map (hf i)).eq p.snd.snd)
  cases l <;> cases u
  · exact Defined.univ.inter (Defined.univ.inter Defined.univ)
  · exact Defined.univ.inter (Defined.univ.inter (p.snd.snd.lt (t.map (hf _))))
  · exact Defined.univ.inter (((t.map (hf _)).lt p.snd.snd).inter Defined.univ)
  · exact Defined.univ.inter (((t.map (hf _)).lt p.snd.snd).inter (p.snd.snd.lt (t.map (hf _))))

abbrev Test (n : ℕ) := ((Fin n × Fin n) ⊕ Fin n) ⊕ (Template n × (Bool × Bool))

def test (v : Plane → Plane) (f : Fin n → Height) : Test n → Set ℝ
  | .inl (.inl (i,j)) => {x | f i x < f j x}
  | .inl (.inr i) => {x | determinant v (f i) x ≠ 0}
  | .inr (s,j) => Prod.fst '' (template f s ∩ labels v j)

theorem test_cover (v : Plane → Plane) (f : Fin n → Height) :
    tests v (range (labels v)) (range f) ⊆ range (test v f) := by
  rintro _ ((⟨⟨_,_⟩,⟨⟨i,rfl⟩,⟨j,rfl⟩⟩,rfl⟩ | ⟨_,⟨i,rfl⟩,rfl⟩) |
    ⟨⟨D,_⟩,⟨hd,⟨j,rfl⟩⟩,rfl⟩)
  · exact ⟨.inl (.inl (i,j)),rfl⟩
  · exact ⟨.inl (.inr i),rfl⟩
  obtain ⟨s,rfl⟩ := template_cover f hd
  exact ⟨.inr (s,j),rfl⟩

def testFamily (V : A × Plane → Plane) (F : Fin n → A × ℝ → ℝ) (i : Test n) :=
  family fun a => test (atParam V a) (atHeights F a) i

theorem test_named (hv : Orders.Map L V) (hf : ∀ i, Orders.Map L (F i)) (i : Test n) :
    Defined L (testFamily V F i) := by
  rcases i with (⟨i,j⟩ | i) | ⟨s,j⟩
  · exact (hf i).lt (hf j)
  · let p := Orders.Map.var (L := L) (X := A × ℝ)
    let w := (p.fst.pair (p.snd.pair (hf i))).map hv
    exact (((w.fst.mul (hf i).dF).sub w.snd).test .origin).compl
  let H := family (fun a => template (atHeights F a) s) ∩ labels V j
  have h : Defined L {w : (A × ℝ) × ℝ | assoc w ∈ H} :=
    assoc_named.test ((template_named hf s).inter (labels_named hv j))
  convert h.ex using 1
  ext ⟨a,x⟩
  change x ∈ Prod.fst '' (template (atHeights F a) s ∩ labels (atParam V a) j) ↔
    ∃ y, (x,y) ∈ template (atHeights F a) s ∧ (x,y) ∈ fibre (labels V j) a
  rw [labels_at]
  constructor
  · rintro ⟨⟨z,y⟩,hm,rfl⟩
    exact ⟨y,hm⟩
  rintro ⟨y,hm⟩
  exact ⟨(x,y),hm,rfl⟩

def baseCuts (V : A × Plane → Plane) (F : Fin n → A × ℝ → ℝ) :=
  rims (testFamily V F) ∪ ⋃ i, (diffSet (F i))ᶜ ∪ (diffSet (dF (F i)))ᶜ

theorem base_named (hv : Orders.Map L V) (hf : ∀ i, Orders.Map L (F i)) :
    Defined L (baseCuts V F) :=
  (rims_named (test_named hv hf)).union
    (.finite_iUnion fun i => (hf i).diffSet.compl.union (hf i).dF.diffSet.compl)

theorem base_finite (hv : Orders.Map L V) (hf : ∀ i, Orders.Map L (F i)) (ht : Tame L) (a : A) :
    (fibre (baseCuts V F) a).Finite := by
  have h {f : A × ℝ → ℝ} (hm : Orders.Map L f) : (fibre (diffSet f)ᶜ a).Finite :=
    ht.smooth (((Orders.Map.const a).pair Orders.Map.var).map hm)
  have he : fibre (baseCuts V F) a = fibre (rims (testFamily V F)) a ∪
      ⋃ i, fibre (diffSet (F i))ᶜ a ∪ fibre (diffSet (dF (F i)))ᶜ a := by
    ext x
    simp [baseCuts,fibre]
  rw [he]
  exact (rims_finite (test_named hv hf) ht a).union
    (finite_iUnion fun i => (h (hf i)).union (h (hf i).dF))

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem base_ready {a : A} (he : (fibre (baseCuts V F) a).Finite)
    {I : Set ℝ} (hi : I ∈ intervals (fibre (baseCuts V F) a)) :
    Ready (atParam V a) (range (labels (atParam V a))) (heights F a) I := by
  constructor
  · intro D hd x hx y hy hm
    obtain ⟨i,rfl⟩ := test_cover _ _ hd
    exact agrees (intervals_open he hi).2.1
      (fun z hz hk => intervals_sub hi hz (.inl ⟨i,hk⟩)) hx hy hm
  rintro _ ⟨i,rfl⟩
  have hk (x) (hx : x ∈ I) : (a,x) ∉ (diffSet (F i))ᶜ ∪ (diffSet (dF (F i)))ᶜ :=
    fun h => intervals_sub hi hx (.inr (mem_iUnion_of_mem i h))
  exact ⟨fun x hx => not_not.mp (fun h => hk x hx (.inl h)),
    fun x hx => (show DifferentiableAt ℝ (deriv (atParam (F i) a)) x from
      not_not.mp (fun h => hk x hx (.inr h))).continuousAt.continuousWithinAt⟩

end Speissegger.Strata.Family
