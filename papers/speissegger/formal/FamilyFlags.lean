module

public import FamilyTests
public import StrataPlanar

/-! # A jointly definable test for points and transverse arcs -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open FamilyQuestion (fibre)

variable {v : Plane → Plane} {D : Set ℝ} {G : Set Height} {C : ℝ → Set ℝ}
  {S : Set (Set Plane)} {H : Set Plane}

def marked (v : Plane → Plane) (D : Set ℝ) (G : Set Height) (C : ℝ → Set ℝ) :=
  {p : Plane | (p.1 ∈ D ∧ (p.2 ∈ C p.1 ∨ (v p).1 ≠ 0)) ∨
    (p.1 ∉ D ∧ ∃ f ∈ G, f p.1 = p.2 ∧ determinant v f p.1 ≠ 0)}

def markedFlag (M H : Set Plane) : Bool := by
  classical
  exact decide (H ∩ M).Nonempty

theorem markedFlag_spec (M H : Set Plane) : markedFlag M H = true ↔ (H ∩ M).Nonempty := by
  simp [markedFlag]

theorem layer_flag (hd : D.Finite) (hg : G.Finite) (hr : ∀ I ∈ intervals D, Ready v S G I)
    (hh : H ∈ layers D G) : Shape v H (markedFlag (marked v D G C) H) := by
  obtain ⟨I,hi,hH⟩ := mem_iUnion₂.mp hh
  have ho := intervals_open hd hi
  have h := hr _ hi
  by_cases hm : (H ∩ marked v D G C).Nonempty
  · rw [(markedFlag_spec _ _).mpr hm]
    obtain ⟨q,hq,k⟩ := hm
    have hx := stack_fst hH hq
    obtain ⟨_,f,hf,he,hn⟩ := k.resolve_left (fun t => intervals_sub hi hx t.1)
    rw [stack_at hH hq,graph_tile h.ordered hx hf he]
    exact .arc ho (h.2 f hf) (fun x hx' => iff_of_true
      (h.1 _ (.inl (.inr ⟨f,hf,rfl⟩)) _ hx _ hx' hn) rfl)
  have he : markedFlag (marked v D G C) H = false := by simp [markedFlag,hm]
  rw [he]
  rcases classifies h.ordered hg hH with ⟨f,hf,rfl⟩ | ⟨l,hl,u,hu,rfl,hne⟩
  · apply Shape.arc ho (h.2 _ hf)
    exact fun x hx => iff_of_false (fun hn =>
      hm ⟨(x,f x),⟨hx,rfl⟩,.inr ⟨intervals_sub hi hx,f,hf,rfl,hn⟩⟩) (by decide)
  have hk (w) (hw : w ∈ levels G) (f) (e : w = some f) := h.2 f (levels_mem (e ▸ hw))
  exact .band ho (hk _ hl) (hk _ hu) hne (strip_open ho.1 (hk _ hl) (hk _ hu))

theorem vertical_flag {x : ℝ} (hx : x ∈ D) (hc : (C x).Finite)
    (hh : H ∈ verticals x (C x)) (hs : sign H (fun z => (v z).1)) :
    Shape v H (markedFlag (marked v D G C) H) := by
  rcases hh with ⟨y,hy,rfl⟩ | ⟨I,hi,rfl⟩
  · have h : ({(x,y)} ∩ marked v D G C).Nonempty := ⟨(x,y),rfl,.inl ⟨hx,.inl hy⟩⟩
    rw [(markedFlag_spec _ _).mpr h]
    exact .point _
  apply Shape.vertical x (intervals_open hc hi)
  intro y hy
  rw [markedFlag_spec]
  constructor
  · exact fun h => ⟨(x,y),⟨rfl,hy⟩,.inl ⟨hx,.inr h⟩⟩
  rintro ⟨⟨u,z⟩,⟨hu,hz⟩,hm⟩
  change u = x at hu
  subst u
  have hn := (hm.resolve_right (fun t => t.1 hx)).2.resolve_left (intervals_sub hi hz)
  rcases hs with hs | hs | hs
  · exact (hs (x,y) ⟨rfl,hy⟩).ne
  · exact (hn (hs (x,z) ⟨rfl,hz⟩)).elim
  exact (hs (x,y) ⟨rfl,hy⟩).ne'

theorem label_signs (h : ∀ R ∈ range (labels v), agreesOn H R) :
    sign H (fun z => (v z).1) ∧ sign H (fun z => (v z).2) := by
  constructor <;> apply color_sign <;> rintro _ (rfl | rfl)
  · exact h _ ⟨(false,false),rfl⟩
  · exact h _ ⟨(false,true),rfl⟩
  · exact h _ ⟨(true,false),rfl⟩
  · exact h _ ⟨(true,true),rfl⟩

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {n : ℕ} {V : A × Plane → Plane} {F : Fin n → A × ℝ → ℝ}
  {E : Set (A × ℝ)} {B : Set ((A × ℝ) × ℝ)}

theorem marked_named (hv : Orders.Map L V) (hf : ∀ i, Orders.Map L (F i))
    (he : Defined L E) (hb : Defined L B) :
    Defined L (family fun a => marked (atParam V a) (fibre E a) (heights F a)
      (fun x => fibre B (a,x))) := by
  let p := Orders.Map.var (L := L) (X := A × Plane)
  let t := p.fst.pair p.snd.fst
  have hg : Defined L {w : A × Plane | ∃ f ∈ heights F w.1, f w.2.1 = w.2.2 ∧
      determinant (atParam V w.1) f w.2.1 ≠ 0} := by
    simp only [heights,exists_range_iff,ofPred_exists]
    exact .finite_iUnion fun i => ((t.map (hf i)).eq p.snd.snd).inter
      (t.test (test_named hv hf (.inl (.inr i))))
  have hx := t.test he
  exact (hx.inter ((unassoc_named.test hb).union (hv.fst.test .origin).compl)).union
    (hx.compl.inter hg)

end Speissegger.Strata.Family
