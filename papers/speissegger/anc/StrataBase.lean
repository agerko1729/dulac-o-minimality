module
public import StrataFinite
public import StrataStack

/-! # Refining the horizontal projection for signs and tangencies -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {F : Set Height} {I : Set ℝ} {V : Plane → Plane} {S : Set (Set Plane)}
  {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]

def templates (F : Set Height) := graph univ '' F ∪
  (fun p : Level × Level => strip univ p.1 p.2) '' (levels F ×ˢ levels F)

def tests (V : Plane → Plane) (S : Set (Set Plane)) (F : Set Height) :=
  ((fun p : Height × Height => {x | p.1 x < p.2 x}) '' (F ×ˢ F)) ∪
  ((fun f => {x | determinant V f x ≠ 0}) '' F) ∪
  ((fun p : Set Plane × Set Plane => Prod.fst '' (p.1 ∩ p.2)) '' (templates F ×ˢ S))

theorem tests_finite (hf : F.Finite) (hs : S.Finite) : (tests V S F).Finite := by
  have hk := levels_finite hf
  have hm : (templates F).Finite := (hf.image _).union ((hk.prod hk).image _)
  exact (((hf.prod hf).image _).union (hf.image _)).union ((hm.prod hs).image _)

theorem tests_named (hv : Orders.Map L V) (hf : ∀ f ∈ F, Orders.Map L f)
    (hs : ∀ H ∈ S, Defined L H) : ∀ U ∈ tests V S F, Defined L U := by
  rintro _ ((⟨⟨f,g⟩,⟨h₁,h₂⟩,rfl⟩ | ⟨f,hm,rfl⟩) | ⟨⟨D,H⟩,⟨hd,hh⟩,rfl⟩)
  · exact (hf f h₁).lt (hf g h₂)
  · let p := (Orders.Map.var.pair (hf f hm)).map hv
    exact (((p.fst.mul (deriv_named (hf _ hm))).sub p.snd).test .origin).compl
  have hd' : Defined L D := by
    rcases hd with ⟨f,h,rfl⟩ | ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    · exact graph_named .univ (hf _ h)
    exact strip_named .univ hf ha hb
  exact (hd'.inter (hs _ hh)).image (ContinuousLinearMap.fst ℝ ℝ ℝ)

def Ready (V : Plane → Plane) (S : Set (Set Plane)) (F : Set Height) (I : Set ℝ) :=
  (∀ H ∈ tests V S F, agreesOn I H) ∧ ∀ f ∈ F, COne f I

theorem Ready.ordered (h : Ready V S F I) : Ordered F I :=
  fun f hf g hg => h.1 _ (.inl (.inl ⟨(f,g),⟨hf,hg⟩,rfl⟩))

theorem flag {E : Type} {R : Set E} {H : Set E} (h : agreesOn R H) :
    ∃ b : Bool, ∀ x ∈ R, x ∈ H ↔ b = true := by
  by_cases hp : ∃ x ∈ R, x ∈ H
  · obtain ⟨x,hx,hx'⟩ := hp
    exact ⟨true,fun y hy => iff_of_true (h _ hx _ hy hx') rfl⟩
  exact ⟨false,fun y hy => iff_of_false (fun k => hp ⟨y,hy,k⟩) (by decide)⟩

theorem Ready.shape (h : Ready V S F I) (hi : openInterval I) (hf : F.Finite)
    (hn : ∀ f ∈ F, Orders.Map L f) (hI : Defined L I) {H : Set Plane} (hm : H ∈ stack I F) :
    Defined L H ∧ ∃ b, Shape V H b := by
  rcases classifies h.ordered hf hm with ⟨f,hf',rfl⟩ | ⟨a,ha,b,hb,rfl,hne⟩
  · obtain ⟨b,hb⟩ := flag (h.1 _ (.inl (.inr ⟨f,hf',rfl⟩)))
    exact ⟨graph_named hI (hn _ hf'),b,.arc hi (h.2 _ hf') hb⟩
  have hk (c) (hc : c ∈ levels F) (f) (he : c = some f) := h.2 f (levels_mem (he ▸ hc))
  exact ⟨strip_named hI hn ha hb,false,.band hi (hk _ ha) (hk _ hb) hne
    (strip_open hi.1 (hk _ ha) (hk _ hb))⟩

theorem interval_ord (a b : Level) (x : ℝ) : (intervalAt a b x).OrdConnected := by
  cases a <;> cases b
  · exact ordConnected_univ.inter ordConnected_univ
  · exact ordConnected_univ.inter ordConnected_Iio
  · exact ordConnected_Ioi.inter ordConnected_univ
  · exact ordConnected_Ioi.inter ordConnected_Iio

theorem Ready.uniform (h : Ready V S F I) (hf : F.Finite)
    (hc : ∀ H ∈ S, ∀ x y, y ∈ breaks (FamilyQuestion.fibre H x) → ∃ f ∈ F, f x = y)
    {H R : Set Plane} (hm : H ∈ stack I F) (hr : R ∈ S) : agreesOn H R := by
  have hk (D) (hd : D ∈ templates F) := h.1 _ (.inr ⟨(D,R),⟨hd,hr⟩,rfl⟩)
  intro p hp q hq hp'
  have hpi := stack_fst hm hp
  have hqi := stack_fst hm hq
  by_cases he : ∃ f ∈ F, f p.1 = p.2
  · obtain ⟨f,hf',he⟩ := he
    have he' := (stack_match hm hp hq).eq hf' he
    obtain ⟨r,⟨⟨_,k₁⟩,k₂⟩,k₃⟩ := hk (graph univ f) (.inl ⟨f,hf',rfl⟩)
      _ hpi _ hqi ⟨p,⟨⟨mem_univ _,he⟩,hp'⟩,rfl⟩
    have hsame : r = q := Prod.ext k₃ (k₁.symm.trans ((congrArg f k₃).trans he'))
    exact hsame ▸ k₂
  obtain ⟨a,ha,b,hb,heq,_⟩ := strip_tile h.ordered hf hpi (fun f k t => he ⟨f,k,t⟩)
  have heq' := (stack_at hm hp).trans heq
  rw [heq'] at hp hq
  obtain ⟨⟨x,y⟩,⟨⟨_,k₁⟩,k₂⟩,k₃⟩ := hk (strip univ a b) (.inr ⟨(a,b),⟨ha,hb⟩,rfl⟩)
    _ hpi _ hqi ⟨p,⟨⟨mem_univ _,hp.2⟩,hp'⟩,rfl⟩
  change x = q.1 at k₃
  subst x
  have hm' (z) (hz : z ∈ intervalAt a b q.1) : z ∉ breaks (FamilyQuestion.fibre R q.1) := by
    intro hbad
    obtain ⟨f,hf',hh⟩ := hc _ hr _ _ hbad
    have hz' : (q.1,z) ∈ tile I F p := heq.symm ▸ ⟨hqi,hz⟩
    exact he ⟨f,hf',hz'.2.symm.eq hf' hh⟩
  exact agrees (interval_ord _ _ _) hm' k₁ hq.2 k₂

end Speissegger.Strata
