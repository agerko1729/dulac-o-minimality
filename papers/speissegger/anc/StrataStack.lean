module
public import StrataGrid

/-! # The columns form a disjoint stack -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {F : Set Height} {I : Set ℝ} {p q : Plane} {H D : Set Plane}
  {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]

def stack (I : Set ℝ) (F : Set Height) := tile I F '' {p | p.1 ∈ I}

theorem classifies (h : Ordered F I) (hf : F.Finite) (hs : H ∈ stack I F) :
    (∃ f ∈ F, H = graph I f) ∨
    (∃ a ∈ levels F, ∃ b ∈ levels F, H = strip I a b ∧
      ∀ x ∈ I, (intervalAt a b x).Nonempty) := by
  obtain ⟨p,hp,rfl⟩ := hs
  by_cases ht : ∃ f ∈ F, f p.1 = p.2
  · obtain ⟨f,hf',hk⟩ := ht
    exact .inl ⟨f,hf',graph_tile h hp hf' hk⟩
  exact .inr (strip_tile h hf hp (fun f hm eq => ht ⟨f,hm,eq⟩))

theorem levels_finite (hf : F.Finite) : (levels F).Finite := (hf.image some).insert _

theorem stack_finite (h : Ordered F I) (hf : F.Finite) : (stack I F).Finite := by
  have hl := levels_finite hf
  apply ((hf.image (graph I)).union ((hl.prod hl).image (fun z => strip I z.1 z.2))).subset
  intro H hm
  rcases classifies h hf hm with ⟨f,hf',rfl⟩ | ⟨a,ha,b,hb,rfl,_⟩
  · exact .inl ⟨f,hf',rfl⟩
  exact .inr ⟨(a,b),⟨ha,hb⟩,rfl⟩

theorem stack_nonempty (hs : H ∈ stack I F) : H.Nonempty := by
  obtain ⟨p,hp,rfl⟩ := hs
  exact ⟨p,tile_self hp⟩

theorem stack_fst (hs : H ∈ stack I F) (hp : p ∈ H) : p.1 ∈ I := by
  obtain ⟨_,_,rfl⟩ := hs
  exact hp.1

theorem stack_projection (h : Ordered F I) (hf : F.Finite) (hs : H ∈ stack I F) :
    Prod.fst '' H = I := by
  apply Subset.antisymm
  · rintro x ⟨q,hq,rfl⟩
    exact stack_fst hs hq
  intro x hx
  rcases classifies h hf hs with ⟨f,_,rfl⟩ | ⟨a,_,b,_,rfl,hne⟩
  · exact ⟨(x,f x),⟨hx,rfl⟩,rfl⟩
  obtain ⟨y,hy⟩ := hne _ hx
  exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem stack_match (hs : H ∈ stack I F) (hp : p ∈ H) (hq : q ∈ H) : Match F p q := by
  obtain ⟨_,_,rfl⟩ := hs
  exact hp.2.symm.trans hq.2

theorem stack_at (hs : H ∈ stack I F) (hp : p ∈ H) : H = tile I F p := by
  obtain ⟨_,_,rfl⟩ := hs
  exact hp.2.tile_eq I

theorem stack_unique (hs : H ∈ stack I F) (hd : D ∈ stack I F) (hp : p ∈ H) (hq : p ∈ D) : H = D :=
  (stack_at hs hp).trans (stack_at hd hq).symm

omit [Orders.Field L] in
theorem graph_named (hi : Defined L I) {f : Height} (hf : Orders.Map L f) :
    Defined L (graph I f) :=
  (hi.pull (ContinuousLinearMap.fst ℝ ℝ ℝ)).inter hf.relation

theorem strip_named (hi : Defined L I) (hf : ∀ f ∈ F, Orders.Map L f)
    {a b : Level} (ha : a ∈ levels F) (hb : b ∈ levels F) : Defined L (strip I a b) := by
  let t := Orders.Map.var (L := L) (X := Plane)
  have hl : Defined L {z : Plane | z.2 ∈ (a.map fun f => f z.1).elim univ Ioi} := by
    cases a with
    | none => exact .univ
    | some f => exact (t.fst.map (hf f (levels_mem ha))).lt t.snd
  have hu : Defined L {z : Plane | z.2 ∈ (b.map fun f => f z.1).elim univ Iio} := by
    cases b with
    | none => exact .univ
    | some f => exact t.snd.lt (t.fst.map (hf f (levels_mem hb)))
  exact (t.fst.test hi).inter (hl.inter hu)

theorem strip_open {a b : Level} (hi : IsOpen I)
    (hl : ∀ f, a = some f → COne f I) (hu : ∀ f, b = some f → COne f I) :
    IsOpen (strip I a b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,h₁,h₂⟩
  refine inter_mem (continuous_fst.continuousAt (hi.mem_nhds hz)) (inter_mem ?_ ?_)
  · cases a with
    | none => exact univ_mem
    | some f =>
      exact (((hl _ rfl).1 _ hz).continuousAt.comp continuous_fst.continuousAt).eventually_lt
        continuous_snd.continuousAt h₁
  cases b with
  | none => exact univ_mem
  | some f =>
    exact continuous_snd.continuousAt.eventually_lt
      (((hu _ rfl).1 _ hz).continuousAt.comp continuous_fst.continuousAt) h₂

end Speissegger.Strata
