module
public import StrataQuestion
public import OrdersTopology

/-! # Tiles distinguished by comparisons to a finite list of heights -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

abbrev Height := ℝ → ℝ
abbrev Level := Option Height

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  {I : Set ℝ} {F : Set Height} {p q r : Plane} {a b : Level}

def Match (F : Set Height) (p q : Plane) := ∀ f ∈ F,
  (f p.1 < p.2 ↔ f q.1 < q.2) ∧ (p.2 < f p.1 ↔ q.2 < f q.1)

def tile (I : Set ℝ) (F : Set Height) (p : Plane) := {q | q.1 ∈ I ∧ Match F p q}

def Ordered (F : Set Height) (I : Set ℝ) :=
  ∀ f ∈ F, ∀ g ∈ F, ∀ x ∈ I, ∀ y ∈ I, f x < g x → f y < g y

def levels (F : Set Height) := insert none (some '' F)

theorem Match.refl (F : Set Height) (p : Plane) : Match F p p :=
  fun _ _ => ⟨Iff.rfl,Iff.rfl⟩
theorem Match.symm (h : Match F p q) : Match F q p :=
  fun f hf => ⟨(h f hf).1.symm,(h f hf).2.symm⟩
theorem Match.trans (h : Match F p q) (k : Match F q r) : Match F p r :=
  fun f hf => ⟨(h f hf).1.trans (k f hf).1,(h f hf).2.trans (k f hf).2⟩

theorem Match.eq (h : Match F p q) {f : Height} (hf : f ∈ F) (he : f p.1 = p.2) :
    f q.1 = q.2 :=
  le_antisymm (not_lt.mp (mt (h f hf).2.mpr he.le.not_gt))
    (not_lt.mp (mt (h f hf).1.mpr he.ge.not_gt))

theorem tile_self (h : p.1 ∈ I) : p ∈ tile I F p := ⟨h,.refl _ _⟩
theorem Match.tile_eq (h : Match F p q) (I : Set ℝ) : tile I F p = tile I F q :=
  Set.ext fun _ => ⟨fun u => ⟨u.1,h.symm.trans u.2⟩,fun u => ⟨u.1,h.trans u.2⟩⟩

theorem levels_mem {f : Height} (h : some f ∈ levels F) : f ∈ F := by
  simpa [levels] using h

theorem Ordered.le (h : Ordered F I) {f g : Height} (hf : f ∈ F) (hg : g ∈ F)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hle : f x ≤ g x) : f y ≤ g y :=
  not_lt.mp (mt (h _ hg _ hf _ hy _ hx) hle.not_gt)

theorem graph_tile (h : Ordered F I) (hp : p.1 ∈ I) {f : Height} (hf : f ∈ F)
    (he : f p.1 = p.2) : tile I F p = graph I f := by
  ext q
  constructor
  · exact fun u => ⟨u.1,u.2.eq hf he⟩
  rintro ⟨hq,hq'⟩
  refine ⟨hq, fun g hg => ?_⟩
  rw [← he,← hq']
  exact ⟨⟨h _ hg _ hf _ hp _ hq,h _ hg _ hf _ hq _ hp⟩,
    ⟨h _ hf _ hg _ hp _ hq,h _ hf _ hg _ hq _ hp⟩⟩

theorem interval_spec (x y : ℝ) : y ∈ intervalAt a b x ↔
    (∀ f, a = some f → f x < y) ∧ (∀ f, b = some f → y < f x) := by
  cases a <;> cases b <;> simp [intervalAt,Question.times]

theorem exists_interval (x : ℝ) (h : ∀ f g, a = some f → b = some g → f x < g x) :
    (intervalAt a b x).Nonempty := by
  cases a <;> cases b
  · exact ⟨0,mem_univ _,mem_univ _⟩
  · exact ⟨_,mem_univ _,sub_one_lt _⟩
  · exact ⟨_,lt_add_one _,mem_univ _⟩
  · exact exists_between (h _ _ rfl rfl)

private theorem extreme (v : Height → ℝ) {E : Set Height} (hf : E.Finite) :
    ∃ a : Level, (∀ f, a = some f → f ∈ E) ∧
      ∀ f ∈ E, ∃ g, a = some g ∧ v f ≤ v g := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hn
  · exact ⟨none,by simp,by simp⟩
  obtain ⟨g,hg,h⟩ := hf.toFinset.exists_max_image v (hf.toFinset_nonempty.mpr hn)
  exact ⟨some g,fun f he => (Option.some.inj he) ▸ hf.mem_toFinset.mp hg,
    fun f hm => ⟨g,rfl,h f (hf.mem_toFinset.mpr hm)⟩⟩

theorem strip_tile (h : Ordered F I) (hf : F.Finite) (hp : p.1 ∈ I) (hn : ∀ f ∈ F, f p.1 ≠ p.2) :
    ∃ a ∈ levels F, ∃ b ∈ levels F, tile I F p = strip I a b ∧
      ∀ x ∈ I, (intervalAt a b x).Nonempty := by
  obtain ⟨a,ha,ha'⟩ := extreme (fun f => f p.1) (hf.inter_of_left {f | f p.1 < p.2})
  obtain ⟨b,hb,hb'⟩ := extreme (fun f => -f p.1) (hf.inter_of_left {f | p.2 < f p.1})
  have hu (c : Level) (hc : ∀ f, c = some f → f ∈ F) : c ∈ levels F := by
    cases c with
    | none => exact mem_insert _ _
    | some f => exact mem_insert_of_mem _ ⟨f,hc _ rfl,rfl⟩
  refine ⟨a,hu a (fun f e => (ha f e).1),b,hu b (fun f e => (hb f e).1),?_,?_⟩
  · ext q
    constructor
    · rintro ⟨hq,hq'⟩
      refine ⟨hq,(interval_spec _ _).mpr ⟨?_,?_⟩⟩
      · intro f he
        exact (hq' f (ha _ he).1).1.mp (ha _ he).2
      intro f he
      exact (hq' f (hb _ he).1).2.mp (hb _ he).2
    rintro ⟨hq,hq'⟩
    obtain ⟨hlo,hhi⟩ := (interval_spec _ _).mp hq'
    refine ⟨hq,fun f hm => ?_⟩
    rcases lt_or_gt_of_ne (hn f hm) with k | k
    · obtain ⟨g,e,hle⟩ := ha' f ⟨hm,k⟩
      have hq'' := (h.le hm (ha _ e).1 hp hq hle).trans_lt (hlo _ e)
      exact ⟨iff_of_true k hq'',iff_of_false k.not_gt hq''.not_gt⟩
    obtain ⟨g,e,hle⟩ := hb' f ⟨hm,k⟩
    have hq'' := (hhi _ e).trans_le (h.le (hb _ e).1 hm hp hq (neg_le_neg_iff.mp hle))
    exact ⟨iff_of_false k.not_gt hq''.not_gt,iff_of_true k hq''⟩
  intro x hx
  apply exists_interval
  intro f g e k
  exact h _ (ha _ e).1 _ (hb _ k).1 _ hp _ hx ((ha _ e).2.trans (hb _ k).2)

end Speissegger.Strata
