module

public import DulacOmin.EndpointsSector

@[expose] public section

/-!
# Oriented topological saddle sectors

A chart gives a homeomorphism from the closed quadrant onto its image.
In the punctured quadrant the ordered leaves are the positive product
levels and the two open coordinate axes. The orbit equivalence concerns
existence of solutions, without a time parametrization of the chart.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface
namespace DulacOmin.Transport.Model

def off : Set Plane := quadrant \ {0}

def level (x : Plane) : ℝ := x.1 * x.2

def Before (x y : Plane) : Prop :=
  (x.1 = 0 ∧ y.1 = 0 ∧ y.2 < x.2) ∨ (0 < x.1 ∧ x.1 < y.1 ∧ level x = level y)

variable {X : Plane → Plane} {o x y : Plane} {t a b : ℝ} {γ : ℝ → Plane}

theorem Before.ordered (h : Before x y) (hy : y ∈ off) :
    x.1 ≤ y.1 ∧ y.2 ≤ x.2 ∧ level x = level y := by
  rcases h with ⟨hx,hy,hl⟩ | ⟨hx,hl,he⟩
  · simp [level,hx,hy,hl.le]
  refine ⟨hl.le,?_,he⟩
  by_contra! h
  exact (show x.1 * x.2 < y.1 * y.2 from
    (mul_lt_mul_of_pos_left h hx).trans_le (mul_le_mul_of_nonneg_right hl.le hy.1.2.1)).ne he

theorem Before.ne (h : Before x y) : x ≠ y := by
  rintro rfl
  rcases h with h | h
  · exact lt_irrefl _ h.2.2
  exact lt_irrefl _ h.2.1

structure Sector (X : Plane → Plane) (o : Plane) where
  chart : Plane → Plane
  coord : Plane → Plane
  cont : ContinuousOn chart quadrant
  inverse : ContinuousOn coord (chart '' quadrant)
  left : ∀ x ∈ quadrant, coord (chart x) = x
  center : chart 0 = o
  analytic : AnalyticOnNhd ℝ X (chart '' off)
  leaves : ∀ x ∈ off, ∀ y ∈ off,
    Runs X (chart '' off) (chart x) (chart y) ↔ Before x y

namespace Sector

variable (C : Sector X o)

def region := C.chart '' off
def label (x : Plane) := level (C.coord x)
def inside : Set Plane := {x ∈ C.region | 0 < C.label x}

theorem inj : InjOn C.chart quadrant := by
  intro x hx y hy he
  exact (C.left _ hx).symm.trans ((congrArg C.coord he).trans (C.left _ hy))

theorem coord_spec (hx : x ∈ C.region) : C.coord x ∈ off ∧ C.chart (C.coord x) = x := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [C.left _ hy.1]; exact ⟨hy,rfl⟩

theorem continuous_coord : ContinuousOn C.coord C.region := C.inverse.mono (image_mono sdiff_subset)

theorem continuous_label : ContinuousOn C.label C.region :=
  C.continuous_coord.fst.mul C.continuous_coord.snd

theorem inside_pos (hx : x ∈ C.inside) : 0 < (C.coord x).1 ∧ 0 < (C.coord x).2 := by
  have h := (C.coord_spec hx.1).1.1
  rcases mul_pos_iff.mp hx.2 with h | hn
  · exact h
  exact (hn.1.not_ge h.1.1).elim

theorem runs (hx : x ∈ C.region) (hy : y ∈ C.region) :
    Runs X C.region x y ↔ Before (C.coord x) (C.coord y) := by
  obtain ⟨hx,he⟩ := C.coord_spec hx
  obtain ⟨hy,hf⟩ := C.coord_spec hy
  simpa only [he,hf,region] using C.leaves _ hx _ hy

theorem has_arc (h : Runs X C.region x y) :
    ∃ t γ, Arc X x y t γ ∧ MapsTo γ (Icc 0 t) C.region := by
  obtain ⟨t,γ,ht,h₀,h₁,hd⟩ := h
  exact ⟨t,γ,⟨ht,h₀,h₁,fun s hs => ⟨(hd _ hs).1,C.analytic _ (hd _ hs).2⟩⟩,fun _ hs => (hd _ hs).2⟩

theorem before (h : Arc X x y t γ) (hm : MapsTo γ (Icc 0 t) C.region)
    (ha : a ∈ Icc 0 t) (hb : b ∈ Icc 0 t) (hab : a < b) :
    Before (C.coord (γ a)) (C.coord (γ b)) := by
  apply (C.runs (hm ha) (hm hb)).mp
  refine ⟨b-a,fun u => γ (u+a),sub_pos.mpr hab,by simp,by simp,fun u hu => ?_⟩
  have he : u+a ∈ Icc 0 t := ⟨add_nonneg hu.1 ha.1,by linarith [hu.2,hb.2]⟩
  exact ⟨(h.run _ he).1.comp_add_const u a,hm he⟩

theorem order (h : Arc X x y t γ) (hm : MapsTo γ (Icc 0 t) C.region)
    (ha : a ∈ Icc 0 t) (hb : b ∈ Icc 0 t) (hab : a ≤ b) :
    (C.coord (γ a)).1 ≤ (C.coord (γ b)).1 ∧ (C.coord (γ b)).2 ≤ (C.coord (γ a)).2 ∧
      C.label (γ a) = C.label (γ b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨le_rfl,le_rfl,rfl⟩
  exact (C.before h hm ha hb hlt).ordered (C.coord_spec (hm hb)).1

theorem orderedArc (h : Arc X x y t γ) (hm : MapsTo γ (Icc 0 t) C.region) :
    OrderedArc C.chart γ t :=
  ⟨C.coord ∘ γ,fun _ hs => ⟨(C.coord_spec (hm hs)).1.1,(C.coord_spec (hm hs)).2⟩,
    fun _ ha _ hb hab => (C.order h hm ha hb hab).1,
    fun _ ha _ hb hab => (C.order h hm ha hb hab).2.1⟩

end Sector
end DulacOmin.Transport.Model
