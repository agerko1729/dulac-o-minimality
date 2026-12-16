module

public import DulacOmin.EndpointsModel

@[expose] public section

/-! # The two half-orbits of an oriented saddle sector approach the singularity -/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface
namespace DulacOmin.Transport.Model

variable {a b : ℝ}

theorem horizontal (ha : a ∈ Ioc 0 1) : (a,(0:ℝ)) ∈ off :=
  ⟨⟨⟨ha.1.le,ha.2⟩,⟨le_rfl,zero_le_one⟩⟩,fun h => ha.1.ne' (congrArg Prod.fst h)⟩

theorem vertical (ha : a ∈ Ioc 0 1) : ((0:ℝ),a) ∈ off :=
  ⟨⟨⟨le_rfl,zero_le_one⟩,⟨ha.1.le,ha.2⟩⟩,fun h => ha.1.ne' (congrArg Prod.snd h)⟩

namespace Sector

variable {X : Plane → Plane} {o : Plane} (C : Sector X o)

theorem axes (ha : a ∈ Ioc 0 1) (hb : b ∈ Ioc 0 1) :
    Approaching X o (C.chart (0,a)) (C.chart (b,0)) := by
  intro U hu
  have hz : (0:Plane) ∈ quadrant := ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨W,hw,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (C.cont 0 hz (C.center.symm ▸ hu))
  have hu₁ : ∀ᶠ r in 𝓝 (0:ℝ), ((0:ℝ),r) ∈ W := (continuousAt_const.prodMk continuousAt_id) hw
  have hu₂ : ∀ᶠ r in 𝓝 (0:ℝ), (r,(0:ℝ)) ∈ W := (continuousAt_id.prodMk continuousAt_const) hw
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (min a b) := Ioo_mem_nhdsGT (lt_min ha.1 hb.1)
  obtain ⟨r,hr,hr₁,hr₂⟩ := (hr.and ((hu₁.and hu₂).filter_mono nhdsWithin_le_nhds)).exists
  have hr' : r ∈ Ioc 0 1 := ⟨hr.1,(hr.2.le.trans (min_le_left _ _)).trans ha.2⟩
  have hp : Before (0,a) (0,r) := .inl ⟨rfl,rfl,hr.2.trans_le (min_le_left _ _)⟩
  have hq : Before (r,0) (b,0) := .inr ⟨hr.1,hr.2.trans_le (min_le_right _ _),by simp [level]⟩
  obtain ⟨t,γ,hγ,hm⟩ := C.has_arc ((C.leaves _ (vertical ha) _ (vertical hr')).mpr hp)
  obtain ⟨s,η,hη,hn⟩ := C.has_arc ((C.leaves _ (horizontal hr') _ (horizontal hb)).mpr hq)
  refine ⟨t,s,_,_,γ,fun z => η (s-z),hγ,hη.reverse,hsub ⟨hr₁,(vertical hr').1⟩,
    hsub ⟨hr₂,(horizontal hr').1⟩,?_,?_⟩
  · intro h
    exact (horizontal hr').2 (C.inj (horizontal hr').1 hz (h.trans C.center.symm))
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  have hw : s-v ∈ Icc 0 s := ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  have hl := (C.order hγ hm hu (right_mem_Icc.mpr hγ.pos.le) hu.2).1
  have hr₃ := (C.order hη hn (left_mem_Icc.mpr hη.pos.le) hw hw.1).1
  change η (s-v) = γ u at he
  rw [hγ.finish,C.left _ (vertical hr').1] at hl
  rw [hη.start,C.left _ (horizontal hr').1,he] at hr₃
  exact hr.1.not_ge (hr₃.trans hl)

end Sector
end DulacOmin.Transport.Model
