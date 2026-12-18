module
public import SquareStatement
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

theorem edge_rim (i : Fin 4) {s : ℝ} (hs : s ∈ Icc 0 1) : edge i s ∈ rim := by
  rcases hs with ⟨hs,ht⟩
  fin_cases i <;> simp [edge,rim,box,hs,ht]

theorem rim_cover : rim = (⋃ i, edge i '' Icc 0 1) := by
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hn⟩
    change x ∈ Icc 0 1 at hx
    change y ∈ Icc 0 1 at hy
    have rev (t : ℝ) (ht : t ∈ Icc 0 1) : 1-t ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rw [mem_iUnion]
    rcases hy.1.eq_or_lt with rfl | hy₀
    · exact ⟨0,x,hx,rfl⟩
    rcases hx.2.eq_or_lt with rfl | hx₁
    · exact ⟨1,y,hy,rfl⟩
    rcases hy.2.eq_or_lt with rfl | hy₁
    · exact ⟨2,1-x,rev x hx,by simp [edge]⟩
    rcases hx.1.eq_or_lt with rfl | hx₀
    · exact ⟨3,1-y,rev y hy,by simp [edge]⟩
    exact (hn ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩).elim
  · rintro _ ⟨s,hs,rfl⟩
    exact edge_rim i hs

theorem polycycle : Polycycle := by
  refine ⟨rim_cover,fun i => ?_⟩
  have hc : Continuous (edge i) := by
    fin_cases i <;> unfold edge <;> dsimp <;> fun_prop
  have hi : Function.Injective (edge i) := by
    intro a b hab
    fin_cases i <;> simpa [edge] using hab
  refine ⟨?_,?_,edge i ∘ Real.sigmoid,hi.comp Real.sigmoid_injective,
    by rw [range_comp,Real.range_sigmoid],?_,
    (hc.tendsto 0).comp Real.tendsto_sigmoid_atBot,(hc.tendsto 1).comp Real.tendsto_sigmoid_atTop⟩
  · fin_cases i <;> norm_num [edge,velocity,gradient,f]
  · fin_cases i <;> simp [edge,Fin.add_def]
  intro t
  have hd := Real.hasDerivAt_sigmoid t
  have h₀ := hasDerivAt_const t (0:ℝ)
  have h₁ := hasDerivAt_const t (1:ℝ)
  have hs : Real.sigmoid t ∈ Ioo (0:ℝ) 1 := Real.range_sigmoid ▸ mem_range_self t
  have hp := mul_pos hs.1 (sub_pos.mpr hs.2)
  constructor
  · fin_cases i
    · exact (hd.prodMk h₀).congr_deriv (by simp [edge,velocity,gradient,f])
    · exact (h₁.prodMk hd).congr_deriv (by simp [edge,velocity,gradient,f]; ring)
    · exact ((h₁.sub hd).prodMk h₁).congr_deriv (by simp [edge,velocity,gradient,f]; ring)
    · exact (h₀.prodMk (h₁.sub hd)).congr_deriv (by simp [edge,velocity,gradient,f]; ring)
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  fin_cases i <;> dsimp [edge,velocity,gradient,f] at hx hy <;> nlinarith

end Speissegger.Square
