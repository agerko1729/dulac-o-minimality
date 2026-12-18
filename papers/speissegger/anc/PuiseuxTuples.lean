module
public import PuiseuxConvergent

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {I : Type} {a : ℝ → ℝ} {v : ℝ}

def AtRate (r : ℚ) (a : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = v ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), a t = F (H r t)

theorem AtRate.refine {r s : ℚ} {n : ℕ} (h : AtRate r a v) (hn : 0 < n) (he : r = s*n) :
    AtRate s a v := by
  obtain ⟨F,hF,hv,hh⟩ := h
  refine ⟨fun t => F (t^n),hF.comp_of_eq (analyticAt_id.fun_pow _) (zero_pow hn.ne'),
    by simpa [hn.ne'],?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with t h ht
  rw [h,he,H_nat ht]

theorem Conv.ramify (h : Conv a v) : ∃ m : ℕ, 0 < m ∧ AtRate (1/m) a v := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨t,k,m,_,hk,hm,he,hf⟩ := common hr (s := 1) one_pos
  have ht : t = 1 / m := (eq_div_iff (by exact_mod_cast hm.ne')).mpr hf.symm
  exact ⟨m,hm,AtRate.refine h hk (ht ▸ he)⟩

theorem Conv.rates {a : I → ℝ → ℝ} {v : I → ℝ} (h : ∀ i, Conv (a i) (v i)) (s : Finset I) :
    ∃ r : ℚ, 0 < r ∧ ∀ i ∈ s, AtRate r (a i) (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert i s _ ih =>
    obtain ⟨r,hr,hi⟩ := h i
    obtain ⟨t,ht,hh⟩ := ih
    obtain ⟨u,m,n,hu,hm,hn,he,hf⟩ := common hr ht
    refine ⟨u,hu,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact AtRate.refine hi hm he
    exact (hh _ hj).refine hn hf

theorem Conv.tuple {n : ℕ} {a : Fin n → ℝ → ℝ} {v : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} (h : ∀ i, Conv (a i) (v i)) (hF : AnalyticAt ℝ F v) :
    Conv (fun t => F (fun i => a i t)) (F v) := by
  obtain ⟨r,hr,he⟩ := Conv.rates h Finset.univ
  choose G hG hg hi using fun i => he i (Finset.mem_univ _)
  have ha : AnalyticAt ℝ (fun t i => G i t) 0 := AnalyticAt.pi hG
  have hb : (fun i => G i 0) = v := funext hg
  refine ⟨r,hr,fun t => F (fun i => G i t),hF.comp_of_eq ha hb,congrArg F hb,?_⟩
  filter_upwards [eventually_all.mpr hi] with t ht
  exact congrArg F (funext ht)

end Speissegger.Puiseux
