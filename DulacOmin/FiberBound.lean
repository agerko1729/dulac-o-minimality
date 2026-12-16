module

public import DulacOmin.Geometric
public import DulacOmin.Counting

@[expose] public section

/-! # Uniform fibre finiteness in the form needed by the complement theorem -/

noncomputable section
open Set Wilkie Hilbert16.Interior.Bridge

namespace DulacOmin

theorem uniform_fibers {T : Set Atom} (ht : Tests T) :
    HasUniformFiberFiniteness (functions T) := by
  intro a b g hg
  let f := fun p : RealEuclidean b × RealEuclidean a => g p.2 - p.1
  have ha : AnalyticOnNhd ℝ g univ :=
    fun x hx => analyticAt_pi_iff.mpr (fun j => (hg j).1 x hx)
  have hc : Code T univ g := Code.pi (fun j => (hg j).2)
  have hfa : AnalyticOnNhd ℝ f univ :=
    fun z _ => ((ha _ (mem_univ _)).comp analyticAt_snd).sub analyticAt_fst
  have hfc : Code T univ f := (Code.second.map hc).sub Code.first
  let tests : Fin 0 → RealEuclidean b × RealEuclidean a → ℝ := fun _ _ => 0
  obtain ⟨N, hN⟩ := sign_bound ht (g := tests) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) hfa hfc
  refine ⟨N, fun t => ?_⟩
  have he : {x | (∀ i, 0 < tests i (t,x)) ∧ f (t,x) = 0} = g ⁻¹' {t} := by
    ext x
    simp [f, sub_eq_zero]
  rw [← he]
  exact hN t

end DulacOmin
