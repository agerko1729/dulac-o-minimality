module

public import SharpLN.DegreeBranch
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Locally constant count at a regular fiber

All branches have full open target. Properness
excludes any additional nearby preimages.
-/

namespace SharpLN.Annular.Multiplicity

open Set Filter FiberDescent Degree
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} {y : Y}

theorem branch_count (hf : IsProperMap f)
    (h : ∀ x ∈ f ⁻¹' {y}, ∃ b : Branch f x, b.side = univ) :
    ∀ᶠ z in 𝓝 y, (f ⁻¹' {z}).Finite ∧ (f ⁻¹' {z}).ncard = (f ⁻¹' {y}).ncard := by
  classical
  choose b hb using fun x : f ⁻¹' {y} => h x.val x.prop
  let _ := (Degree.finite hf b).fintype
  let w := fun _ : X => (1 : ℕ)
  have hh := Degree.counting hf b (w := w) fun _ _ => Eventually.of_forall fun _ => rfl
  filter_upwards [hh] with z hz
  refine ⟨hz.1,?_⟩
  have he := hz.2
  simp only [Degree.count,dite_eq_left hz.1,w,hb,mem_univ,↓reduceIte,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one] at he
  simpa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,ncard_eq_toFinset_card _ hz.1] using he

end
end SharpLN.Annular.Multiplicity
