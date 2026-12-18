module
public import PuiseuxCases
public import PuiseuxComparable
public import PuiseuxSeparated

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

/-- The fixed-field reduction uses only the Laurent–Puiseux forms,
the two cases of power comparison, and scalar order descent. -/
theorem reduction : Reduction := by
  intro X l x y P Q v hx hy he hp hq hn
  by_cases h : Comparable l x y
  · exact .inl ⟨h,comparable_case hx hy h hp hq hn⟩
  obtain ⟨b,σ,hb,hs,hu⟩ := not_comparable hx hy he h
  exact .inr ⟨h,separated_case hx hb hs hu hp hq hn⟩

end Speissegger.Puiseux
