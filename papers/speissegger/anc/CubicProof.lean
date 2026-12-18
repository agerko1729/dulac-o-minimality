module
public import CubicBase
public import CubicCycles
public import CubicLoop
public import CubicSpiral

/-! # The shrinking-tube examples for cubic polynomial families -/

@[expose] public section
namespace Speissegger.Cubic

theorem passages : Passages :=
  ⟨fun s _ hp δ U h k => hit_iff s hp δ U h k,
    fun s _ _ hp hd h₁ _ hU => slice s hp hd h₁ hU,
    fun s _ _ hh => ref_hit s hh, fun _ hr => eventually_tube hr⟩

theorem reference : Reference := ⟨regular_ref,homoclinic⟩

theorem verified : Claims := ⟨approximation,reference,passages,obstruction⟩

end Speissegger.Cubic
