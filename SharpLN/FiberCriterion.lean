module

public import SharpLN.ChartGeometry
public import SharpLN.LNExpReduction

@[expose] public section

/-!
# Reduction of the LN exponential theorem to the fiber estimate

Smooth rank strata, compact limits, formula operations and
sharp cylindrical cell decomposition have no additional
hypotheses at this interface.
-/

namespace SharpLN

open FiberDescent Filtration

set_option autoImplicit false

theorem effective_of_fibers (h : FactoredFiberBound) : EffectiveLNExp := by
  obtain ⟨E,hp,he⟩ := ordinary_of_fibers h
  exact Presentation.effective_of_ordinary he hp

end SharpLN
