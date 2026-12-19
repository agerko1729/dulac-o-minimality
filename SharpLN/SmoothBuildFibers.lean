module

public import SharpLN.SmoothLayerAssembly
public import SharpLN.FlagChoices

@[expose] public section

/-!
# Fiber counts from the single-layer construction

Iterating the layer step gives a clipped regular
arrangement around any finite sample. The signed
counting identity bounds all fibers there.
-/

namespace SharpLN.SmoothSA.Flags

open FiberDescent

noncomputable section

set_option autoImplicit false

variable {a : ℕ → ℕ → ℕ}

theorem Build.clipping (h : Build a) : Clipping (buildCost a) := by
  intro m q k b η D p P hk hq hb _ _ c hs hr hB _ s
  obtain ⟨ι,F,e,f,age,C,l,hn,hd,hc,hK,hx,hL,hp⟩ := h.ready c P hb (by omega) hq hr hs hB s
  let _ := F
  let _ := e
  obtain ⟨v,hv⟩ := hL.choices hs.ge l hp
  exact ⟨ι,F,e,f,age,v,l,hn,hd,hc,hK,hx,hv⟩

theorem Build.fibers (h : Build a) (hp : Primrec₂ a) : FactoredFiberBound :=
  fibers_of_clipping (buildCost_primrec hp) h.clipping

end
end SharpLN.SmoothSA.Flags
