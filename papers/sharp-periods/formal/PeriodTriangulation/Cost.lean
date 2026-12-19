module

public import PeriodTriangulation.Check
public import PeriodTriangulation.PrismTests

@[expose] public section

/-!
# The cost of adding a fiber coordinate

Work in the canonical coordinates when eliminating
the table. The resulting description can then be
pulled back by any affine substitution.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open SharpLN.Delineation

namespace Extension

variable {a m d N j n : ℕ} {s : Finset (RPoly (a+(m+1)))} {W : Set (RealSpace a)}
  {C : Chart W m} {c : Sheet m s d} (E : Extension C c) (G : C.Description N j)

theorem upper_size (hd : Fits N j d) (hv : Fits N j C.dim) : Fits N (j+3) E.upper.dim := by
  have hc : Fintype.card (Face C.V) ≤ 2^C.dim := by
    simpa only [Fintype.card_finset] using Fintype.card_subtype_le (fun F : Finset C.V => F.Nonempty)
  have h₁ := Fits_smaller hc ((Fits.two N).pow hv)
  have h₂ := (Fits_smaller c.order_le (fits_mul hd hd)).add (Fits.two N)
  change Fits N _ (Fintype.card (Node (Face C.V) c.order))
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (h₁.mul h₂).widen (by omega)

theorem height_low (hs : ListBound s d) (hn : Fits N j (a+(m+1))) (hd : Fits N j d)
    (hu : Fits N j n) {t : RealSpace n → RealSpace a}
    {x : RealSpace n → Vector (Node (Face C.V) c.order)} {y : RealSpace n → RealSpace (m+1)}
    (ht : PolyMap t 1) (hx : ∀ i, Rep (fun z => x z i) 1) (hy : PolyMap y 1) :
    Low N (j+24) (fun z => E.checkHeight (t z) (x z) (y z)) := by
  have hg := ht.append (c.axis.low_linear hy)
  have hl := (Copy.left n (Tower.width c.order)).poly le_rfl
  have hr := Copy.right n (Tower.width c.order)
  have hp := E.heights.plan_low E.point C.down (fun i => lin_comp (hx i) hl)
    (lin_comp (c.axis.high_linear hy) hl) (c.read_poly hr) (Fits_smaller c.order_le (fits_mul hd hd))
  refine c.substitute hs hn hd hg hu
    (P := fun z => E.heights.plan E.point C.down (x z) (c.axis.high (y z))) ?_
  exact hp.widen (by omega)

def description (hs : ListBound s d) (hn : Fits N j (a+(m+1))) (hd : Fits N j d) :
    E.upper.Description N (j+30) where
  size := (E.upper_size hd G.size).widen (by omega)
  test := E.check G
  computes := E.computes G
  cost := by
    intro n t x y ht hx hy
    refine reindex_low (P := E.check G) ?_ ht hx hy
    intro r hr t x y ht hx hy
    have hv := E.upper_size hd G.size
    have hu : Fits N (j+4) r := by
      change r = (a+E.upper.dim)+(m+1) at hr
      rw [show r = a+(m+1)+E.upper.dim by omega]
      exact (hn.add hv).widen (by omega)
    have h₁ := support_low hx E.upper.sub (saturated_downward E.upper.down) hv
    have h₂ := G.cost ht (blend_linear (row_linear hx)) (c.axis.low_linear hy)
    have h₃ := E.height_low hs (hn.widen (by omega : j ≤ j+4)) (hd.widen (by omega)) hu ht hx hy
    exact (h₁.widen (by omega : j+3+3 ≤ j+29)).both ((h₂.widen (by omega : j ≤ j+28)).both h₃)

end Extension


end SharpPeriods.Triangulating
