module

public import PeriodTriangulation.Stack
public import PeriodTriangulation.Collect

@[expose] public section

/-!
# Affine coordinate substitutions in a prism

The only nonlinear tests in the interpolation
relation are quadratic cross products.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {m D n N j k : ℕ} {V L : Type} [Fintype V] [Fintype L]

theorem div_linear {f : RealSpace n → ℝ} (h : Rep f 1) (a : ℝ) : Rep (fun z => f z / a) 1 := by
  simpa only [div_eq_mul_inv,add_zero] using h.mul (Rep.const a⁻¹ 0)

namespace Axis

variable (v : Axis m D) {y : RealSpace n → RealSpace (m+1)}

theorem high_linear (h : PolyMap y 1) : Rep (fun z => v.high (y z)) 1 :=
  div_linear (lin_comp (Rep.var _) h) _

theorem low_linear (h : PolyMap y 1) : PolyMap (fun z => v.low (y z)) 1 :=
  Tests.of_rep fun i => div_linear ((lin_comp (Rep.var i.castSucc) h).sub
    ((v.high_linear h).mul (Rep.const (v.val i.castSucc) 0))) _

end Axis

theorem average_linear {f : RealSpace n → Vector V} (hf : ∀ i, Rep (fun z => f z i) 1)
    (g : Vector V) : Rep (fun z => average (f z) g) 1 :=
  Rep.sum (fun i => (hf i).mul (Rep.const _ 0))

omit [Fintype V] in
theorem row_linear {f : RealSpace n → Vector (V × L)} (hf : ∀ i, Rep (fun z => f z i) 1)
    (v : V) : Rep (fun z => rowSum (f z) v) 1 :=
  Rep.sum (fun i => hf (v,i))

theorem blend_linear {f : RealSpace n → Vector (Face V)} (hf : ∀ i, Rep (fun z => f z i) 1)
    (v : V) : Rep (fun z => blend (f z) v) 1 := by
  simp only [blend_apply]
  exact average_linear hf (fun F => center F v)

theorem Low.between {a b c d u v : RealSpace n → ℝ} (ha : Rep a 1) (hb : Rep b 1)
    (hc : Rep c 1) (hd : Rep d 1) (hu : Rep u 1) (hv : Rep v 1) (N j : ℕ) :
    Low N (j+3) (fun z => Triangulating.between (a z) (b z) (c z) (d z) (u z) (v z)) := by
  have ho : Fits N j 1 := one_le_height _ _
  have h₂ := (Fits.two N).widen (Nat.zero_le j)
  have hl := (Low.le ha hu ho).both (Low.le hu hb ho)
  have hr := (Low.le hc hv ho).both (Low.le hv hd ho)
  have he := Low.eq ((hu.sub ha).mul (hd.sub hc)) ((hv.sub hc).mul (hb.sub ha)) h₂
  exact (hl.widen (Nat.le_succ _)).both (hr.both he)

namespace Levels

variable {K : Set (Vector V)} {W : Type} [TopologicalSpace W] (H : Levels (W × K) k)
  (u : W) (hd : Downward K)

theorem plan_low {x : RealSpace n → Vector (Node (Face V) k)} {t : RealSpace n → ℝ}
    {v : RealSpace n → ℕ → ℝ} (hx : ∀ i, Rep (fun z => x z i) 1) (ht : Rep t 1)
    (hv : ∀ i, Rep (fun z => v z i) 1) (hk : Fits N j k) :
    Low N (j+4) (fun z => H.plan u hd (x z) (t z) (v z)) := by
  have he (i) : Rep (fun z => H.guide u hd (x z) i) 1 := average_linear (row_linear hx) _
  have h₀ := average_linear hx (H.samples u hd).level
  have h (i : Fin (k+1)) := Low.between (he i) (he (i+1)) (hv i) (hv (i+1)) h₀ ht N j
  have hc : Fits N (j+3) (Fintype.card (Fin (k+1))) := by
    rw [Fintype.card_fin]
    exact (fits_add hk (one_le_height _ _)).widen (by omega)
  refine (Low.any hc h).iff (fun z => ?_)
  exact ⟨fun ⟨i,hi⟩ => ⟨i,by have := i.isLt; omega,hi⟩,fun ⟨i,hi,h'⟩ => ⟨⟨i,by omega⟩,h'⟩⟩

end Levels


end SharpPeriods.Triangulating
