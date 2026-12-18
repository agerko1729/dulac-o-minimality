module

public import SharpLN.ExpLevels
public import SharpLN.PanelBounds

/-!
# From exponential systems to real box estimates

The exponents may be any of the given real polynomial outputs
of a complex chain. Pad their number in advance and sum
squared residuals for all indicated equations.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

noncomputable section

open LN Set Annular Annular.Rectangle FiberDescent Morse

variable {B q D N d : ℕ} {T : Rectangle B} (v : T.states → RealSpace q)
  (J : Finset (Fin q × Fin q))

def inputs (i : Fin (2*B)) (z : T.states) :=
  if h : i.val < q then v z ⟨i.val, h⟩ else 0

def residual (z : T.states) := ∑ i ∈ J, (v z i.2 - Real.exp (v z i.1))^2

theorem residual_nonneg (z : T.states) : 0 ≤ residual v J z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem residual_zero (z : T.states) : residual v J z = 0 ↔ validRows J (v z) := by
  simp only [residual, Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin q × Fin q) _ =>
    sq_nonneg (v z i.2 - Real.exp (v z i.1))),
    validRows, sq_eq_zero_iff, sub_eq_zero]

variable (hq : q ≤ 2*B) (hv : ∀ i, T.test B (fun z => v z i))

include hv in
theorem inputs_test (i : Fin (2*B)) : T.test B (inputs v i) := by
  unfold inputs
  split
  · exact hv _
  · exact test_const 0

include hq hv in
theorem residual_degree : T.Algebra (inputs v) (2*B) (residual v J) := by
  apply Algebra.sum
  intro i _
  have he : inputs v (Fin.castLE hq i.1) = fun z => v z i.1 := by
    funext z
    simp [inputs]
  have ha := Algebra.exp (T := T) (g := inputs v) (Fin.castLE hq i.1)
  rw [he] at ha
  exact ((Algebra.base (hv i.2)).sub (ha.mono (by have := T.chain.format_ge; omega))).sq

def rowsOn := {z : T.box | validRows J (v z.val)}

include hq hv in
theorem rows_level {f h : T.states → ℝ}
    (hf : T.test d f) (hh : T.test d h) (hn : ∀ z, 0 ≤ f z)
    (hb : RegularBound B (2*B) (d + 2*B + 2*B + 2*B) N) :
    ENat.card (ConnectedComponents {x : rowsOn v J | f x.val.val = 0 ∧ 0 < h x.val.val}) ≤ (N : ℕ∞) := by
  let u := fun z => f z + residual v J z
  have hu : T.Algebra (inputs v) (d + 2*B) u :=
    (Algebra.base hf).add_degree (residual_degree v J hq hv) (by omega) (by omega)
  have hu' (x) : u x = 0 ↔ f x = 0 ∧ validRows J (v x) := by
    rw [show u x = f x + residual v J x from rfl,
      add_eq_zero_iff_of_nonneg (hn x) (residual_nonneg v J x), residual_zero]
  let X := {z : T.box | u z.val = 0 ∧ 0 < h z.val}
  let Y := {x : rowsOn v J | f x.val.val = 0 ∧ 0 < h x.val.val}
  have hX : ENat.card (ConnectedComponents X) ≤ (N : ℕ∞) :=
    Algebra.level (inputs_test v hv) hu ((Algebra.base hh).mono (by omega))
      (fun x _ => add_nonneg (hn x) (residual_nonneg v J x)) hb
  let w (x : X) : Y := ⟨⟨x.val, ((hu' _).mp x.prop.1).2⟩, ((hu' _).mp x.prop.1).1, x.prop.2⟩
  have hc : Continuous w := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hs : Function.Surjective w := fun y =>
    ⟨⟨y.val.val, (hu' _).mpr ⟨y.prop.1, y.val.prop⟩, y.prop.2⟩, rfl⟩
  have ht := components_of_cover (fun _ : Unit => w) (fun _ => hc) (fun x => ⟨(), hs x⟩) (fun _ => hX)
  simpa using ht

include hq hv in
theorem rows_sign {S : Set (RealSpace q)} (hs : Signs S D)
    (hb : RegularBound B (2*B) (2*D^2*B + 2*B + 2*B + 2*B) N) :
    ENat.card (ConnectedComponents {z : T.box | v z.val ∈ S ∧ validRows J (v z.val)}) ≤
      ((D+1)*N : ℕ) := by
  let X := {z : T.box | v z.val ∈ S ∧ validRows J (v z.val)}
  let Y := rowsOn v J
  let u := fun z : Y => v z.val.val
  let w := fun z : Y => z.val
  have hcover : X ⊆ range w := fun x hx => ⟨⟨x, hx.2⟩, rfl⟩
  have hsign : SignBudget u (w ⁻¹' X) D := by
    obtain ⟨s, hn, hd, he⟩ := hs
    exact ⟨s, hn, hd, fun x y h => and_congr (he _ _ h) (iff_of_true x.prop y.prop)⟩
  have hc : Continuous u := (continuous_pi (fun i =>
    (Output.continuousOn (box_open _ _) T.within (hv i)).domRestrict)).comp continuous_subtype_val
  apply SignBudget.of_levels (show Continuous w from continuous_subtype_val) hcover hsign hc
  intro p a hp ha hpos
  exact rows_level v J hq hv (Output.compose hv p hp) (Output.compose hv a ha) (fun z => hpos (v z)) hb

end

end SharpLN.Presentation
