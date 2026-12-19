module

public import SharpLN.ChartData
public import SharpLN.ChartBox
public import SharpLN.GraphProducts
public import SharpLN.RealOutputs
import Mathlib.Tactic.Linarith

/-!
# One complex chain for real domain tests and graph values

Each radius and each real graph may use its own initial
presentation. Only the outputs of the final chain have
to be real on the real parameter rectangle.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Charts

noncomputable section

open Annular

variable {n m k f : ℕ} {C : Cell n} {δ : ℝ} (g : Fin m → Space n → ℂ)

abbrev Variables (n m : ℕ) := Fin n ⊕ Fin m
abbrev Labels (n m : ℕ) := Variables n m ⊕ (Fin n × Bool)

def graphValue (x : RealSpace n) : Variables n m → ℝ :=
  Sum.elim x (fun i => (g i (liftReal x)).re)

def values (C : Cell n) (x : RealSpace n) : Labels n m → ℝ :=
  Sum.elim (graphValue g x) (fun i => (C.check (liftReal x) i.1 i.2).re)

def analyticValues (C : Cell n) (z : Space n) : Labels n m → ℂ :=
  Sum.elim (Sum.elim z (fun i => g i z)) (fun i => C.check z i.1 i.2)

def size (m f k : ℕ) := Join.format (3*f+m) (FrameChart.format (boxSize k) f)

theorem size_primrec {K : ℕ → ℕ} (hK : Primrec K) :
    Primrec₂ (fun m f => size m f (K f)) :=
  Join.format_primrec.comp₂
    (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const _) .right) .left)
    (FrameChart.format_primrec.comp₂ ((boxSize_primrec.comp hK).comp₂ .right) .right)

variable {g} (hm : 0 < m) (hg : ∀ j, GraphBudget C δ (g j) f)

include hm hg in
theorem values_eq {x : RealSpace n} (hx : x ∈ (C.extend δ).realDomain) (i : Labels n m) :
    (values g C x i : ℂ) = analyticValues g C (liftReal x) i := by
  let h := hg ⟨0, hm⟩
  have hz := (C.realPart_extend _ _).mp ((C.extend δ).realPart_lift hx)
  have ht := (C.checks h.1 h.2.2.2.1 (real_mem_domain _ hx) hz).1
  rcases i with (j | j) | ⟨i, b⟩
  · rfl
  · exact Complex.ext rfl ((hg j).2.2.2.2.1 _ hx).symm
  · exact Complex.ext rfl (ht i b).symm

include hm hg in
theorem values_pos {x : RealSpace n} (hx : x ∈ (C.extend δ).realDomain) :
    (∀ i : Fin n × Bool, 0 < values g C x (.inr i)) ↔ x ∈ C.realDomain := by
  let h := hg ⟨0, hm⟩
  have hz := (C.realPart_extend _ _).mp ((C.extend δ).realPart_lift hx)
  have ht := (C.checks h.1 h.2.2.2.1 (real_mem_domain _ hx) hz).2
  exact ⟨fun h => C.in_realDomain hz (ht.mp (fun i b => h (i, b))),
    fun h i => ht.mpr (real_mem_domain C h) i.1 i.2⟩

include hm hg in
theorem Member.presented (U : Member C δ k true) (i : Labels n m) :
    Presented U.source (Annular.Dilation.ratio U.h) (FrameChart.format (boxSize k) f)
      (fun z => analyticValues g C (U.frame.map z) i) := by
  have h := hg ⟨0, hm⟩
  have hp := h.1
  have hl := h.2.1
  have hc : 1 / (1 - δ) ≤ (f : ℝ) := by
    obtain ⟨_, t, _, _, ht⟩ := h.2.2.2.2.2
    linarith [Nat.cast_nonneg (α := ℝ) t]
  rcases i with (j | j) | ⟨i, b⟩
  · exact presented_coord U.frame j
  · obtain ⟨_, t, _, hj, ht⟩ := (hg j).2.2.2.2.2
    have ht' : t ≤ f := Nat.cast_le.mp (le_trans (le_add_of_nonneg_right (by positivity)) ht)
    obtain ⟨p, G, P, hd, _, he⟩ := FunctionBudget.on_product U.frame hj ht' hp hl hc
    have hb := (FrameChart.format_bounds (boxSize k) f).1
    exact ⟨p, G, P, by omega, he⟩
  · obtain ⟨t, ht, hc'⟩ := h.cell_budget
    exact presented_check U.frame hp hl hc hc' ht i b

include hm hg in
theorem Member.outputs (U : Member C δ k true) :
    ∃ (p : ℕ) (G : Annular.Chain U.source (Annular.Dilation.ratio U.h) p (size m f k)),
      ∀ i : Labels n m, Output G U.box (size m f k) (fun x => values g C (U.point x) i) := by
  let E := Fintype.equivFin (Labels n m)
  let a := Fintype.card (Labels n m)
  let b := FrameChart.format (boxSize k) f
  have hn := arity_le_graph_budget (hg ⟨0, hm⟩)
  have ha : a ≤ 3*f+m := by
    simp only [a, Variables, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hb : Join.format a b ≤ size m f k :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right ha _)
  have hd : 2*b ≤ size m f k :=
    Nat.mul_le_mul_right _ (show 2 ≤ 3*f+m+1 by omega)
  let i₀ := E (.inl (.inr ⟨0, hm⟩))
  choose N H P hd' he using fun i : Fin a => U.presented hm hg (E.symm i)
  let G := widened (Join.chain N H i₀) hb
  refine ⟨_, G, fun i => ⟨Join.embed N (E i) (P (E i)), (Join.degree _ _ _).trans ((hd' _).trans hd),
    fun x hx => ?_⟩⟩
  change onGraph (Join.embed N (E i) (P (E i))) (Join.val N H) (liftReal x) = (values g C (U.point x) i : ℂ)
  rw [Join.onGraph_embed, ← he _ _ (U.inside hx), Equiv.symm_apply_apply, values_eq hm hg (U.real_point hx),
    U.point_eq hx]

end

end SharpLN.LN.Charts
