module

public import SharpLN.ChartOutputs
public import SharpLN.SignCovers
public import SharpLN.CellAtlas
public import SharpLN.ChartBounds

/-!
# Components of polynomial sign conditions on LN graphs

Restrict to the original real domain by strict positivity
of the fiber tests. The target may be any continuous image
of the tested simultaneous graph.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Charts

noncomputable section

open Annular FiberDescent Set

variable {n m k f D : ℕ} {C : Cell n} {δ : ℝ} {E V : ℕ → ℕ}
  {X : Type*} [TopologicalSpace X] (g : Fin m → Space n → ℂ)

def tested (C : Cell n) (S : Set (Variables n m → ℝ)) : Set (RealSpace n) :=
  {x | graphValue g x ∈ S ∧ x ∈ C.realDomain}

def Member.checked (U : Member C δ k true) (S : Set (Variables n m → ℝ)) : Set U.box :=
  {x | U.point x.val ∈ tested g C S}

variable {g} (hm : 0 < m) (hg : ∀ j, GraphBudget C δ (g j) f)
  {S : Set (Variables n m → ℝ)} (hs : SignBudget id S D)

include hm hg hs in
theorem Member.checked_bound (U : Member C δ k true) (hb : ProductEstimate E) :
    Continuous (fun x : U.box => graphValue g (U.point x.val)) ∧
    ENat.card (ConnectedComponents (U.checked g S)) ≤
      ((D + 2*f + 3)^signExponent E (size m f k) : ℕ) := by
  obtain ⟨p, G, hG⟩ := U.outputs hm hg
  have hK : ∀ x ∈ U.box, complexify x ∈ U.source.K 1 := fun _ h => U.in_box h
  have hc : Continuous (fun x : U.box => graphValue g (U.point x.val)) :=
    continuous_pi fun i => ((hG (.inl i)).continuousOn (Morse.box_open _ _) hK).domRestrict
  refine ⟨hc, ?_⟩
  let I := Fintype.equivFin (Labels n m)
  let v := fun x => values g C (U.point x) ∘ I.symm
  let w := fun x : U.box => graphValue g (U.point x.val)
  let a := fun i : Variables n m => I (.inl i)
  let b := fun i : Fin n × Bool => I (.inr i)
  have hw (x : U.box) : v x.val ∘ a = w x := by funext i; simp [v, a, w, values]
  have hh := hs.constraints w (fun x : U.box => v x.val) a b hw
  have he : {x : U.box | w x ∈ S ∧ ∀ j, 0 < v x.val (b j)} = U.checked g S := by
    ext x
    simp only [mem_ofPred_eq, w, v, b, Function.comp_apply, Equiv.symm_apply_apply]
    exact and_congr_right fun _ => values_pos hm hg (U.real_point x.prop)
  rw [he] at hh
  have ht := Chain.sign_bound (S := U.checked g S) (v := v) (w := id) (G := G)
    continuous_id (fun x _ => ⟨x, rfl⟩) hK (fun i => hG (I.symm i)) hh (hb C.dim _ _)
  refine ht.trans (Nat.cast_le.mpr (Nat.pow_le_pow_left ?_ _))
  have := arity_le_graph_budget (hg ⟨0, hm⟩)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

include hm hg hs in
theorem Atlas.tested_bound (H : Atlas C δ k true) (hb : ProductEstimate E)
    (w : (Variables n m → ℝ) → X) (hw : Continuous w) :
    ENat.card (ConnectedComponents ((w ∘ graphValue g) '' tested g C S)) ≤
      (k * (D + 2*f + 3)^signExponent E (size m f k) : ℕ) := by
  obtain ⟨T, hT, he⟩ := H
  let Z := (w ∘ graphValue g) '' tested g C S
  let Y (U : T) := U.val.checked g S
  let u (U : T) (x : Y U) : Z := ⟨w (graphValue g (U.val.point x.val.val)),
    ⟨U.val.point x.val.val, x.prop, rfl⟩⟩
  have hu (U : T) := U.val.checked_bound hm hg hs hb
  have hc (U : T) : Continuous (u U) := (hw.comp ((hu U).1.comp continuous_subtype_val)).subtype_mk _
  have hv (x : Z) : ∃ U, x ∈ range (u U) := by
    obtain ⟨y, hy, hy'⟩ := x.prop
    obtain ⟨U, ht, hU⟩ := he (liftReal y) (real_mem_domain C hy.2) (fun _ => C.realPart_lift hy.2)
    obtain ⟨z, hz, heq⟩ := U.point_lift hU
    refine ⟨⟨U, ht⟩, ⟨⟨z, hz⟩, ?_⟩, Subtype.ext ?_⟩
    · change U.point z ∈ tested g C S
      rwa [heq]
    · change w (graphValue g (U.point z)) = x.val
      rwa [heq]
  refine (components_of_cover u hc hv (fun i => (hu i).2)).trans (Nat.cast_le.mpr ?_)
  exact Nat.mul_le_mul_right _ (by simpa using hT)

def exponent (V E : ℕ → ℕ) (m f : ℕ) :=
  budget V f + 1 + (2*f+2) * signExponent E (size m f (budget V f))

theorem exponent_primrec (hv : Primrec V) (he : Primrec E) : Primrec₂ (exponent V E) :=
  Primrec.nat_add.comp₂ ((Primrec.succ.comp (budget_primrec hv)).comp₂ .right)
    (Primrec.nat_mul.comp₂ ((Dilation.elementary_primrec).comp₂ .right)
      ((signExponent_primrec he).comp₂ (size_primrec (budget_primrec hv))))

private theorem absorb (d t : ℕ) : d + 2 + t ≤ (d+2)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    exact (show d + 2 + (t+1) ≤ (d+2+t)*2 by omega).trans (Nat.mul_le_mul ih (by omega))

include hm hg hs in
theorem sign_bound (hv : Counts V) (hb : ProductEstimate E)
    (w : (Variables n m → ℝ) → X) (hw : Continuous w) :
    ENat.card (ConnectedComponents ((w ∘ graphValue g) '' tested g C S)) ≤
      ((D+2)^exponent V E m f : ℕ) := by
  have ht := (of_graph hv (hg ⟨0, hm⟩) true).tested_bound hm hg hs hb w hw
  refine ht.trans (Nat.cast_le.mpr ?_)
  rw [exponent, pow_add, pow_mul]
  refine Nat.mul_le_mul ((Nat.le_add_left _ _).trans (absorb _ _)) (Nat.pow_le_pow_left ?_ _)
  simpa only [show D + 2 + (2*f+1) = D+2*f+3 by omega, show 2*f+1+1 = 2*f+2 by omega] using
    absorb D (2*f+1)

theorem graph_signs_of_ordinary {E₀ : ℕ → ℕ} (hp : Primrec E₀) (h : OrdinaryEstimate E₀) :
    ∃ P : ℕ → ℕ → ℕ, Primrec₂ P ∧
      ∀ (n m f D : ℕ) (C : Cell n) (δ : ℝ) (g : Fin m → Space n → ℂ),
        0 < m → (∀ j, GraphBudget C δ (g j) f) →
        ∀ S : Set (Variables n m → ℝ), SignBudget id S D →
          ∀ (Y : Type*) [TopologicalSpace Y] (w : (Variables n m → ℝ) → Y), Continuous w →
            ENat.card (ConnectedComponents ((w ∘ graphValue g) '' tested g C S)) ≤ ((D+2)^P m f : ℕ) := by
  obtain ⟨E, he, hb⟩ := product_of_ordinary hp h
  refine ⟨exponent (countBound E₀) E, exponent_primrec (countBound_primrec hp) he, ?_⟩
  intro n m f D C δ g hm hg S hs Y _ w hw
  exact sign_bound hm hg hs (counts_of_ordinary (h 1)) hb w hw

end

end SharpLN.LN.Charts
