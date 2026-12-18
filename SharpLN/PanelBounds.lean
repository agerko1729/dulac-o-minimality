module

public import SharpLN.SourcePanels
public import SharpLN.SignCovers
public import SharpLN.ChartBounds

/-!
# Reducing compact block estimates to estimates on open boxes

The bound without exponential rows follows from regular
zero counts. For products containing exponential rows
the corresponding box estimate is a separate hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

noncomputable section

open LN Filtration Annular FiberDescent Set

variable {n L B a D : ℕ} {r : Bool} {E : ℕ → ℕ}

def BoxBound (r : Bool) (E : ℕ → ℕ) : Prop :=
  ∀ B q D (T : Rectangle B) (v : T.states → RealSpace q),
    q ≤ 2*B → (∀ i, T.test B (fun z => v z i)) →
    ∀ (S : Set (RealSpace q)) (J : Finset (Fin q × Fin q)), Signs S D → (J.Nonempty → r) →
      ENat.card (ConnectedComponents {z : T.box | v z.val ∈ S ∧ validRows J (v z.val)}) ≤ ((D+2)^E B : ℕ)

theorem boxes_of_products (hb : ProductEstimate E) : BoxBound false (signExponent E) := by
  intro B q D T v _ hv S J hs hr
  have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => Bool.noConfusion (hr h))
  let Z := {z : T.box | v z.val ∈ S ∧ validRows J (v z.val)}
  have hh : SignBudget (fun z : T.box => v z.val) (id ⁻¹' Z) D := by
    obtain ⟨P, hP, hd, ht⟩ := hs
    refine ⟨P, hP, hd, fun x y h => ?_⟩
    simpa [Z, validRows, he] using ht _ _ h
  exact Chain.sign_bound continuous_id (fun z _ => ⟨z, rfl⟩) T.within hv hh (hb T.dim _ B)

theorem signs_nonnegative (n : ℕ) : Signs {x : RealSpace n | ∀ i, 0 ≤ x i} (n+1) := by
  classical
  let P := Finset.univ.image (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)
  refine ⟨P, Finset.card_image_le.trans (by simp), ?_, fun x y h => forall_congr' fun i => ?_⟩
  · intro p hp
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp
    simp
  · have := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [id_eq, MvPolynomial.eval_X] at this
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
    exact or_congr this.1 (eq_comm.trans (this.2.trans eq_comm))

namespace Panel

variable (P : Panel n L B r) (S : Set (RealSpace n))

def part := {x : P.chart.box | P.point x.val ∈ S ∧ P.valid x.val}

theorem continuous : Continuous (fun x : P.chart.box => P.point x.val) :=
  continuous_pi fun i => (Output.continuousOn (Morse.box_open _ _) P.chart.within (P.out i)).domRestrict

theorem bound (hb : BoxBound r E) (hs : Signs S D) (hn : n ≤ B) (hm : n*L ≤ B) :
    ENat.card (ConnectedComponents (P.part S)) ≤ ((D+B+3)^E B : ℕ) := by
  have ht := P.extra.trans hm
  let v := fun x => join (P.point x, P.check x)
  let J := P.rows.image (Prod.map (Fin.castAdd P.t) (Fin.castAdd P.t))
  let T := joinSet S {x : RealSpace P.t | ∀ i, 0 ≤ x i}
  have hv (i) : P.chart.test B (fun z => v z i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [v, join, Fin.append_left] using P.out j
    · simpa only [v, join, Fin.append_right] using P.tests j
  have hr : J.Nonempty → r := by
    rintro ⟨j, hj⟩
    obtain ⟨i, hi, _⟩ := Finset.mem_image.mp hj
    exact P.allowed ⟨i, hi⟩
  have hT : Signs T (D+P.t+1) :=
    (hs.preimage _).inter ((signs_nonnegative P.t).preimage _)
  have he : P.part S = {x : P.chart.box | v x.val ∈ T ∧ validRows J (v x.val)} := by
    ext x
    simp only [part, mem_ofPred_eq, valid, v, T, joinSet, mem_inter_iff, mem_preimage, left_join, right_join]
    simp only [J, validRows, Finset.forall_mem_image, Prod.map_fst, Prod.map_snd, join, Fin.append_left,
      and_assoc]
  rw [he]
  exact (hb B (n+P.t) _ P.chart v (by omega) hv T J hT hr).trans
    (Nat.cast_le.mpr (Nat.pow_le_pow_left (by omega) _))

end Panel

theorem Panels.bound {W H S : Set (RealSpace n)} {R : ℝ} (ha : Panels L B a r W H R)
    (hb : BoxBound r E) (hs : Signs S D) (hn : n ≤ B) (hm : n*L ≤ B)
    (hw : S ⊆ W) (hr : ∀ x ∈ S, ∀ i, |x i| < R) :
    b₀ (S ∩ H) ≤ (a * (D+B+3)^E B : ℕ) := by
  obtain ⟨T, ht, hsound, hcov⟩ := ha
  let Z := S ∩ H
  let Y (U : T) := U.val.part S
  let u (U : T) (x : Y U) : Z :=
    ⟨U.val.point x.val.val, x.prop.1, hsound _ U.prop _ x.val.prop x.prop.2 (hw x.prop.1)⟩
  have hc (U : T) : Continuous (u U) := (U.val.continuous.comp continuous_subtype_val).subtype_mk _
  have hv (x : Z) : ∃ U, x ∈ range (u U) := by
    obtain ⟨U, hU, z, hz, hz', heq⟩ := hcov _ x.prop.2 (hr _ x.prop.1)
    exact ⟨⟨U, hU⟩, ⟨⟨z, hz⟩, heq.symm ▸ x.prop.1, hz'⟩, Subtype.ext heq⟩
  refine (components_of_cover u hc hv (fun i => i.val.bound S hb hs hn hm)).trans (Nat.cast_le.mpr ?_)
  exact Nat.mul_le_mul_right _ (by simpa using ht)

end

end SharpLN.Presentation
