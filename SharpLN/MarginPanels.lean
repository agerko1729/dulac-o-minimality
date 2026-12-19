module

public import SharpLN.MarginOutputs
public import SharpLN.SourcePanels
public import SharpLN.CellAtlas

/-!
# Parametrizing the lifted real LN graph

Each normalized chart gains one ordinary free variable
for the positive margin. Squared radius comparisons
become weak inequalities on the product rectangle.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

noncomputable section

open LN Set Annular

variable {n L B k f : ℕ} {C : Cell n} {δ R : ℝ} {g : Space n → ℂ} {r : Bool}

def marginPoint (g : Space n → ℂ) (x : RealSpace n) (t : ℝ) : RealSpace (n+1+1) :=
  Fin.snoc (Fin.snoc x (g (liftReal x)).re) t

theorem point_in_margin (hg : GraphBudget C δ g f) {x : RealSpace n} (hx : x ∈ (C.extend δ).realDomain)
    {s : ℝ} (hs : 0 < s) :
    marginPoint g x s ∈ marginGraph C g ↔ ∀ i j, 0 ≤ C.cut x s i j := by
  have he : g (liftReal x) = ((g (liftReal x)).re : ℂ) :=
    Complex.ext rfl ((hg.2.2.2.2.1 x hx))
  simp only [marginPoint, marginGraph, mem_ofPred_eq, Fin.snoc_last, Fin.init_snoc, hs,
    true_and, C.inside_iff_cuts hg.1 hg.2.2.2.1 hx hs, eq_true he, and_true]

theorem margin_eq {y : RealSpace (n+1+1)} (hy : y ∈ marginGraph C g) :
    marginPoint g (Fin.init (Fin.init y)) (y (Fin.last (n+1))) = y := by
  unfold marginPoint
  rw [hy.2.2, Complex.ofReal_re, Fin.snoc_init_self, Fin.snoc_init_self]

theorem member_margin (hg : GraphBudget C δ g f) (U : Charts.Member C δ k true)
    (hL : 2*Charts.size 1 f k + 4 ≤ L) (hB : (n+1+1)*L ≤ B) (hR : 0 < R) :
    ∃ P : Panel (n+1+1) L B r,
      (∀ z ∈ P.chart.box, P.valid z → 0 < P.point z (Fin.last (n+1)) → P.point z ∈ marginGraph C g) ∧
      (∀ y ∈ marginGraph C g, y (Fin.last (n+1)) < R → liftReal (Fin.init (Fin.init y)) ∈ U.image →
        ∃ z ∈ P.chart.box, P.valid z ∧ P.point z = y) := by
  let d := Charts.size 1 f k
  let u := fun _ : Fin 1 => g
  obtain ⟨p, G, hG⟩ := U.outputs (g := u) (by omega) (fun _ => hg)
  have hl : L ≤ (n+1+1)*L := by simpa using Nat.mul_le_mul_right L (show 1 ≤ n+1+1 by omega)
  have h₀ := G.format_ge
  have hd : 2*d ≤ B := by omega
  have hd' : d ≤ B := by omega
  let A : Rectangle B := {
    dim := C.dim
    length := p
    A := U.source
    l := Annular.Dilation.ratio U.h
    chain := Charts.widened G hd'
    lo := Annular.Dilation.left (h := U.h) (Annular.Refinement.product U.axes)
    hi := 1
    within _ hx := U.in_box hx
  }
  let Z := Rectangle.free 1 (show 2 ≤ B by omega) (show 1 ≤ B by omega)
  have h₁ : A.dim + Z.dim ≤ (n+1+1)*L := by
    change C.dim + 1 ≤ _
    have he : C.dim ≤ d := by simpa using G.dim_le
    omega
  have h₂ : A.length + Z.length ≤ (n+1+1)*L := by
    change p + 0 ≤ _
    have := G.length_le
    omega
  let T := A.pair Z (h₁.trans hB) (h₂.trans hB)
  let x : T.states → RealSpace n := U.point ∘ A.fst Z (h₁.trans hB) (h₂.trans hB)
  let t : T.states → ℝ := fun y => R * A.snd Z (h₁.trans hB) (h₂.trans hB) y (0 : Fin 1)
  have hx (y) (hy : y ∈ T.box) : x y ∈ (C.extend δ).realDomain :=
    U.real_point (A.pair_box Z (h₁.trans hB) (h₂.trans hB) hy).1
  have ho (i : Charts.Labels n 1) : T.test d (fun y => Charts.values u C (x y) i) := by
    have h : A.test d (fun y => Charts.values u C (U.point y) i) := hG i
    exact A.fst_test Z (h₁.trans hB) (h₂.trans hB) h
  have ht : T.test d t := Output.mono
    (A.snd_test Z (h₁.trans hB) (h₂.trans hB) (Z.scaled R (0 : Fin 1))) (by omega)
  let I := Fintype.equivFin (Fin n × Fin 3)
  let P : Panel (n+1+1) L B r := {
    chart := T
    dim := (A.pair_dim Z _ _).le.trans h₁
    length := (A.pair_length Z _ _).le.trans h₂
    t := Fintype.card (Fin n × Fin 3)
    extra := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    point y := marginPoint g (x y) (t y)
    check y j := C.cut (x y) (t y) (I.symm j).1 (I.symm j).2
    out i := by
      apply Output.mono (e := B) _ hd'
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [marginPoint, Fin.snoc_last]; exact ht
      · refine Fin.lastCases ?_ (fun a => ?_) j
        · simp only [marginPoint, Fin.snoc_castSucc, Fin.snoc_last]; exact ho (.inl (.inr 0))
        · simp only [marginPoint, Fin.snoc_castSucc]; exact ho (.inl (.inl a))
    tests j := by
      let i := (I.symm j).1
      exact Output.mono (Rectangle.test_cut (ho (.inl (.inl i))) ht (ho (.inr (i, true)))
        (ho (.inr (i, false))) (C.kind i) (I.symm j).2) hd
    rows := ∅
    allowed := by simp
  }
  have hv (y : T.states) : P.valid y ↔ ∀ i j, 0 ≤ C.cut (x y) (t y) i j := by
    constructor
    · intro h i j
      have h' := h.1 (I (i, j))
      simpa only [P, Equiv.symm_apply_apply] using h'
    · exact fun h => ⟨fun j => h _ _, by simp [P, validRows]⟩
  refine ⟨P, ?_, ?_⟩
  · intro z hz ha h
    have h' : 0 < t z := by simpa only [P, marginPoint, Fin.snoc_last] using h
    exact (point_in_margin hg (hx _ hz) h').mpr ((hv z).mp ha)
  · intro y hy hy' hu
    obtain ⟨a, ha, he⟩ := U.point_lift hu
    let b : Z.states := fun _ => y (Fin.last (n+1)) / R
    have hb : b ∈ Z.box := by
      intro i
      exact ⟨lt_trans (show (-1 : ℝ) < 0 by norm_num) (div_pos hy.1 hR), (div_lt_one hR).mpr hy'⟩
    obtain ⟨z, hz, ha', hb'⟩ := A.pair_lift Z (h₁.trans hB) (h₂.trans hB) a b ha hb
    have hxa : x z = Fin.init (Fin.init y) := (congrArg U.point ha').trans he
    have hzb : t z = y (Fin.last (n+1)) := by
      unfold t
      rw [hb']
      exact mul_div_cancel₀ _ hR.ne'
    have ht' : 0 < t z := hzb.symm ▸ hy.1
    have hpt : marginPoint g (x z) (t z) = y := by rw [hxa, hzb, margin_eq hy]
    exact ⟨z, hz, (hv z).mpr ((point_in_margin hg (hx _ hz) ht').mp (hpt.symm ▸ hy)), hpt⟩

theorem panels_margin (hg : GraphBudget C δ g f) (H : Charts.Atlas C δ k true)
    (hL : 2*Charts.size 1 f k + 4 ≤ L) (hB : (n+1+1)*L ≤ B) (hR : 0 < R) :
    Panels L B k r {y | 0 < y (Fin.last _)} (marginGraph C g) R := by
  classical
  obtain ⟨S, hS, hc⟩ := H
  choose P hP hl using fun U => member_margin (r := r) hg U hL hB hR
  refine ⟨S.image P, Finset.card_image_le.trans hS, ?_, ?_⟩
  · intro T hT
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT
    exact hP U
  · intro y hy h
    have ht := (C.mem_iff_inside _).mpr ⟨_, hy.1, hy.2.1⟩
    obtain ⟨U, hU, hr⟩ := hc _ (real_mem_domain C ht) (fun _ => C.realPart_lift ht)
    exact ⟨P U, Finset.mem_image_of_mem P hU, hl U y hy ((le_abs_self _).trans_lt (h _)) hr⟩

end

end SharpLN.Presentation
