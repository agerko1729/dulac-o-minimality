module

public import Hilbert16.Interior.BridgeLog

@[expose] public section

/-!
# Total analytic parametrizations

A local expression need not be a symbol of the language of total functions.
A surjective analytic chart with a code on the whole space lets us replace
that expression by a total function and recover its graph by projection.
-/

noncomputable section

open Set Hilbert16.Interior.Bridge

namespace DulacOmin

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A total chart, including certificates for its exact range. -/
structure Chart (T : Set Atom) (U : Set X) where
  map : X → X
  code : Code T univ map
  analytic : ∀ x, AnalyticAt ℝ map x
  into : ∀ x, map x ∈ U
  onto : ∀ x ∈ U, ∃ y, map y = x

namespace Chart

variable {T : Set Atom} {U : Set X} {V : Set Y}

def prod (A : Chart T U) (B : Chart T V) : Chart T (U ×ˢ V) where
  map w := (A.map w.1, B.map w.2)
  code := (Code.first.map A.code).pair (Code.second.map B.code)
  analytic _ := ((A.analytic _).comp analyticAt_fst).prod ((B.analytic _).comp analyticAt_snd)
  into w := ⟨A.into w.1, B.into w.2⟩
  onto w h := by
    obtain ⟨x, hx⟩ := A.onto _ h.1
    obtain ⟨y, hy⟩ := B.onto _ h.2
    exact ⟨(x, y), Prod.ext hx hy⟩

def pi {n : ℕ} {S : Fin n → Set ℝ} (A : ∀ i, Chart T (S i)) :
    Chart T {w : Fin n → ℝ | ∀ i, w i ∈ S i} where
  map w i := (A i).map (w i)
  code := Code.pi fun i => (Code.var.proj i).map (A i).code
  analytic _ := analyticAt_pi_iff.mpr fun i =>
    ((A i).analytic _).comp (analyticAt_pi_iff.mp analyticAt_id i)
  into w i := (A i).into (w i)
  onto w h := by
    choose y hy using fun i => (A i).onto _ (h i)
    exact ⟨y, funext hy⟩

def whole : Chart T (univ : Set X) where
  map := id
  code := Code.var
  analytic _ := analyticAt_id
  into _ := mem_univ _
  onto x _ := ⟨x, rfl⟩

def ray (a : ℝ) : Chart T (Ioi a) where
  map x := a + Real.exp x
  code := (Code.const a).add Code.var.exp
  analytic _ := analyticAt_const.add analyticAt_id.rexp'
  into _ := lt_add_of_pos_right _ (Real.exp_pos _)
  onto x h := by
    refine ⟨Real.log (x - a), ?_⟩
    rw [Real.exp_log (sub_pos.mpr h)]
    ring

/-- Translation and rescaling of the logistic map. -/
def interval {a b : ℝ} (hab : a < b) : Chart T (Ioo a b) where
  map x := a + (b - a) / (1 + Real.exp (-x))
  code := (Code.const a).add ((Code.const (b - a)).div
    ((Code.const 1).add Code.var.neg.exp) (fun _ _ => (add_pos zero_lt_one (Real.exp_pos _)).ne'))
  analytic _ := analyticAt_const.add (analyticAt_const.div
    (analyticAt_const.add analyticAt_id.neg.rexp') (add_pos zero_lt_one (Real.exp_pos _)).ne')
  into x := by
    have he := Real.exp_pos (-x)
    constructor
    · exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) (add_pos zero_lt_one he))
    have h := div_lt_self (sub_pos.mpr hab) (lt_add_of_pos_right 1 he)
    change a + (b - a) / (1 + Real.exp (-x)) < b
    linarith
  onto x h := by
    have ha := sub_pos.mpr h.1
    have hb := sub_pos.mpr h.2
    refine ⟨-Real.log ((b - x) / (x - a)), ?_⟩
    rw [neg_neg, Real.exp_log (div_pos hb ha)]
    have he : 1 + (b - x) / (x - a) = (b - a) / (x - a) := by
      field_simp
      ring
    rw [he]
    field_simp [(sub_pos.mpr hab).ne']
    ring

def symmInterval {c : ℝ} (hc : 0 < c) : Chart T {w : ℝ | |w| < c} := by
  have he : {w : ℝ | |w| < c} = Ioo (-c) c := by ext w; simp [abs_lt]
  rw [he]
  exact interval (neg_lt_self hc)

def amplitudes {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Chart T {w : Fin n → ℝ | ‖w‖ < c} := by
  have he : {w : Fin n → ℝ | ‖w‖ < c} = {w | ∀ i, |w i| < c} := by
    ext w
    simp only [mem_ofPred_eq, pi_norm_lt_iff hc, Real.norm_eq_abs]
  rw [he]
  exact pi (fun _ => symmInterval hc)

/-- The two unbounded coordinates are the lower action and the corrected
upper action. Their difference is positive. -/
def actions (q : ℝ) {d : ℝ} (hd : 0 < d) :
    Chart T {w : ℝ × ℝ × ℝ | q < w.1 ∧ w.1 < w.2.1 ∧ |w.2.2| < d} := by
  let A : Chart T (Ioi q ×ˢ (Ioi (0 : ℝ) ×ˢ {x | |x| < d})) :=
    (ray q).prod ((ray 0).prod (symmInterval hd))
  refine ⟨fun x => ((A.map x).1, (A.map x).1 + (A.map x).2.1, (A.map x).2.2),
    A.code.fst.pair ((A.code.fst.add A.code.snd.fst).pair A.code.snd.snd), ?_, ?_, ?_⟩
  · intro x
    have h₁ := analyticAt_fst.comp (A.analytic x)
    have h₂ := analyticAt_snd.comp (A.analytic x)
    exact h₁.prod ((h₁.add (analyticAt_fst.comp h₂)).prod (analyticAt_snd.comp h₂))
  · intro x
    exact ⟨(A.into x).1, lt_add_of_pos_right _ (A.into x).2.1, (A.into x).2.2⟩
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  obtain ⟨w, hw⟩ := A.onto (x, y - x, z) ⟨hx, sub_pos.mpr hy, hz⟩
  exact ⟨w, by simp [hw]⟩

end Chart
end DulacOmin
