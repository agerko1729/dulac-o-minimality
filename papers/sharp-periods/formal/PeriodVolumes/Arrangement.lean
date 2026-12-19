module

public import PeriodVolumes.Weighted
public import PeriodConnection.Coefficients

@[expose] public section

/-!
# Dense coefficient perturbations on a fixed ball

The first label is the ball polynomial at the limiting arrangement.
All labels and the upper polynomial vary in independent copies
of the same full coefficient space.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Filter MvPolynomial Connection
open scoped Topology

variable {m d l : ℕ}

abbrev Arrangement (m d l : ℕ) := Coeffs m d (l+2)

/-- The first label tends to one minus the sum of squares. -/
def labels (s : Arrangement m d l) : Labels m (l+1) :=
  fun i x => eval x (poly s i.castSucc)

def roof (s : Arrangement m d l) (x : RealSpace m) := eval x (poly s (Fin.last (l+1)))

def approximation (s : Arrangement m d l) := weightedVolume (labels s) (roof s)

def sphereTwo (m : ℕ) := {x : RealSpace m | square x = 4}

theorem compact_sphere (m : ℕ) : IsCompact (sphereTwo m) :=
  (compact_two m).of_isClosed_subset (isClosed_eq (square_cont m) continuous_const) (fun _ h => h.le)

/-- Upper inequality on the closed ball and negativity on its sphere. -/
def admissible (m d l : ℕ) : Set (Arrangement m d l) :=
  {s | (∀ x ∈ closedTwo m, product (labels s) x < roof s x) ∧
    ∀ x ∈ sphereTwo m, labels s 0 x < 0}

/-- The strict downward perturbation is used only when taking a limit. -/
def below (s : Arrangement m d l) : Set (Arrangement m d l) :=
  {t | ∀ x ∈ closedTwo m, ∀ i, labels t i x < labels s i x}

theorem continuous_label (i : Fin (l+1)) :
    Continuous (fun z : Arrangement m d l × RealSpace m => labels z.1 i z.2) :=
  poly_continuous _

theorem continuous_roof :
    Continuous (fun z : Arrangement m d l × RealSpace m => roof z.1 z.2) :=
  poly_continuous _

theorem continuous_product :
    Continuous (fun z : Arrangement m d l × RealSpace m => product (labels z.1) z.2) :=
  continuous_finsetProd _ fun i _ => continuous_label i

theorem admissible_open (m d l : ℕ) : IsOpen (admissible m d l) := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have ha : ∀ᶠ t : Arrangement m d l in 𝓝 s, ∀ x ∈ closedTwo m, product (labels t) x < roof t x :=
    (compact_two m).eventually_forall_of_forall_eventually fun x hx =>
      continuous_product.continuousAt.eventually_lt continuous_roof.continuousAt (hs.1 x hx)
  have hb : ∀ᶠ t : Arrangement m d l in 𝓝 s, ∀ x ∈ sphereTwo m, labels t 0 x < 0 :=
    (compact_sphere m).eventually_forall_of_forall_eventually fun x hx =>
      (continuous_label 0).continuousAt.eventually_lt continuousAt_const (hs.2 x hx)
  exact ha.and hb

theorem below_open (s : Arrangement m d l) : IsOpen (below s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change ∀ᶠ y in 𝓝 t, ∀ x ∈ closedTwo m, ∀ i, labels y i x < labels s i x
  have hi (i : Fin (l+1)) : ∀ᶠ y in 𝓝 t, ∀ x ∈ closedTwo m, labels y i x < labels s i x := by
    have hc : Continuous (fun z : Arrangement m d l × RealSpace m => labels s i z.2) :=
      (poly s i.castSucc).continuous_eval.comp continuous_snd
    exact (compact_two m).eventually_forall_of_forall_eventually fun x hx =>
      (continuous_label i).continuousAt.eventually_lt hc.continuousAt (ht x hx i)
  exact (eventually_all.mpr hi).mono fun y hy x hx i => hy i x hx

theorem below_subset {s t : Arrangement m d l} (ht : t ∈ below s) :
    active (labels t) ⊆ active (labels s) :=
  fun _ hx => ⟨hx.1, fun i => (hx.2 i).trans (ht _ (ball_subset_closed _ hx.1) i)⟩

theorem approximation_integrable (s : Arrangement m d l) (hs : s ∈ admissible m d l) :
    IntegrableOn (weight (labels s) (roof s)) (active (labels s)) :=
  integrable_weight (fun i => (poly s i.castSucc).continuous_eval)
    (poly s (Fin.last _)).continuous_eval (fun _ hx => hs.1 _ (ball_subset_closed _ hx.1))

theorem approximation_limit (s : Arrangement m d l) (G : Set (Arrangement m d l))
    (hs : ∀ x, roof s x = product (labels s) x) :
    Tendsto approximation (𝓝[G ∩ admissible m d l ∩ below s] s)
      (𝓝 (volume (active (labels s))).toReal) :=
  weighted_limit continuous_label continuous_roof hs
    (fun _ hy _ hx => hy.1.2.1 _ (ball_subset_closed _ hx.1))
    (fun _ hy => below_subset hy.2)

def shiftBy (s : Arrangement m d l) (v : RealSpace (l+2)) :=
  coefficients d (fun i => poly s i + C (v i))

private theorem shift_poly (s : Arrangement m d l) (v : RealSpace (l+2)) (i : Fin (l+2)) :
    poly (shiftBy s v) i = poly s i + C (v i) :=
  poly_rep _ (fun j => (totalDegree_add ..).trans (max_le (poly_degree s j) (by simp))) _

private theorem shift_cont (s : Arrangement m d l) : Continuous (shiftBy s) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro e
  simp only [shiftBy, coefficients, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C]
  split <;> fun_prop

/-- Translate only the constant coefficients. -/
def shift (s : Arrangement m d l) (a b : ℝ) := shiftBy s (Fin.snoc (fun _ => -a) b)

theorem shift_zero (s : Arrangement m d l) : shift s 0 0 = s := by
  have he : (Fin.snoc (fun _ => -(0 : ℝ)) 0 : RealSpace (l+2)) = 0 := by
    refine funext (Fin.lastCases ?_ (fun _ => ?_)) <;> simp
  funext i e
  simp only [shift,he,shiftBy,coefficients,Pi.zero_apply,map_zero,add_zero,coeff_poly]

theorem shift_continuous (s : Arrangement m d l) :
    Continuous (fun z : ℝ × ℝ => shift s z.1 z.2) := by
  apply (shift_cont s).comp
  apply continuous_pi
  refine Fin.lastCases ?_ (fun i => ?_)
  · simpa only [Fin.snoc_last] using (continuous_snd : Continuous (fun z : ℝ × ℝ => z.2))
  · simp only [Fin.snoc_castSucc]
    fun_prop

theorem shift_labels (s : Arrangement m d l) (a b : ℝ) (i : Fin (l+1)) (x : RealSpace m) :
    labels (shift s a b) i x = labels s i x - a := by
  simp only [labels,shift,shift_poly,Fin.snoc_castSucc,eval_add,eval_C,sub_eq_add_neg]

theorem shift_roof (s : Arrangement m d l) (a b : ℝ) (x : RealSpace m) :
    roof (shift s a b) x = roof s x + b := by
  simp only [roof,shift,shift_poly,Fin.snoc_last,eval_add,eval_C]

/-- First raise the upper polynomial, then decrease the labels in
the resulting open neighborhood. Intersect with any dense locus. -/
theorem approximation_dense (s : Arrangement m d l) {G : Set (Arrangement m d l)}
    (hG : Dense G) (hs : ∀ x, roof s x = product (labels s) x)
    (h₀ : ∀ x ∈ sphereTwo m, labels s 0 x < 0) :
    s ∈ closure (G ∩ admissible m d l ∩ below s) := by
  let U := admissible m d l ∩ below s
  have hU : IsOpen U := (admissible_open ..).inter (below_open s)
  have hsub : U ⊆ closure (G ∩ admissible m d l ∩ below s) := by
    intro x hx
    refine mem_closure_iff.mpr fun W hW hw => ?_
    obtain ⟨y,hy,hg⟩ := hG.inter_open_nonempty _ (hW.inter hU) ⟨x,hw,hx⟩
    exact ⟨y,hy.1,⟨hg,hy.2.1⟩,hy.2.2⟩
  apply closure_minimal hsub isClosed_closure
  have hu (b : ℝ) (hb : 0 < b) : shift s 0 b ∈ closure U := by
    have hl : labels (shift s 0 b) = labels s := by funext i x; rw [shift_labels,sub_zero]
    have hw : shift s 0 b ∈ admissible m d l := by
      constructor
      · intro x _; rw [hl,shift_roof,hs]; linarith
      · rw [hl]; exact h₀
    have ht : Tendsto (fun a => shift s a b) (𝓝[>] (0 : ℝ)) (𝓝 (shift s 0 b)) :=
      ((shift_continuous s).comp (continuous_id.prodMk continuous_const)).continuousWithinAt.tendsto
    apply mem_closure_of_tendsto ht
    filter_upwards [ht.eventually ((admissible_open ..).mem_nhds hw),eventually_mem_nhdsWithin] with a ha hp
    refine ⟨ha,fun x _ i => ?_⟩
    rw [shift_labels]
    exact sub_lt_self _ hp
  have ht : Tendsto (fun b => shift s 0 b) (𝓝[>] (0 : ℝ)) (𝓝 (shift s 0 0)) :=
    ((shift_continuous s).comp (continuous_const.prodMk continuous_id)).continuousWithinAt.tendsto
  rw [shift_zero] at ht
  exact isClosed_closure.mem_of_tendsto ht (eventually_mem_nhdsWithin.mono fun b hb => hu b hb)

end SharpPeriods.Volumes
