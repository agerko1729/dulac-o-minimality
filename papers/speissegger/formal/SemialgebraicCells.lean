module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Sign cells on a compact interval

Include the derivatives among the signs being prescribed. Then a nonempty
cell is an interval whose closure is obtained by allowing equality in every
strict inequality. Extrema of an additional polynomial occur at an endpoint
of the ambient interval or at a root of a nonzero test polynomial, provided
the derivative of the additional polynomial occurs among the tests.
-/

@[expose] public section
noncomputable section

namespace Speissegger.Orders.Elimination
open Set SignType Filter
open scoped Topology
set_option autoImplicit false

variable {ι : Type} (q : ι → Polynomial ℝ) (s : ι → SignType)

/-- Allowing zeros relaxes strict inequalities but preserves equations. -/
def cell (weak : Bool) : Set ℝ :=
  {t | t ∈ Icc (-1 : ℝ) 1 ∧ ∀ i, sign ((q i).eval t) = s i ∨
    (weak = true ∧ sign ((q i).eval t) = 0)}

def anchor (t : ℝ) : Prop :=
  t = -1 ∨ t = 1 ∨ ∃ i, q i ≠ 0 ∧ (q i).eval t = 0

def hit (p : Polynomial ℝ) (weak : Bool) (v : SignType) : Prop :=
  ∃ t ∈ cell q s weak, anchor q t ∧ sign (p.eval t) = v

variable {q s}

lemma cell_subset : cell q s false ⊆ cell q s true := by
  rintro t ⟨ht,h⟩
  exact ⟨ht,fun i => Or.inl ((h i).resolve_right (by simp))⟩

private lemma between_sign (v : SignType) {a b c : ℝ}
    (ha : sign a = v ∨ sign a = 0) (hc : sign c = v ∨ sign c = 0)
    (hac : sign a = v ∨ sign c = v) (h : sign (b-a) = sign (c-b)) :
    sign b = v := by
  generalize he : sign (c-b) = w at h
  cases v <;> cases w <;>
    simp only [zero_eq_zero, neg_eq_neg_one, pos_eq_one, sign_eq_zero_iff,
      sign_eq_neg_one_iff, sign_eq_one_iff] at * <;> grind

private lemma increment (p : Polynomial ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, sign (p.eval b - p.eval a) = sign (p.derivative.eval x) := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun t => p.eval t)
    (fun t => p.derivative.eval t) hab p.continuous.continuousOn (fun t _ => p.hasDerivAt t)
  refine ⟨x,hx,?_⟩
  rw [← (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he, sign_mul,
    sign_pos (sub_pos.mpr hab), mul_one]

/-- Every point strictly between one strict and one weak witness is strict. -/
lemma between (hd : ∀ i, ∃ j, q j = (q i).derivative) {a b : ℝ}
    (ha : a ∈ cell q s true) (hb : b ∈ cell q s true)
    (hs : a ∈ cell q s false ∨ b ∈ cell q s false) : Ioo a b ⊆ cell q s false := by
  have H (n : ℕ) (i : ι) (hi : (q i).natDegree ≤ n) :
      ∀ t ∈ Ioo a b, sign ((q i).eval t) = s i := by
    induction n generalizing i with
    | zero =>
      have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hi)
      intro t _
      rcases hs with hs | hs <;> have h := (hs.2 i).resolve_right (by simp) <;>
        rw [he, Polynomial.eval_C] at h ⊢ <;> exact h
    | succ n ih =>
      obtain ⟨j,hj⟩ := hd i
      have hle : (q j).natDegree ≤ n := by
        rw [hj]
        exact ((q i).natDegree_derivative_le).trans (by omega)
      intro t ht
      obtain ⟨x,hx,ex⟩ := increment (q i) ht.1
      obtain ⟨y,hy,ey⟩ := increment (q i) ht.2
      have eq : sign ((q i).eval t - (q i).eval a) = sign ((q i).eval b - (q i).eval t) := by
        rw [ex,ey,← hj, ih j hle x ⟨hx.1,hx.2.trans ht.2⟩, ih j hle y ⟨ht.1.trans hy.1,hy.2⟩]
      refine between_sign (s i) ((ha.2 i).imp_right And.right) ((hb.2 i).imp_right And.right) ?_ eq
      exact hs.imp (fun h => (h.2 i).resolve_right (by simp))
        (fun h => (h.2 i).resolve_right (by simp))
  intro t ht
  exact ⟨⟨ha.1.1.trans ht.1.le,ht.2.le.trans hb.1.2⟩,fun i => .inl (H _ i le_rfl t ht)⟩

lemma cell_connected (hd : ∀ i, ∃ j, q j = (q i).derivative) :
    IsPreconnected (cell q s false) := by
  apply Set.OrdConnected.isPreconnected
  constructor
  intro a ha b hb t ht
  rcases ht.1.eq_or_lt with rfl | h₁
  · exact ha
  rcases ht.2.eq_or_lt with rfl | h₂
  · exact hb
  exact between hd (cell_subset ha) (cell_subset hb) (.inl ha) ⟨h₁,h₂⟩

lemma cell_dense (hd : ∀ i, ∃ j, q j = (q i).derivative) (h : (cell q s false).Nonempty) :
    cell q s true ⊆ closure (cell q s false) := by
  obtain ⟨a,ha⟩ := h
  intro t ht
  rcases lt_trichotomy a t with h | rfl | h
  · apply closure_mono (between hd (cell_subset ha) ht (.inl ha))
    rw [closure_Ioo h.ne]
    exact ⟨h.le,le_rfl⟩
  · exact subset_closure ha
  · apply closure_mono (between hd ht (cell_subset ha) (.inr ha))
    rw [closure_Ioo h.ne]
    exact ⟨le_rfl,h.le⟩

lemma cell_compact : IsCompact (cell q s true) := by
  let T i := {t | sign ((q i).eval t) = s i ∨ sign ((q i).eval t) = 0}
  have he : cell q s true = Icc (-1 : ℝ) 1 ∩ ⋂ i, T i := by ext; simp [cell,T]
  rw [he]
  refine isCompact_Icc.inter_right (isClosed_iInter fun i => ?_)
  unfold T
  cases s i <;> simp only [zero_eq_zero, neg_eq_neg_one, pos_eq_one, sign_eq_zero_iff,
    sign_eq_neg_one_iff, sign_eq_one_iff, or_self]
  · exact isClosed_eq (q i).continuous continuous_const
  · simp only [← le_iff_lt_or_eq]
    exact isClosed_le (q i).continuous continuous_const
  · have eq (x : ℝ) : 0 < x ∨ x = 0 ↔ 0 ≤ x := by grind
    simp only [eq]
    exact isClosed_le continuous_const (q i).continuous

private lemma same_sign (p : Polynomial ℝ) {t : ℝ} (h : p.eval t ≠ 0) :
    ∀ᶠ u in 𝓝 t, sign (p.eval u) = sign (p.eval t) := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [(isOpen_lt p.continuous continuous_const).mem_nhds h] with u hu
    exact (sign_neg hu).trans (sign_neg h).symm
  · filter_upwards [(isOpen_lt continuous_const p.continuous).mem_nhds h] with u hu
    exact (sign_pos hu).trans (sign_pos h).symm

variable [Finite ι]

private lemma cell_nhds {t : ℝ} {w : Bool} (ht : t ∈ cell q s w) (ha : ¬ anchor q t) :
    cell q s w ∈ 𝓝 t := by
  have h₁ : -1 < t := lt_of_le_of_ne ht.1.1 (fun e => ha (.inl e.symm))
  have h₂ : t < 1 := lt_of_le_of_ne ht.1.2 (fun e => ha (.inr (.inl e)))
  have h : ∀ᶠ u in 𝓝 t, ∀ i, sign ((q i).eval u) = sign ((q i).eval t) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hz : q i = 0
    · simp [hz]
    exact same_sign _ (fun he => ha (.inr (.inr ⟨i,hz,he⟩)))
  filter_upwards [Ioo_mem_nhds h₁ h₂,h] with u hu hs
  exact ⟨⟨hu.1.le,hu.2.le⟩,fun i => by rw [hs]; exact ht.2 i⟩

variable {p : Polynomial ℝ}

private lemma extreme_anchor (hp : p.derivative ≠ 0) (hq : ∃ j, q j = p.derivative)
    {w : Bool} {t : ℝ} (ht : t ∈ cell q s w)
    (he : IsMinOn (fun u => p.eval u) (cell q s w) t ∨
      IsMaxOn (fun u => p.eval u) (cell q s w) t) : anchor q t := by
  by_contra ha
  have hn := cell_nhds ht ha
  have hz : deriv (fun u => p.eval u) t = 0 := he.elim
    (fun h => (h.isLocalMin hn).deriv_eq_zero) (fun h => (h.isLocalMax hn).deriv_eq_zero)
  obtain ⟨j,hj⟩ := hq
  exact ha (.inr (.inr ⟨j,hj ▸ hp,hj ▸ ((p.hasDerivAt t).deriv.symm.trans hz)⟩))

def reaches (q : ι → Polynomial ℝ) (s : ι → SignType) (p : Polynomial ℝ) (v : SignType) :=
  ∃ t ∈ cell q s false, sign (p.eval t) = v

lemma reaches_nonzero (hd : ∀ i, ∃ j, q j = (q i).derivative)
    (hp : p.derivative ≠ 0) (hq : ∃ j, q j = p.derivative) {v : SignType} (hv : v ≠ 0) :
    reaches q s p v ↔ (cell q s false).Nonempty ∧ hit q s p true v := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht' := cell_subset ht
    refine ⟨⟨t,ht⟩,?_⟩
    rcases (sign_ne_zero.mp hv).lt_or_gt with h | h
    · obtain ⟨u,hu,he⟩ := cell_compact.exists_isMinOn ⟨t,ht'⟩ p.continuous.continuousOn
      exact ⟨u,hu,extreme_anchor hp hq hu (.inl he),
        (sign_neg ((he ht').trans_lt h)).trans (sign_neg h).symm⟩
    · obtain ⟨u,hu,he⟩ := cell_compact.exists_isMaxOn ⟨t,ht'⟩ p.continuous.continuousOn
      exact ⟨u,hu,extreme_anchor hp hq hu (.inr he),
        (sign_pos (h.trans_le (he ht'))).trans (sign_pos h).symm⟩
  · rintro ⟨hne,t,ht,_,he⟩
    have hn := same_sign p (sign_ne_zero.mp (he ▸ hv))
    obtain ⟨u,hu,hc⟩ := mem_closure_iff_nhds.mp (cell_dense hd hne ht) _ hn
    exact ⟨u,hc,hu.trans he⟩

lemma reaches_zero (hd : ∀ i, ∃ j, q j = (q i).derivative)
    (hp : p.derivative ≠ 0) (hq : ∃ j, q j = p.derivative) :
    reaches q s p 0 ↔ hit q s p false 0 ∨ reaches q s p (-1) ∧ reaches q s p 1 := by
  constructor
  · rintro ⟨t,ht,hz⟩
    by_cases hn : reaches q s p (-1)
    · by_cases hh : reaches q s p 1
      · exact .inr ⟨hn,hh⟩
      refine .inl ⟨t,ht,extreme_anchor hp hq ht (.inr ?_),hz⟩
      intro u hu
      change p.eval u ≤ p.eval t
      rw [sign_eq_zero_iff.mp hz]
      exact le_of_not_gt fun h => hh ⟨u,hu,sign_pos h⟩
    refine .inl ⟨t,ht,extreme_anchor hp hq ht (.inl ?_),hz⟩
    intro u hu
    change p.eval t ≤ p.eval u
    rw [sign_eq_zero_iff.mp hz]
    exact le_of_not_gt fun h => hn ⟨u,hu,sign_neg h⟩
  · rintro (⟨t,ht,_,hz⟩ | ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩)
    · exact ⟨t,ht,hz⟩
    obtain ⟨t,ht,he⟩ := (cell_connected hd).intermediate_value ha hb p.continuous.continuousOn
      ⟨(sign_eq_neg_one_iff.mp h₁).le,(sign_eq_one_iff.mp h₂).le⟩
    exact ⟨t,ht,sign_eq_zero_iff.mpr he⟩

end Speissegger.Orders.Elimination
