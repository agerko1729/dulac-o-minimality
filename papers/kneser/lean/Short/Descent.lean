import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Descent for one polynomial

The coefficients need not form a domain. The schedule is any sequence of
blocks returning to every block infinitely often. No bound on the return
times is needed.
-/

noncomputable section

open MvPolynomial

namespace Short.Descent

variable {σ R B : Type*} [CommRing R]

/-- Minimum occurring weight, with a harmless default on the zero polynomial. -/
def least (w : σ → ℕ) (p : MvPolynomial σ R) : ℕ :=
  sInf {n | ∃ a ∈ p.support, Finsupp.weight w a = n}

theorem least_le (w : σ → ℕ) {p : MvPolynomial σ R}
    {a : σ →₀ ℕ} (ha : a ∈ p.support) : least w p ≤ Finsupp.weight w a :=
  Nat.sInf_le ⟨a, ha, rfl⟩

theorem least_mem (w : σ → ℕ) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ a ∈ p.support, Finsupp.weight w a = least w p := by
  obtain ⟨a, ha⟩ := support_nonempty.mpr hp
  exact Nat.sInf_mem (s := {n | ∃ b ∈ p.support, Finsupp.weight w b = n})
    ⟨_, a, ha, rfl⟩

def low (w : σ → ℕ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  weightedHomogeneousComponent w (least w p) p

theorem low_homogeneous (w : σ → ℕ) (p : MvPolynomial σ R) :
    IsWeightedHomogeneous w (low w p) (least w p) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem low_ne_zero (w : σ → ℕ) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    low w p ≠ 0 := by
  obtain ⟨a, ha, he⟩ := least_mem w hp
  have h := mem_support_iff.mp ha
  intro h0
  apply h
  have hx := congrArg (fun q : MvPolynomial σ R => q.coeff a) h0
  simpa [low, coeff_weightedHomogeneousComponent, he] using hx

theorem low_support (w : σ → ℕ) (p : MvPolynomial σ R) :
    (low w p).support ⊆ p.support := by
  intro a ha
  rw [mem_support_iff, low, coeff_weightedHomogeneousComponent] at ha
  exact mem_support_iff.mpr (fun h => ha (by simp [h]))

variable (W : B → σ → ℕ) (S : B → MvPolynomial σ R → MvPolynomial σ R)

/-- Every contribution to the difference has strictly lower weight in
the chosen block and unchanged weight in every other block. -/
def Lowers : Prop :=
  ∀ (i : B) (p : MvPolynomial σ R) (b : σ →₀ ℕ), b ∈ (S i p - p).support →
    ∃ a ∈ p.support, Finsupp.weight (W i) b < Finsupp.weight (W i) a ∧
      ∀ j ≠ i, Finsupp.weight (W j) b = Finsupp.weight (W j) a

variable {W S}

namespace Lowers

variable (h : Lowers W S) (i : B) {p : MvPolynomial σ R}

include h in
theorem nonzero (hp : p ≠ 0) : S i p ≠ 0 := by
  classical
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image p.support
    (Finsupp.weight (W i)) (support_nonempty.mpr hp)
  intro hz
  have ha' : a ∈ (S i p - p).support := by
    simpa [hz] using ha
  obtain ⟨b, hb, hlt, -⟩ := h i p a ha'
  exact (not_lt_of_ge (hm b hb)) hlt

include h in
theorem bound (j : B) {k : ℕ}
    (hp : ∀ a ∈ p.support, Finsupp.weight (W j) a ≤ k) :
    ∀ a ∈ (S i p).support, Finsupp.weight (W j) a ≤ k := by
  intro a ha
  by_cases hm : a ∈ p.support
  · exact hp a hm
  have ha' : a ∈ (S i p - p).support := by
    have h0 : p.coeff a = 0 := by simpa [mem_support_iff] using hm
    simpa [mem_support_iff, h0] using ha
  obtain ⟨b, hb, hlt, he⟩ := h i p a ha'
  by_cases hji : j = i
  · subst j
    exact hlt.le.trans (hp b hb)
  · rw [he j hji]
    exact hp b hb

include h in
theorem reflect {j : B} (hji : j ≠ i) {k : ℕ}
    (hs : IsWeightedHomogeneous (W j) (S i p) k) :
    IsWeightedHomogeneous (W j) p k := by
  classical
  intro a ha
  by_contra hbad
  let T := p.support.filter (fun b => Finsupp.weight (W j) b ≠ k)
  have hT : T.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨mem_support_iff.mpr ha, hbad⟩⟩
  obtain ⟨b, hb, hm⟩ := Finset.exists_max_image T (Finsupp.weight (W i)) hT
  obtain ⟨hb', hbk⟩ := Finset.mem_filter.mp hb
  have hz : (S i p).coeff b = 0 := by
    by_contra hn
    exact hbk (hs hn)
  have hb'' : b ∈ (S i p - p).support := by
    simpa [mem_support_iff, hz] using hb'
  obtain ⟨c, hc, hlt, he⟩ := h i p b hb''
  have hc' : c ∈ T := Finset.mem_filter.mpr ⟨hc, (he j hji) ▸ hbk⟩
  exact (not_lt_of_ge (hm c hc')) hlt

include h in
theorem fixed {k : ℕ}
    (hp : IsWeightedHomogeneous (W i) p k)
    (hs : IsWeightedHomogeneous (W i) (S i p) k) :
    S i p = p := by
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨a, ha⟩ := support_nonempty.mpr hn
  obtain ⟨b, hb, hlt, -⟩ := h i p a ha
  rw [(hs.sub hp) (mem_support_iff.mp ha), hp (mem_support_iff.mp hb)] at hlt
  exact (lt_irrefl k) hlt

end Lowers

variable (W S)

def step (i : B) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  S i (low (W i) p)

def orbit (pick : ℕ → B) (p : MvPolynomial σ R) : ℕ → MvPolynomial σ R
  | 0 => p
  | n + 1 => step W S (pick n) (orbit pick p n)

variable {W S}

theorem step_degree (h : Lowers W S) (i j : B) (p : MvPolynomial σ R) :
    weightedTotalDegree (W j) (step W S i p) ≤ weightedTotalDegree (W j) p :=
  Finset.sup_le (h.bound i j
    (fun _ ha => le_weightedTotalDegree (W j) (low_support (W i) p ha)))

theorem step_degree_selected (h : Lowers W S) (i : B) (p : MvPolynomial σ R) :
    weightedTotalDegree (W i) (step W S i p) ≤ least (W i) p :=
  Finset.sup_le (h.bound i i
    (fun _ ha => (low_homogeneous (W i) p (mem_support_iff.mp ha)).le))

theorem orbit_nonzero (h : Lowers W S) (pick : ℕ → B) {p : MvPolynomial σ R}
    (hp : p ≠ 0) (n : ℕ) : orbit W S pick p n ≠ 0 := by
  induction n with
  | zero => exact hp
  | succ n ih => exact h.nonzero _ (low_ne_zero _ ih)

theorem exists_constant_of_antitone {f : ℕ → ℕ} (hf : Antitone f) :
    ∃ n : ℕ, ∀ m ≥ n, f m = f n := by
  obtain ⟨n, hn⟩ := Nat.sInf_mem (s := Set.range f) ⟨f 0, 0, rfl⟩
  exact ⟨n, fun m hm => le_antisymm (hf hm) (hn.le.trans (Nat.sInf_le ⟨m, rfl⟩))⟩

/-- The entire orbit is eventually a single nonzero polynomial fixed by
each substitution, homogeneous for every block grading. -/
theorem orbit_stabilizes [Fintype B] (h : Lowers W S) (pick : ℕ → B)
    (hrecur : ∀ i n, ∃ m ≥ n, pick m = i)
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ N f, f ≠ 0 ∧ (∀ n ≥ N, orbit W S pick p n = f) ∧
      ∀ i, IsWeightedHomogeneous (W i) f (weightedTotalDegree (W i) f) ∧ S i f = f := by
  classical
  let a := orbit W S pick p
  let d := fun n i => weightedTotalDegree (W i) (a n)
  have ha (n : ℕ) : a (n + 1) = step W S (pick n) (a n) := rfl
  have hd (n : ℕ) (i : B) : d (n + 1) i ≤ d n i := step_degree h _ _ _
  have hmono : Antitone (fun n => ∑ i, d n i) :=
    antitone_nat_of_succ_le (fun n => Finset.sum_le_sum (fun i _ => hd n i))
  obtain ⟨N, hN⟩ := exists_constant_of_antitone hmono
  have hdN (n : ℕ) (hn : N ≤ n) (i : B) : d n i = d N i := by
    have hle (j : B) : d n j ≤ d N j :=
      antitone_nat_of_succ_le (f := fun k => d k j) (fun k => hd k j) hn
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp (hN n hn) i
      (Finset.mem_univ i)
  have hselected (n : ℕ) (hn : N ≤ n) :
      IsWeightedHomogeneous (W (pick n)) (a n) (d N (pick n)) := by
    have hb : d (n + 1) (pick n) ≤ least (W (pick n)) (a n) :=
      step_degree_selected h _ _
    rw [hdN _ (by omega)] at hb
    intro x hx
    have he : Finsupp.weight (W (pick n)) x ≤ d n (pick n) :=
      le_weightedTotalDegree _ (mem_support_iff.mpr hx)
    rw [hdN _ hn] at he
    exact le_antisymm he (hb.trans (least_le _ (mem_support_iff.mpr hx)))
  have hmove (n : ℕ) (hn : N ≤ n) : a (n + 1) = S (pick n) (a n) := by
    obtain ⟨x, hx, he⟩ := least_mem (W (pick n)) (orbit_nonzero h pick hp n)
    have hw : least (W (pick n)) (a n) = d N (pick n) :=
      he.symm.trans (hselected n hn (mem_support_iff.mp hx))
    rw [ha, step, low, hw, (hselected n hn).weightedHomogeneousComponent_same]
  have hall (n : ℕ) (hn : N ≤ n) (i : B) :
      IsWeightedHomogeneous (W i) (a n) (d N i) := by
    have hback (k : ℕ) : ∀ l ≥ N, pick (l + k) = i →
        IsWeightedHomogeneous (W i) (a l) (d N i) := by
      induction k with
      | zero =>
        intro l hl hi
        simp only [Nat.add_zero] at hi
        simpa only [hi] using hselected l hl
      | succ k ih =>
        intro l hl hi
        by_cases he : pick l = i
        · simpa only [he] using hselected l hl
        have hh := ih (l + 1) (by omega) (by rw [show l + 1 + k = l + (k + 1) by omega, hi])
        rw [hmove l hl] at hh
        exact h.reflect (pick l) (Ne.symm he) hh
    obtain ⟨m, hm, hi⟩ := hrecur i n
    apply hback (m - n) n hn
    rwa [Nat.add_sub_of_le hm]
  have hfixed (n : ℕ) (hn : N ≤ n) : S (pick n) (a n) = a n := by
    apply h.fixed (pick n) (hselected n hn)
    rw [← hmove n hn]
    exact hall (n + 1) (by omega) (pick n)
  have hconst (n : ℕ) (hn : N ≤ n) : a n = a N := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hmove n hn, hfixed n hn, ih]
  refine ⟨N, a N, orbit_nonzero h pick hp N, hconst, fun i => ⟨hall N le_rfl i, ?_⟩⟩
  obtain ⟨m, hm, hi⟩ := hrecur i N
  simpa only [hi, hconst m hm] using hfixed m hm

end Short.Descent
