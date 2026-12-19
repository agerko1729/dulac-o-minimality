module

public import PeriodCounts.Scales

@[expose] public section

/-!
# Uniform bounds for volume and integral graphs from bounded lifts
-/

namespace SharpPeriods.Counts

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Explicit pass from logarithmic graph costs to semialgebraic integration
-/

section qLevel

open Height Volumes Flat.Volume

variable {n m d l k : ℕ}

def upper (k n : ℕ) := levelZero^[k] (2^20+n)

theorem initial (k n : ℕ) : 2^20+n ≤ upper k n := levelZero_iterate _ (Nat.zero_le _)

theorem lower (k n : ℕ) : 1000 ≤ upper k n := (by omega : 1000 ≤ 2^20+n) |>.trans (initial k n)

theorem ascend (k n : ℕ) : n ≤ upper k n := (Nat.le_add_left _ _).trans (initial k n)

theorem up {j : ℕ} (h : j ≤ k) : upper j n ≤ upper k n := levelZero_iterate _ h

theorem budget (h : k ≤ 2^20+n) : upper k n ≤ periodFormat n := up h

theorem append {j a : ℕ} (h : Within (upper k n) j a) : a ≤ upper (k+j) n := by
  rw [Nat.add_comm,upper,Function.iterate_add_apply]
  exact h

theorem upper_mono (k : ℕ) : Monotone (upper k) :=
  fun _ _ h => (levelZero_mono.iterate k) (Nat.add_le_add_left h _)

theorem upper_pr (k : ℕ) : Primrec (upper k) :=
  Primrec.nat_iterate (.const k) (Primrec.nat_add.comp (.const _) .id) (levelZero_primrec.comp₂ .right)

theorem request_shift (k n : ℕ) : upper k (requestSize n) ≤ upper (k+13) n := by
  have hr := request (s := 2^20+n) (n := n) (by omega) (by omega)
  have hh : Within (2^20+n) 13 (2^20+requestSize n) := (start (Nat.le_add_right ..)).add hr
  exact combine hh (show Within (2^20+requestSize n) k (upper k (requestSize n)) from le_rfl)

attribute [local irreducible] upper levelZero

theorem volume_bound (k n : ℕ) : integralPrice (upper k) n ≤ upper (k+29) n := by
  have hr : requestSize n ≤ upper (k+13) n := (ascend _ _).trans (request_shift k n)
  have he : labelCount n ≤ upper (k+13) n := (by unfold requestSize at hr; omega)
  have hd : labelDegree (labelCount n) ≤ upper (k+13) n := (by unfold requestSize at hr; omega)
  have h := volume ((by decide : 51 ≤ 1000).trans (lower (k+13) n))
    (ascend (k+13) n) he hd (request_shift k n)
  exact append (k := k+13) (j := 16) h

theorem enlarge {P Q : ℕ → ℕ} (h : IntegralBound P) (he : ∀ n, P n ≤ Q n) : IntegralBound Q := by
  intro n k m N H hN hH hk q A w hq hr
  obtain ⟨hx,hy⟩ := h n k m N H hN hH hk q A w hq hr
  exact ⟨hx.enlarge (he n) (he n),hy.enlarge (he n) (he n)⟩

theorem integral (h : WeightedBound (upper k)) : IntegralBound (upper (k+29)) :=
  enlarge h.integral (volume_bound k)

theorem weighted (h : Bridge.LogBound (upper k)) (hm : 0 < m) (hd : 0 < d) (hn : m+d+l ≤ n) :
    WeightedEstimate m d l (upper (k+72) n) (upper (k+72) n) := by
  obtain ⟨j,hj,D,s,L,hc,ha⟩ := h n m d l hm hd hn
  have he := append (cost (lower k n) hj)
  exact ⟨genericSet D.den,generic_dense _ D.nonzero,(Bridge.chart_cost hc ha).enlarge he he⟩

theorem log_integral (h : Bridge.LogBound (upper k)) : IntegralBound (upper (k+101)) := by
  have hw : WeightedBound (upper (k+72)) := by
    intro n m hm hn
    exact weighted h hm (by unfold labelDegree; positivity) (by unfold requestSize; omega)
  exact integral (k := k+72) hw

end qLevel

/-!
## Uniform bounds for volume and integral graphs from bounded lifts
-/

section qOutput

open Boxes Height Volumes Flat.Volume AlgebraicChart SharpLN.LN

variable {m d l k n : ℕ}

attribute [local irreducible] levelZero

def Models (m d l s : ℕ) : Prop :=
  ∃ (D : Sys m d l) (u : Finset (J m d l)) (L : Values m d l) (h : Certified D u L)
    (t T : ℕ) (W : Fin t → Packing.RawChart (arity m d l)),
    Packing.Covers W (Bridge.ordinary D h.flat) T ∧
      (∀ i, degreeBound (W i).map s) ∧ t ≤ s ∧ 0 < T ∧ T ≤ s

def ModelBound (k : ℕ) : Prop :=
  ∀ n m d l, 0 < m → 0 < d → m+d+l ≤ n → Models m d l (upper k n)

theorem log_bound (h : ModelBound k) : Bridge.LogBound (upper (k+32)) := by
  intro n m d l hm hd hn
  obtain ⟨D,u,L,he,t,T,W,hc,hp,ht,hT,hTs⟩ := h n m d l hm hd hn
  have hs := lower k n
  have hb := ascend k n
  obtain ⟨j,hj,hA⟩ := charts (by omega) (by omega) (by omega) (by omega)
    he.degree.1 hc hp ht hT hTs
  exact ⟨j,append (k := k) (j := 32) hj,D,u,L,he,hA⟩

theorem model_integral (h : ModelBound k) : IntegralBound (upper (k+133)) :=
  log_integral (k := k+32) (log_bound h)

theorem model_weighted (h : ModelBound k) (hm : 0 < m) (hd : 0 < d) (hn : m+d+l ≤ n) :
    WeightedEstimate m d l (upper (k+104) n) (upper (k+104) n) :=
  weighted (k := k+32) (log_bound h) hm hd hn

theorem model_full (h : ModelBound k) (hm : 0 < m) (hd : 0 < d) (hn : m+d+l ≤ n) :
    Psi (arity m d l+1) (weightedGraph (Set.univ : Set (Arrangement m d l)))
      (upper (k+106) n) (upper (k+106) n) := by
  have hy := Bridge.full_cost (model_weighted h hm hd hn)
  let u := upper (k+104) n
  have he : Bridge.admissibleDegree m d l ≤ u :=
    (show Bridge.admissibleDegree m d l ≤ upper 16 n from
      admissible_degree (s := 2^20+n) (by omega) (by omega) (by omega) (by omega)).trans (up (by omega))
  have ha : arity m d l ≤ u :=
    (show arity m d l ≤ upper 3 n from
      (data_size (s := 2^20+n) (by omega) (by omega) (by omega) (by omega)).1).trans (up (by omega))
  have hu : 1000 ≤ u := lower _ n
  have hU := start (le_refl u)
  have hF := (hU.add (start ha)).add (start (show 3 ≤ u by omega))
  have hD := (hU.add (start (show 7 ≤ u by omega))).add (start he)
  exact hy.enlarge (append (k := k+104) (j := 2) hF) (append (k := k+104) (j := 2) hD)

theorem period_integral (h : ModelBound k) (hk : k+133 ≤ 2^20) : IntegralBound periodFormat :=
  enlarge (model_integral h) fun _ => budget (hk.trans (Nat.le_add_right ..))

end qOutput

end
end SharpPeriods.Counts
