module

public import PeriodGaps.Center

@[expose] public section

/-!
# A single polynomial projection controls the entire root tree
-/

namespace SharpPeriods.Alteration.Gaps

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Enumerating all branches of a monic polynomial with ordered gap scales
-/

section gEnum

open Probe Clusters Circuit

variable {m r N H k j : ℕ} {C : Palette} {o : Space m} {c : Space m → Space r} {L : Chain o k}

theorem Chain.Covers.divisor {s : ℕ} {v : Space m → Space s} (h : L.Covers (Diff c))
    (he : ∀ᶠ x in 𝓝 0, form (v x) ∣ form (c x)) : L.Covers (Diff v) := by
  apply h.sub
  filter_upwards [he] with x hx z hz
  obtain ⟨u,w,hu,hw,rfl⟩ := hz
  have hh {a : ℂ} (ha : (form (v x)).IsRoot a) : (form (c x)).IsRoot a :=
    Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr ha).trans hx)
  exact ⟨u,w,hh hu,hh hw,rfl⟩

def Enumerate (C : Palette) (o : Space m) (N j k : ℕ) :=
  ∀ r ≤ j, r ≤ N → ∀ H (c : Space m → Space r) (L : Chain o k),
    L.Covers (Diff c) → Point C H o c → Labeled C o c 1 (rootCost N H j)

private theorem fork (ih : Enumerate C o N j k) (hr : r ≤ j+1) (hr' : r ≤ N)
    (h : L.Covers (Diff c)) (hp : Point C (scaleCost N H) o c) (hpos : 0 < r) (hz : move (c 0) ≠ 0) :
    Labeled C o c 1 (paired N (rootCost N (advance N H) j)) := by
  obtain ⟨a,b,he,ha,hb,p,q,hq,hpq⟩ := split_exists hpos hz
  subst r
  obtain ⟨u,v,hu,hv,hm⟩ := split_point hr' hp hq hpq
  have hh : scaleCost N H + splitCost N ≤ advance N H := by unfold advance; omega
  have hv' {t : ℕ} (ht : t < a+b) {u : Space m → Space t} (h₁ : Point C (advance N H) o u)
      (h₂ : ∀ᶠ x in 𝓝 0, form (u x) ∣ form (c x)) :
      Labeled C o u 1 (N+1+rootCost N (advance N H) j) :=
    (ih t (by omega) (ht.le.trans hr') _ u L (h.divisor h₂) h₁).mono (Nat.le_add_left ..)
  have h₁ := hv' ha (hu.mono hh) (hm.mono fun x hx => ⟨form (v x),hx⟩)
  have h₂ := hv' hb (hv.mono hh) (hm.mono fun x hx => ⟨form (u x),hx.trans (mul_comm ..)⟩)
  exact h₁.append h₂ (by decide) hm

/-- After one ramification all recursive splits use just a shift, division
by a monomial and regular implicit factorization. -/
theorem enumerate (o : Space m) (hC : Rich C N) (hm : m ≤ N) (hk : k ≤ N)
    (j : ℕ) : Enumerate C o N j k := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro r hr hr' H c L he hp
    by_cases hi : Nonempty (Index r (entry c))
    swap
    · have hz : ∀ i < r, Null (entry c i) 0 := by
        intro i hi'
        by_contra ht
        exact hi ⟨⟨⟨i,hi'⟩,ht⟩⟩
      exact (Labeled.coincident hp hC hr' hz).mono
        ((show N*(H+3) ≤ advance N H by unfold advance; omega).trans (root_ge ..))
    have hrpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (Classical.choice hi).1.isLt
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨e,he⟩ := he.first (clustered hp.regular hi)
      obtain ⟨s,hq,hs,h⟩ := split_scale hrpos hp.regular he
      have hs' : degree s.e ≤ N := by rw [hs]; exact (L.size he.mem).1.trans hk
      have hv := fork (ih j (by omega)) hr hr' h (scale_point hC hr' hp s hs')
        hrpos (Circuit.shrink_move s hrpos)
      let B := rootCost N (advance N H) j
      have hle : H ≤ B := (advance_ge N H).trans ((advance_ge N _).trans (root_ge ..))
      have hu := Labeled.restore (hp.mono (hle.trans (by unfold paired; omega : B ≤ paired N B))) s hv
        (by decide) hC hs' (by rw [hq]; omega) hr' hm
      rw [hq,one_mul] at hu
      rw [root_step]
      exact hu.mono (show restoreCost N (paired N B) ≤ advance N B by unfold advance; omega)

end gEnum

/-!
## A single polynomial projection controls the entire root tree
-/

section gRoots

open Probe Circuit Clusters

variable {n d D m N k H : ℕ} {P : Source n d D} (E : Equation P)
    {β : Space m → Space n} {o : Space m} {C : Palette}

theorem initial (h : Regular β 0) (hb : Marked o k (fun x => pol E.A (β x))) :
    ∃ L : Chain o (k*multiplier d), L.Covers (Diff (fun x => P.family (β (ram o (multiplier d) x)))) := by
  obtain ⟨T⟩ := data h hb
  have hc := (ram_reg (b := o) (h.post P.family_poly) (mult_pos d)).analytic.continuousAt
  obtain ⟨b,hb⟩ := bounded_roots hc
  obtain ⟨A,hA,ha⟩ := T.approx (b+b)
  refine ⟨⟨T.span,T.span_order,T.span_bound,A,hA⟩,?_⟩
  filter_upwards [hb,ha] with x hx hh _ z hz hn
  obtain ⟨u,v,hu,hv,rfl⟩ := hz
  exact hh u v ((P.family_root ..).mp hu) ((P.family_root ..).mp hv) (sub_ne_zero.mp hn)
    ((norm_sub_le ..).trans (add_le_add (hx u hu).le (hx v hv).le))

def budget (N H : ℕ) := rootCost N (N+1+H) N

theorem labeled (h : Regular β 0) (hb : Marked o k (fun x => pol E.A (β x)))
    (hf : Point C H o (fun x => P.family (β x))) (hC : Rich C N) (hm : m ≤ N)
    (hd : d ≤ N) (hq : multiplier d ≤ N) (hk : k*multiplier d ≤ N) :
    ∃ z : Space m → Space d, Point C (budget N H) o z ∧
      (∀ᶠ x in 𝓝 0, form (P.family (β (ram o (multiplier d) x))) = Probe.factors (z x)) ∧
        ∀ i j, Null (fun x => z x i - z x j) 0 ∨ Marked o (k*multiplier d) (fun x => z x i - z x j) := by
  obtain ⟨L,hL⟩ := initial E h hb
  have hv := (hf.ram (mult_pos d)).mono (show multiplier d+1+H ≤ N+1+H by omega)
  obtain ⟨z,hz,he⟩ := enumerate o hC hm hk N d hd hd _ _ L hL hv
  simp only [ram_one] at he
  refine ⟨z,hz,he,fun i j => ?_⟩
  apply Chain.separate ((hz.coord i).regular.sub (hz.coord j).regular) hL
  filter_upwards [he] with x hx
  exact ⟨_,_,hx.symm ▸ factors_root (z x) i,hx.symm ▸ factors_root (z x) j,rfl⟩

end gRoots

end
end SharpPeriods.Alteration.Gaps
