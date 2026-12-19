module

public import PeriodGaps.Dominant

@[expose] public section

/-!
# Scaling centered clusters after a single common ramification
-/

namespace SharpPeriods.Alteration.Gaps

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Centered coefficients are controlled by the diameter of a root cluster
-/

section gDiameter

open Clusters Polynomial Probe Metric

variable {m r : ℕ} {c : Space m → Space r}

theorem coeff_cont (i : ℕ) : Continuous (Probe.coeff (r := r) i) := by
  classical
  have hu (k : Fin r) : Continuous (fun x : Space r => x k - mean x) := by
    unfold mean
    fun_prop
  let p (k : Fin r) (x : Space r) := X-C (x k - mean x)
  have hp (k : Fin r) (j : ℕ) : Continuous (fun x => (p k x).coeff j) := by
    simp only [p,coeff_sub,coeff_C]
    by_cases h : j = 0
    · simp only [h,↓reduceIte]; exact continuous_const.sub (hu k)
    simp only [h,↓reduceIte]; exact continuous_const
  have h (s : Finset (Fin r)) : ∀ i, Continuous (fun x => (∏ k ∈ s, p k x).coeff i) := by
    induction s using Finset.induction_on with
    | empty => intro i; simp only [Finset.prod_empty]; exact continuous_const
    | @insert k s hk ih =>
      intro i
      simp only [Finset.prod_insert hk,coeff_mul]
      exact continuous_finsetSum _ (fun j _ => (hp k j.1).mul (ih j.2))
  exact h Finset.univ i

theorem centered_size (x : Space m) {C : ℝ} {b : ℂ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ z, Diff c x z → ‖z‖ ≤ C*‖b‖) :
    ∃ v : Space r, v ∈ closedBall 0 C ∧ ∀ i, entry c i x = Probe.coeff i v * b^(r-i) := by
  obtain ⟨u,hu⟩ := tuple (form_monic (c x)) (form_nat (c x))
  let c₀ := u ⟨0,hr⟩
  have ht (i : Fin r) : ‖u i - c₀‖ ≤ C*‖b‖ :=
    h _ ⟨_,_,hu.symm ▸ factors_root u i,hu.symm ▸ factors_root u ⟨0,hr⟩,rfl⟩
  let v (i : Fin r) := (u i-c₀)/b
  have hv : ‖v‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    by_cases hb : b = 0
    · simpa [v,hb] using hC
    dsimp only [v]
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hb)]
    exact ht i
  have he : u = fun i => c₀+b*v i := by
    funext i
    by_cases hb : b = 0
    · have hh := ht i
      rw [hb,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at hh
      simpa [hb] using hh
    dsimp only [v]
    rw [mul_div_cancel₀ _ hb]
    ring
  refine ⟨v,by simpa using hv,fun i => ?_⟩
  rw [entry,move_factors hr hu,he,centered_affine v hr,coeff_scaleRoots]
  unfold centered Probe.coeff
  rw [factors_degree]
  rfl

theorem diameter_bound (hr : 0 < r) (i : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ A : ℝ, ∀ x (b : ℂ), (∀ z, Diff c x z → ‖z‖ ≤ C*‖b‖) → ‖entry c i x‖ ≤ A*‖b^(r-i)‖ := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Space r) C).exists_bound_of_continuousOn
    (coeff_cont i).continuousOn
  refine ⟨A,fun x b h => ?_⟩
  obtain ⟨v,hv,he⟩ := centered_size x hr hC h
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (hA v hv) (norm_nonneg _)

end gDiameter

/-!
## Normalization of an unordered cluster by its largest gap
-/

section gReduced

open Clusters Polynomial Probe Circuit

variable {m r k : ℕ} {o : Space m} {c : Space m → Space r} {L : Chain o k} {e : Exp m}

def Reduced (c v : Space m → Space r) (e : Exp m) :=
  ∀ᶠ x in 𝓝 0, form (move (c x)) = (form (v x)).scaleRoots (mon e x)

theorem reduced_eq {v : Space m → Space r}
    (h : ∀ i : Fin r, ∀ᶠ x in 𝓝 0, entry c i.val x = mon e x^(r-i.val)*v x i) : Reduced c v e := by
  filter_upwards [eventually_all.mpr h] with x hx
  ext i
  rw [coeff_scaleRoots,form_nat]
  by_cases hi : i < r
  · rw [form_coeff (v x),dite_eq_left hi,mul_comm]
    exact hx ⟨i,hi⟩
  simp [form_coeff,hi,Nat.sub_eq_zero_of_le (le_of_not_gt hi)]

theorem shift_root {u v : Space r} {z b : ℂ}
    (h : form (move u) = (form v).scaleRoots b) :
    (form u).eval (mid u + b*z) = b^r * (form v).eval z := by
  have he := scaleRoots_eval_mul (form v) z b
  rw [form_nat,← h,move_form] at he
  simpa [eval_comp,add_comm] using he

theorem Reduced.lift {v : Space m → Space r} (h : Reduced c v e) :
    ∀ᶠ x in 𝓝 0, ∀ z, Diff v x z → Diff c x (mon e x*z) := by
  filter_upwards [h] with x hx z hz
  have hh (y : ℂ) (hy : (form (v x)).IsRoot y) : (form (c x)).IsRoot (mid (c x) + mon e x*y) := by
    rw [IsRoot,shift_root hx,hy,mul_zero]
  obtain ⟨u,w,hu,hw,rfl⟩ := hz
  exact ⟨_,_,hh u hu,hh w hw,by ring⟩

theorem Reduced.lower {v : Space m → Space r} (h : Reduced c v e) :
    ∀ᶠ x in 𝓝 0, Star x → ∀ z, Diff c x z → ∃ w, Diff v x w ∧ z = mon e x*w := by
  filter_upwards [h] with x hx hs z hz
  have he := hs.nonzero e
  let f y := (y-mid (c x))/mon e x
  have hg (y : ℂ) : mid (c x) + mon e x*f y = y := by
    dsimp only [f]; rw [mul_div_cancel₀ _ he]; ring
  have hh (y : ℂ) (hy : (form (c x)).IsRoot y) : (form (v x)).IsRoot (f y) := by
    have hp := shift_root (z := f y) hx
    rw [hg,hy] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero _ he)
  obtain ⟨u,w,hu,hw,rfl⟩ := hz
  exact ⟨_,⟨_,_,hh u hu,hh w hw,rfl⟩,by linear_combination hg w - hg u⟩

theorem Reduced.nonzero {v : Space m → Space r} (h : Reduced c v e) (hv : Regular v 0)
    (he : L.Occurs (Diff c) e) : v 0 ≠ 0 := by
  intro hz
  have hc : 0 < L.C := zero_lt_one.trans_le L.large
  let b := 1/(2*L.C)
  have ha := small_roots hv.analytic.continuousAt hz (show 0 < b by unfold b; positivity)
  obtain ⟨x,⟨hs,z,hz,hh⟩,hx,ht⟩ := (he.and_eventually (h.lower.and ha)).exists
  obtain ⟨w,⟨u,t,hu,hw,rfl⟩,rfl⟩ := hx hs z hz
  have hp : ‖u-t‖ < b+b := (norm_sub_le ..).trans_lt (add_lt_add (ht u hu) (ht t hw))
  have hy : Similar L.C (u-t) 1 := by
    apply Similar.cancel _ (hs.nonzero e)
    rwa [one_mul,mul_comm (u-t)]
  have hf : L.C*(b+b) = 1 := by unfold b; field_simp; ring
  exact (by simpa [hf] using mul_lt_mul_of_pos_left hp hc : L.C*‖u-t‖ < 1).not_ge (by simpa using hy.2)

end gReduced

/-!
## Scaling centered clusters after a single common ramification
-/

section gFirstScale

open Clusters Polynomial Probe Circuit

variable {m r k : ℕ} {o : Space m} {c : Space m → Space r} {L : Chain o k} {e : Exp m}

theorem entry_regular (h : Regular c 0) (i : ℕ) : Regular (entry c i) 0 :=
  (h.post move_poly).post (form_poly i)

theorem clustered (h : Regular c 0) (hn : Nonempty (Index r (entry c))) :
    ∃ᶠ x in 𝓝 0, Star x ∧ ∃ z, Diff c x z ∧ z ≠ 0 := by
  obtain ⟨i,hi⟩ := hn
  by_contra! he
  apply hi
  have hs : ∀ᶠ x in 𝓝 0, Star x → ‖entry c i.val x‖ ≤ 0*‖mon 0 x‖ := by
    filter_upwards [he] with x hx hu
    have hh : ∀ z, Diff c x z → ‖z‖ ≤ (1:ℝ)*‖(0:ℂ)‖ := by
      intro z hz; simp [hx hu z hz]
    obtain ⟨v,_,hv⟩ := centered_size x i.pos zero_le_one hh
    simp [hv,zero_pow (Nat.sub_pos_of_lt i.isLt).ne']
  exact (extend_bound (entry_regular h _) hs).mono fun _ hx => norm_le_zero_iff.mp (by simpa using hx)

theorem split_scale (hr : 0 < r) (h : Regular c 0) (he : L.First (Diff c) e) :
    ∃ s : Circuit.Scale o r (entry c), s.q = 1 ∧ s.e = e ∧ (L.remove e).Covers (Diff (Circuit.shrink s)) := by
  have each (i : ℕ) : ∃ b : Space m → ℂ, Regular b 0 ∧ (Null (entry c i) 0 → b 0 = 0) ∧
      (∀ᶠ x in 𝓝 0, entry c i x = mon e x^(r-i) * b x) := by
    by_cases hn : Null (entry c i) 0
    · exact ⟨fun _ => 0,.const _ _,fun _ => rfl,hn.mono fun _ hx => hx.trans (mul_zero _).symm⟩
    obtain ⟨A,hA⟩ := diameter_bound (c := c) hr i (zero_le_one.trans L.large)
    let p v := e v*(r-i)
    have hb : ∀ᶠ x in 𝓝 0, Star x → ‖entry c i x‖ ≤ A * ‖mon p x‖ := by
      filter_upwards [he.upper] with x hx hs
      rw [show mon p x = mon e x^(r-i) from mon_pow ..]
      exact hA x _ (hx hs)
    obtain ⟨b,hb,hq⟩ := divide (entry_regular h i) hb
    exact ⟨b,hb,fun hu => (hn hu).elim,by simpa only [p,mon_pow] using hq⟩
  choose b hb hz hq using each
  let v (x : Space m) (i : Fin r) := b i.val x
  have hv : Regular v 0 := .vector fun _ => hb _
  have ha : Reduced c v e := reduced_eq fun i => hq i.val
  have hl : ∃ i < r, b i 0 ≠ 0 := by
    by_contra! hh
    exact ha.nonzero hv he.occurs (funext fun i => hh _ i.isLt)
  refine ⟨⟨1,by decide,hr,e,(L.size he.mem).2,b,fun i _ => hb i,hl,hz,?_⟩,rfl,rfl,he.remove ha.lift⟩
  intro i _
  simpa only [ram_one] using hq i

end gFirstScale

end
end SharpPeriods.Alteration.Gaps
