module

public import SharpLN.RealCellIntervals
import Mathlib.Tactic.Ring

/-!
# Connectedness and the intrinsic interior of a real LN cell

The conclusions hold for the domain and the enlarged
domain without assuming that the radius values are real.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Cell

open Set Filter Function
open scoped Topology

noncomputable section

variable {n k : ℕ} {δ : ℝ} {C : Cell n} {F : Fiber n}

structure Shape (C : Cell n) : Prop where
  connected : IsConnected C.realDomain
  near : ∀ x ∈ C.realDomain, ∀ᶠ y in 𝓝 x, C.flatten y ∈ C.realDomain

private theorem shape_step (h : Shape C) (ho : ∀ x ∈ C.realDomain, F.orderedAt (liftReal x))
    (hl : ContinuousOn F.lo C.realDomain) (hr : ContinuousOn F.hi C.realDomain) : Shape (C.snoc F) := by
  let T := C.realDomain ×ˢ Ioo (0 : ℝ) 1
  let u : RealSpace n × ℝ → RealSpace (n+1) := fun z =>
    Fin.snoc z.1 (F.mask * (F.lo z.1 + z.2 * (F.hi z.1 - F.lo z.1)))
  have hc : ContinuousOn u T := by
    have ha : ContinuousOn (F.lo ∘ Prod.fst) T := hl.comp continuous_fst.continuousOn (fun _ hx => hx.1)
    have hb : ContinuousOn (F.hi ∘ Prod.fst) T := hr.comp continuous_fst.continuousOn (fun _ hx => hx.1)
    apply continuousOn_pi.mpr
    refine Fin.lastCases ?_ fun j => ?_
    · simp only [u,Fin.snoc_last]
      exact continuousOn_const.mul (ha.add (continuous_snd.continuousOn.mul (hb.sub ha)))
    · simp only [u,Fin.snoc_castSucc]
      exact ((continuous_apply j).comp continuous_fst).continuousOn
  have he : u '' T = (C.snoc F).realDomain := by
    apply subset_antisymm
    · rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
      have hpos := sub_pos.mpr (F.lo_hi x (ho x hx))
      simp only [u,realDomain,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last]
      refine ⟨hx,F.mask_interval _ _ ?_⟩
      exact ⟨lt_add_of_pos_right _ (mul_pos ht.1 hpos),
        by linarith only [mul_lt_mul_of_pos_right ht.2 hpos]⟩
    · intro z hz
      let x := Fin.init z
      let t := z (Fin.last n)
      obtain ⟨hm,ht,ht'⟩ := (F.real_interval x t).mp hz.2
      let s := (t - F.lo x) / (F.hi x - F.lo x)
      have hp := sub_pos.mpr (ht.trans ht')
      refine ⟨(x,s),⟨hz.1,div_pos (sub_pos.mpr ht) hp,(div_lt_one hp).mpr (sub_lt_sub_right ht' _)⟩,?_⟩
      change Fin.snoc x (F.mask * (F.lo x + s * (F.hi x - F.lo x))) = z
      rw [show s * (F.hi x - F.lo x) = t - F.lo x from div_mul_cancel₀ _ hp.ne',add_sub_cancel,hm]
      exact Fin.snoc_init_self z
  refine ⟨he ▸ (h.connected.prod (isConnected_Ioo zero_lt_one)).image u hc,?_⟩
  intro x hx
  let q := fun z : RealSpace (n+1) => C.flatten (Fin.init z)
  have hinit : Continuous (Fin.init : RealSpace (n+1) → RealSpace n) := continuous_pi (fun i => continuous_apply _)
  have ht : Tendsto q (𝓝 x) (𝓝[C.realDomain] (Fin.init x)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [q,Function.comp_def,C.flatten_real hx.1] using (C.flatten.continuous.comp hinit).tendsto x,
      (hinit.tendsto x).eventually (h.near _ hx.1)⟩
  obtain ⟨_,hla,hra⟩ := (F.real_interval _ _).mp hx.2
  have he := (continuous_apply (Fin.last n)).tendsto x
  filter_upwards [ht.eventually self_mem_nhdsWithin,((hl _ hx.1).tendsto.comp ht).eventually_lt he hla,
    he.eventually_lt ((hr _ hx.1).tendsto.comp ht) hra] with y hy hl hr
  simp only [realDomain,mem_ofPred_eq,flatten_init,flatten_last]
  exact ⟨hy,F.mask_interval _ _ ⟨hl,hr⟩⟩

theorem shape (hδ : 0 < δ) (hδ' : δ ≤ 1) (ho : C.orderedOnExtension δ)
    (hb : (C.extend δ).budget k) : Shape C := by
  induction C generalizing k with
  | nil => exact ⟨isConnected_univ,fun _ _ => Eventually.of_forall (fun _ => mem_univ _)⟩
  | snoc C F ih =>
    obtain ⟨_,c,k,hc,hk,_⟩ := hb
    obtain ⟨hl,hr⟩ := F.ends_cont hδ hδ' hk
    exact shape_step (ih ho.1 hc)
      (fun x hx => ho.2 _ (C.domain_subset_extend hδ hδ' (real_mem_domain _ hx))) hl hr

private theorem no_change (C : Cell n) : C.extend 1 = C := by
  induction C with
  | nil => rfl
  | snoc C F ih => cases F <;> simp [extend,ih,Fiber.extend]

private theorem ordered_budget (hb : C.budget k) : C.orderedOnExtension 1 := by
  induction C generalizing k with
  | nil => exact trivial
  | snoc C F ih =>
    obtain ⟨ho,c,k,hc,_,_⟩ := hb
    exact ⟨ih hc,by rwa [no_change]⟩

theorem shape_budget (hb : C.budget k) : Shape C :=
  shape zero_lt_one le_rfl (ordered_budget hb) (by rwa [no_change])

end

end SharpLN.LN.Cell
