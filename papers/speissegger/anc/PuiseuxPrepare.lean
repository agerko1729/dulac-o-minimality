module
public import PuiseuxLead
public import PuiseuxFactor

/-! In the separated case, Taylor division in the state variable
adds one horizontal coefficient at a time. Its state exponent is
zero while every exponent of the shifted tail is positive. -/
@[expose] public section
noncomputable section
open Set Filter Topology Hilbert16.Interior
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x u g g' : X → ℝ}

def Prepared (l : Filter X) (x u g : X → ℝ) :=
  ∃ (a : ℚ) (j : ℕ), Lead l x u g a j

theorem Prepared.congr (hg : Prepared l x u g) (he : g =ᶠ[l] g') : Prepared l x u g' := by
  obtain ⟨a,j,h⟩ := hg
  exact ⟨a,j,h.congr he⟩

theorem Prepared.power (hg : Prepared l x u g) (a : ℚ)
    (hx : ∀ᶠ z in l, 0 < x z) (hu : ∀ᶠ z in l, 0 < u z) :
    Prepared l x u (fun z => H a (x z) * g z) := by
  obtain ⟨c,j,h⟩ := hg
  exact ⟨a+c,j,by simpa only [mono,H_zero,mul_one,zero_add] using h.scale hx hu a 0⟩

variable {r : ℚ}

private theorem horizontal (hx : Tendsto x l (𝓝[>] 0)) (hr : 0 < r) :
    Small l x u (fun z => H r (x z)) 0 := by
  have hh : mono x u r 0 = H r ∘ x := by ext; simp [mono]
  have ht := Small.arg (x := x) (u := u) (r := r) (t := 0) (hh.symm ▸ (H_lim hr).comp hx)
  rwa [hh] at ht

private theorem vertical (hu : Separated l x u) : Small l x u u 0 := by
  have hh : mono x u 0 1 = u := by ext; simp [mono]
  have ht : Tendsto (mono x u 0 1) l (𝓝 0) := by rw [hh]; exact hu.2.1
  simpa only [hh] using Small.arg ht

theorem Prepared.peel (hg : Prepared l x u g) (hx : Tendsto x l (𝓝[>] 0))
    (hu : Separated l x u) (hr : 0 < r) {A : ℝ → ℝ} (ha : AnalyticAt ℝ A 0) :
    Prepared l x u (fun z => A (H r (x z)) + u z * g z) := by
  obtain ⟨a,j,h⟩ := hg
  have hz : ∀ᶠ z in l, 0 < x z := hx.eventually self_mem_nhdsWithin
  have hs : Lead l x u (fun z => u z * g z) a (↑(j+1):ℚ) := by
    simpa [mono,add_comm] using h.scale hz hu.1 0 1
  have ht : Tendsto (fun z => H r (x z)) l (𝓝 0) := (H_lim hr).comp hx
  by_cases zz : ∀ᶠ t in 𝓝 (0:ℝ), A t = 0
  · refine ⟨a,j+1,hs.congr ?_⟩
    filter_upwards [ht.eventually zz] with z he
    rw [he,zero_add]
  obtain ⟨k,B,hb,he,hn⟩ := factor₁ ha zz
  have hB : Small l x u (fun z => B (H r (x z))) (B 0) :=
    (horizontal hx hr).apply₂ (vertical hu) (hb.comp_of_eq analyticAt_fst rfl)
  have hA : Lead l x u (fun z => A (H r (x z))) (r*k) 0 := by
    refine ⟨_,_,hB,hn,?_⟩
    filter_upwards [hz,ht.eventually he] with z hpos e
    simpa only [mono,H_nat hpos,H_zero,mul_one] using e
  rcases hu.order hz (a-r*k) (j+1) (Nat.succ_ne_zero _) with ht | ht
  · refine ⟨r*k,0,?_⟩
    simpa only [Nat.cast_zero] using hA.plus hs hz hu.1 (by simpa only [sub_zero] using ht)
  · refine ⟨a,j+1,?_⟩
    exact (hs.plus hA hz hu.1 (by simpa only [neg_sub,zero_sub] using ht)).congr
      (.of_forall fun z => add_comm _ _)

private theorem slice {A : ℝ × ℝ → ℝ} (ha : AnalyticAt ℝ A (0,0)) :
    AnalyticAt ℝ (fun t : ℝ => A (0,t)) 0 :=
  ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

private theorem at_zero {A : ℝ × ℝ → ℝ} (ha : AnalyticAt ℝ A (0,0))
    {J : ℝ → ℝ} (hj : AnalyticAt ℝ J 0) (d : ℕ)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), A (0,t) = t^d * J t) :
    A (0,0) = 0^d * J 0 := by
  have hl : Tendsto (fun t : ℝ => A (0,t)) (𝓝[>] 0) (𝓝 (A (0,0))) :=
    (slice ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hl.congr' he)
    (((continuousAt_id.pow d).mul hj.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)

private theorem by_order (hx : Tendsto x l (𝓝[>] 0)) (hu : Separated l x u) (hr : 0 < r)
    (d : ℕ) {A : ℝ × ℝ → ℝ} (ha : AnalyticAt ℝ A (0,0))
    {J : ℝ → ℝ} (hj : AnalyticAt ℝ J 0) (hn : J 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), A (0,t) = t^d * J t) :
    Prepared l x u (fun z => A (H r (x z),u z)) := by
  induction d generalizing A with
  | zero =>
    have hn' : A (0,0) ≠ 0 := by rw [at_zero ha hj 0 he,pow_zero,one_mul]; exact hn
    refine ⟨0,0,_,_,(horizontal hx hr).apply₂ (vertical hu) ha,hn',?_⟩
    exact .of_forall fun z => by simp [mono]
  | succ d ih =>
    have h₀ : A (0,0) = 0 := by rw [at_zero ha hj (d+1) he,zero_pow (Nat.succ_ne_zero _),zero_mul]
    obtain ⟨B,hb,hid,_⟩ := Root.divide ha
    have hq : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝[>] 0) (𝓝 (0,0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    have he' : ∀ᶠ t in 𝓝[>] (0:ℝ), B (0,t) = t^d * J t := by
      filter_upwards [he,hq.eventually hid,self_mem_nhdsWithin] with t e e' ht
      change A (0,t) = A (0,0) + t * B (0,t) at e'
      rw [e,h₀,zero_add,pow_succ] at e'
      apply mul_left_cancel₀ (ne_of_gt (show 0 < t from ht))
      rw [← e']; ring
    have hs := (ih hb he').peel hx hu hr (ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
    apply hs.congr
    exact (((H_lim hr).comp hx).prodMk_nhds hu.2.1).eventually hid |>.mono fun _ h => h.symm

/-- A nonzero expression is one monomial times a unit in small monomials. -/
theorem Form.prepare (hf : Form l x u 0 g) (hx : Tendsto x l (𝓝[>] 0))
    (hu : Separated l x u) :
    (∀ᶠ z in l, g z = 0) ∨ Prepared l x u g := by
  obtain ⟨ν,_,r,hr,F,hF,_,eq⟩ := hf
  have hp : ∀ᶠ z in l, 0 < x z := hx.eventually self_mem_nhdsWithin
  have ht : Tendsto (fun z => (H r (x z),u z)) l (𝓝 (0,0)) :=
    ((H_lim hr).comp hx).prodMk_nhds hu.2.1
  by_cases hc : F =ᶠ[𝓝 (0,0)] (fun _ => 0)
  · left
    filter_upwards [hp,eq,ht.eventually hc] with z hz he hh
    exact (div_eq_zero_iff.mp (he.trans hh)).resolve_right (H_ne hz ν)
  right
  obtain ⟨k,G,hG,hfg,ng⟩ := factor hF hc
  obtain ⟨n,J,hj,he,hn⟩ := factor₁ (slice hG) ng
  have hv := by_order hx hu hr n hG hj hn (he.filter_mono nhdsWithin_le_nhds)
  apply (hv.power (ν+r*k) hp hu.1).congr
  filter_upwards [hp,eq,ht.eventually hfg] with z hz hh h'
  have heq := (div_eq_iff (H_ne hz ν)).mp (hh.trans h')
  rw [heq,H_add hz,H_nat hz]
  ring

end Speissegger.Puiseux
