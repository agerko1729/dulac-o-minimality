module

public import PeriodAlteration.Scale

@[expose] public section

/-!
# Resolution of implicit algebraic germs in arbitrary dimension
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Resolving a prepared expansion
-/

section Ready

variable {n d : ℕ} {a : ℕ → Space n → ℂ} {H : Cyl n → ℂ} {g : Space n → ℂ}
  {I : Type} {U : Ultrafilter I} {v : I → Cyl n}

theorem prepared_resolves (hd : 0 < d) (hvert : ∀ k < d, Vertical n k)
    (ha : Prepared d a) (hl : ∀ k < d, a k 0 = 0) (hc : Null (a (d-1)) 0)
    (hv : Tendsto v U (𝓝 (0,0))) (hg : Normal g) (hH : Regular H (0,0)) (hn : H (0,0) ≠ 0) :
    Resolved (n+1) U v (0,0) (fun z => g z.1 * expand d a H z) := by
  by_cases hi : Nonempty (Index d a)
  swap
  · have hz (k : Fin d) : Null (a k.val) 0 := by
      by_contra h
      exact hi ⟨⟨k,h⟩⟩
    have hz' : ∀ᶠ z : Space n in 𝓝 0, ∀ k : Fin d, a k.val z = 0 := eventually_all.mpr hz
    apply (resolved_product hv hg hH hn d).congr
    filter_upwards [continuousAt_fst.eventually hz'] with z hh
    have he : series d a z = 0 := Finset.sum_eq_zero (fun k hk => by
      rw [hh ⟨k,Finset.mem_range.mp hk⟩,mul_zero])
    simp only [expand,he,zero_add,mul_assoc]
  obtain ⟨S⟩ := ha.scale hl hi
  let A := Passage.ramify (continuousAt_fst.tendsto.comp hv) S.pos
  let B := Passage.product hv A
  let H' z := H (B.π z)
  let g' t := g (powers S.q t)
  have hr := weighted_resolves (e := S.e) hd hvert S.regular (S.vanishes _ hc) S.low B.tends
    (hg.ramified S.pos.ne') (B.pull hH) (by simpa [B.center] using hn)
    (fun h => (S.nonzero h).elim)
  change Resolved (n+1) U B.seq (0,0) (fun z => g' z.1 * weighted d S.e S.b H' z) at hr
  apply B.resolve
  apply hr.congr
  have he : ∀ᶠ z : Space n in 𝓝 0, ∀ k : Fin d,
      a k.val (powers S.q z) = mon S.e z^(d-k.val)*S.b k.val z :=
    eventually_all.mpr fun k => S.eqn k.val k.isLt
  filter_upwards [continuousAt_fst.eventually he] with z hz
  change g' z.1 * weighted d S.e S.b H' z = g' z.1 * expand d a H (powers S.q z.1,z.2)
  unfold weighted expand series
  congr 2
  exact Finset.sum_congr rfl (fun k hk => congrArg (z.2^k * ·) (hz ⟨k,Finset.mem_range.mp hk⟩).symm)

theorem centered_resolves (hbase : Resolution n) (hd : 0 < d) (hvert : ∀ k < d, Vertical n k)
    {x : Space n} {t : ℂ} {f : Cyl n → ℂ} (c : Centered f x t d) (hv : Tendsto v U (𝓝 (x,t)))
    (hg : Regular g x) (hn : ¬ Null g x) :
    Resolved (n+1) U v (x,t) (fun z => g z.1 * f z) := by
  let A := Passage.shifted hv c.mid_reg c.mid_value
  obtain ⟨B,hB,hc⟩ := hbase.prepare (continuousAt_fst.tendsto.comp A.tends) hg hn c.coeff_reg
  let C := Passage.product A.tends B
  let a k z := c.coeff k (B.π z)
  have hl : ∀ k < d, a k 0 = 0 := by
    intro k hk
    simpa [a,B.center] using c.lower k hk
  have hcen : Null (a (d-1)) 0 := B.continuous.eventually c.centered
  have hr := prepared_resolves hd hvert hc hl hcen C.tends hB (C.pull c.tail_reg)
    (by simpa [C.center] using c.leading)
  apply A.resolve
  apply C.resolve
  apply hr.congr
  filter_upwards [C.continuous.eventually c.expansion] with z hz
  exact congrArg (g (B.π z.1) * ·) hz.symm

end Ready

/-!
## Resolution of implicit algebraic germs in arbitrary dimension
-/

section Induction

theorem vertical_induction {n : ℕ} (hbase : Resolution n) (d : ℕ) : Vertical n d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro I U v x b hv g f hg hn hf hd
    by_cases hl : ∃ k < d, jet k f (x,b) ≠ 0
    · obtain ⟨k,hk,he⟩ := hl
      exact ih k hk I U v x b hv g f hg hn hf he
    push Not at hl
    by_cases hz : d = 0
    · subst d
      obtain ⟨A,hA⟩ := hbase I U (fun i => (v i).1) x (continuousAt_fst.tendsto.comp hv) g hg hn
      let B := Passage.product hv A
      apply B.resolve
      have hr := resolved_product B.tends hA (B.pull hf) (by simpa [B.center,jet] using hd) 0
      simp only [pow_zero,mul_one] at hr
      exact hr
    obtain ⟨c⟩ := hf.center (Nat.pos_of_ne_zero hz) hl hd
    exact centered_resolves hbase (Nat.pos_of_ne_zero hz) ih c hv hg hn

/-- A convergent ultrafilter lifts through a locally dominant regular map on which
the input has the form of a coordinate monomial times a regular unit. -/
theorem resolution (n : ℕ) : Resolution n := by
  induction n with
  | succ n ih => exact resolution_of_vertical (vertical_induction ih)
  | zero =>
    intro I U v x hv f hf hn
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    have he : f 0 ≠ 0 := fun h => hn (.of_forall fun t => by rw [Subsingleton.elim t 0,h])
    exact ⟨Passage.identity hv,Normal.unit hf he⟩

end Induction

end
end SharpPeriods.Alteration
