module
public import PuiseuxCoefficients
public import PuiseuxPolynomial

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x w g B : X → ℝ} {v b : ℝ} {k : ℕ}

theorem Kernel.state_pow (k : ℕ) : Kernel l x w v (fun z => w z ^ k) (fun u => u ^ k) :=
  ⟨1,one_pos,fun p => p.2 ^ k,analyticAt_snd.fun_pow k,fun _ => rfl,.of_forall fun _ => rfl⟩

theorem Kernel.sum {I : Type} {a : I → X → ℝ} {f : I → ℝ → ℝ}
    (h : ∀ i, Kernel l x w v (a i) (f i)) (hx : Tendsto x l (𝓝[>] 0)) (s : Finset I) :
    Kernel l x w v (fun z => ∑ i ∈ s, a i z) (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Kernel.const (l := l) (x := x) (w := w) (v := v) 0)
  | insert i s hi ih => simpa [hi] using (h i).add ih hx

/-- Common extraction gives the limiting polynomial. The weak-order
alternative forces simultaneous survival of its two highest terms. -/
theorem rescaled_order {s : ℚ} {c : Fin k → ℝ → ℝ} (hx : Tendsto x l (𝓝[>] 0))
    (hk : 0 < k) (hv : v ≠ 0) (hc : ∀ i, Germ (c i)) (hB : Kernel l x w v B (fun _ => b)) (hb : b ≠ 0)
    (he : ∀ᶠ z in l, g z = (∑ i, c i (x z)*w z^i.val) + H s (x z)*w z^k*B z) :
    ∃ t j, HasOrder l x w v g t j ∧ (j < k ∨
      (j = k ∧ t = s ∧ ∃ (i : Fin k) (u : ℝ), i.val+1 = k ∧ u ≠ 0 ∧
        Conv (fun x => c i x / H t x) u)) := by
  obtain ⟨t,a,ht,hu,ha⟩ := extract hc s
  let b' := if t = s then b else 0
  have hp : Kernel l x w v (fun z => H s (x z)/H t (x z)*B z) (fun _ => b') := by
    rcases ht.eq_or_lt with e | e
    · have hi : (fun _ : ℝ => b') = (fun _ => b) := by simp [b',e]
      rw [hi]
      apply hB.congr
      filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
      rw [e,div_self (H_ne hz s),one_mul]
    have h := (((Conv.power (sub_pos.mpr e)).kernel hx).mul hB hx)
    have hi : b' = 0*b := by simp [b',e.ne]
    rw [hi]
    apply h.congr
    filter_upwards [hx.eventually self_mem_nhdsWithin] with z hz
    rw [H_sub hz]
  have h₁ (i : Fin k) : Kernel l x w v
      (fun z => c i (x z) / H t (x z) * w z ^ i.val) (fun z => a i * z ^ i.val) :=
    ((ha i).kernel hx).mul (Kernel.state_pow i.val) hx
  have hK : Kernel l x w v (fun z => g z/H t (x z)) (Descent.poly a b') := by
    apply ((Kernel.sum h₁ hx Finset.univ).add ((Kernel.state_pow k).mul hp hx) hx).congr
    filter_upwards [he] with z hz
    rw [hz,add_div,Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  obtain ⟨r,hr,F,hF,hv',he⟩ := hK
  have hm : a ≠ 0 ∨ b' ≠ 0 := hu.imp_right (fun e => by simpa [b',e] using hb)
  obtain ⟨j,hj,hh⟩ := polynomial_order hk hv hm hv'
  refine ⟨t,j,⟨r,hr,F,hF,hj,?_⟩,?_⟩
  · filter_upwards [he,hx.eventually self_mem_nhdsWithin] with z hz hpos
    rw [mul_comm]
    exact (div_eq_iff (H_ne hpos _)).mp hz
  rcases hh with hh | ⟨hh,hb',i,hi,ha'⟩
  · exact .inl hh
  have hs : t = s := by by_contra hn; exact hb' (ite_eq_right hn)
  exact .inr ⟨hh,hs,i,a i,hi,ha',ha i⟩

end Speissegger.Puiseux
