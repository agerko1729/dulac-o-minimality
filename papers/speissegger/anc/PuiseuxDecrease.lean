module
public import PuiseuxCorrect
public import PuiseuxRescale

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

/-- The extra bit handles a double root retained under a change of clock state. -/
def rank (s : ℚ) (k : ℕ) : ℕ := 2*k + if s < 0 then 1 else 0

variable {X : Type} {l : Filter X} {x y a : X → ℝ} {v : ℝ} {s : ℚ} {k : ℕ}

namespace Expansion

variable (D : Expansion l x y v a s k)

theorem denominator (hx : Tendsto x l (𝓝[>] 0)) (hk : 0 < k) :
    ∃ t j, HasOrder l x (affine x y D.b D.γ) D.u a t j ∧ j < k := by
  obtain ⟨t,j,hj,hs⟩ := rescaled_order hx hk D.nz D.lower D.kernel D.unit D.identity
  refine ⟨t,j,hj,?_⟩
  rcases hs with hs | ⟨_,_,i,u,hi,hu,hc⟩
  · exact hs
  rw [D.depressed i hi] at hc
  exact ((hc.constant_divisor hu).1 rfl).elim

/-- If the order is retained, it is two and the old outside exponent
is negative. The new outside exponent is zero. -/
theorem motion (hx : Tendsto x l (𝓝[>] 0)) (hk : 2 ≤ k) :
    ∃ t j, HasOrder l x (affine x y D.b D.γ) D.u (drift x y a D.b D.γ) t j ∧
      (j < k ∨ (j = k ∧ k = 2 ∧ s = -D.γ ∧ t = 0)) := by
  obtain ⟨t,j,hj,hs⟩ := rescaled_order hx (by omega) D.nz D.coeff_germ D.kernel D.unit
    (D.transformed hk hx)
  refine ⟨t,j,hj,?_⟩
  rcases hs with hs | ⟨he,ht,i,u,hi,hu,hc⟩
  · exact .inl hs
  have hp := D.depressed i hi
  have hi₀ : i.val ≠ 0 := by omega
  let d := if i.val = 1 then (D.γ:ℝ) else 0
  have h : Conv (fun x => -d / H t x) u := by simpa [coeff,hp,hi₀,d] using hc
  obtain ⟨hn,hz⟩ := h.constant_divisor hu
  have hi₁ : i.val = 1 := by by_contra hc; exact hn (by simp [d,hc])
  have hk₂ : k = 2 := by omega
  have hs : s = -D.γ := by
    simp only [hk₂,Nat.cast_ofNat] at ht
    linarith
  exact .inr ⟨he,hk₂,hs,hz⟩

theorem decrease (hx : Tendsto x l (𝓝[>] 0)) (hk : 2 ≤ k) :
    ∃ t j, HasOrder l x (affine x y D.b D.γ) D.u (drift x y a D.b D.γ) t j ∧
      rank t j < rank s k := by
  obtain ⟨t,j,hj,hs⟩ := D.motion hx hk
  refine ⟨t,j,hj,?_⟩
  unfold rank
  rcases hs with hs | ⟨he,_,hn,hz⟩
  · split_ifs <;> omega
  have hp : s < 0 := hn.trans_lt (neg_neg_of_pos D.pos)
  simp [he,hp,hz]

end Expansion

end Speissegger.Puiseux
