module
public import PuiseuxExpand

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Filter X} {x y a : X → ℝ} {v : ℝ} {s : ℚ} {k : ℕ}

theorem Germ.div_power {b : ℝ → ℝ} (h : Germ b) (γ : ℚ) :
    Germ (fun t => b t / H γ t) := by
  apply (h.mul (Germ.power (-γ))).congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [H_neg ht,div_eq_mul_inv]

namespace Expansion

variable (D : Expansion l x y v a s k)

/-- Both drift terms are included before taking horizontal orders. -/
def coeff (i : Fin k) (t : ℝ) :=
  D.c i t / H D.γ t - (if i.val = 0 then euler D.b t / H D.γ t else 0) -
    (if i.val = 1 then (D.γ:ℝ) else 0)

theorem coeff_germ (i : Fin k) : Germ (D.coeff i) := by
  have h : Germ (fun t => if i.val = 0 then euler D.b t / H D.γ t else 0) := by
    by_cases hi : i.val = 0
    · simpa [hi] using D.center.euler.germ.div_power D.γ
    simpa [hi] using Germ.const 0
  exact (((D.lower i).div_power D.γ).sub h).sub (Germ.const _)

theorem collect (hk : 2 ≤ k) (t u : ℝ) :
    (∑ i, D.coeff i t * u^i.val) = (∑ i, D.c i t * u^i.val) / H D.γ t -
      euler D.b t / H D.γ t - (D.γ:ℝ) * u := by
  have he (n : ℕ) (hn : n < k) (c : ℝ) :
      (∑ i : Fin k, (if i.val = n then c else 0) * u^i.val) = c*u^n := by
    rw [Finset.sum_eq_single (⟨n,hn⟩ : Fin k)]
    · simp
    · intro i _ h
      rw [ite_eq_right (show i.val ≠ n from fun he => h (Fin.ext he)),zero_mul]
    · simp
  simp only [coeff,sub_mul,Finset.sum_sub_distrib,he 0 (by omega),he 1 (by omega),
    pow_zero,mul_one,pow_one,Finset.sum_div,div_mul_eq_mul_div]

theorem transformed (hk : 2 ≤ k) (hx : Tendsto x l (𝓝[>] 0)) :
    ∀ᶠ z in l, drift x y a D.b D.γ z =
      (∑ i, D.coeff i (x z)*(affine x y D.b D.γ z)^i.val) +
      H (s + D.γ*k - D.γ) (x z) * (affine x y D.b D.γ z)^k * D.tail z := by
  filter_upwards [D.identity,hx.eventually self_mem_nhdsWithin] with z h hz
  rw [drift,h,D.collect hk,H_sub hz]
  ring

end Expansion

end Speissegger.Puiseux
