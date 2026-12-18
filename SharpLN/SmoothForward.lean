module

public import SharpLN.SmoothGerms
public import SharpLN.SmoothBlocks
public import SharpLN.SmoothGraphArc
import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

/-!
# First derivatives on a semialgebraic arc

The graph decomposes into smooth patches. A tangent with
unit parameter speed yields a derivative. Such tangents
exist on a full one-sided interval whenever the graph
covers all parameters on that interval.
-/

namespace SharpLN.SmoothSA

open Set Filter Function Ordinary
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {σ : Type} {m D n : ℕ}

theorem Patch.plane_sa (S : Patch m D) {x v : (σ → ℝ) → Space m} (hx : Exprs x) (hv : Exprs v) :
    SA (fun y => v y ∈ S.plane (x y)) := by
  have h (i : Fin S.r) : Expr (fun y => ∑ j, MvPolynomial.eval (x y)
      (MvPolynomial.pderiv j (S.polys i)) * v y j) :=
    Expr.sum fun j => (Expr.subst _ hx).mul (hv j)
  refine (SA.all fun i => (h i).eq (Expr.const 0)).congr fun y => ?_
  change _ ↔ fderiv ℝ (equations S.polys) (x y) (v y) = 0
  simp only [funext_iff,deriv_equations,gradient_apply,Pi.zero_apply]

variable (c : Fin n → Patch m D) (i : Fin m)

def Forward (t : ℝ) (v : Space m) : Prop :=
  v i = 1 ∧ ∃ j, ∃ x ∈ (c j).source, x i = t ∧ v ∈ (c j).plane x

theorem forward_sa [Fintype σ] (h : QE) {t : (σ → ℝ) → ℝ} {v : (σ → ℝ) → Space m}
    (ht : Expr t) (hv : Exprs v) : SA (fun y => Forward c i (t y) (v y)) := by
  refine ((hv i).eq (Expr.const 1)).and (SA.some fun j => ?_)
  apply h.ex
  have hs : SA (· ∈ (c j).source) := ⟨D,(c j).cost⟩
  exact (hs.subst exprs_right).and (((exprs_right i).eq (ht.comp exprs_left)).and
    ((c j).plane_sa exprs_right (hv.comp exprs_left)))

theorem forward_filter (h : QE) {U : Space m → Prop} (hU : SA U) :
    SA (fun t : Space 1 => ∃ v, Forward c i (t 0) v ∧ U v) := by
  apply h.ex
  exact (forward_sa c i h (exprs_left 0) exprs_right).and (hU.subst exprs_right)

theorem forward_exists (h : QE)
    (ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ j, ∃ x ∈ (c j).source, x i = t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ v, Forward c i t v := by
  have hg : SA (fun t : Space 1 => ∃ v, Forward c i (t 0) v) := by
    simpa using forward_filter c i h (SA.const True)
  apply hg.right_germ
  by_contra hf
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬∃ v, Forward c i t v := not_frequently.mp hf
  obtain ⟨b,hb,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hn.and ht)
  let U (j : Fin n) := {t | t ∈ Ioo 0 b ∧ ∃ x ∈ (c j).source, x i = t}
  have hU (j : Fin n) : (U j).Countable := by
    apply (c j).countable_parameters i isOpen_Ioo
    exact fun x hx hi v hv he => (h' hi).1 ⟨v,he,j,x,hx,rfl,hv⟩
  have hu : Ioo 0 b ⊆ ⋃ j, U j := by
    intro t htb
    obtain ⟨j,hj⟩ := (h' htb).2
    exact mem_iUnion_of_mem j ⟨htb,hj⟩
  have hh := (countable_iUnion hU).mono hu
  obtain ⟨x,hx,hx'⟩ := (hh.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
  exact hx hx'

theorem forward_derivative {f : ℝ → Space m} (hf : ∀ j, ∀ x ∈ (c j).source, f (x i) = x)
    {t : ℝ} {v : Space m} (hv : Forward c i t v) : HasDerivAt f v t := by
  obtain ⟨hv,j,x,hx,rfl,hx'⟩ := hv
  exact (c j).graph_derivative i (hf j) hx hx' hv

end
end SharpLN.SmoothSA
