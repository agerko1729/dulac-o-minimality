module

public import PeriodCycles.Jet
public import PeriodCycles.Forms
public import PeriodCycles.Partial

@[expose] public section

/-!
# Polynomial evaluation of a pullback density

For each real component the whole density is one polynomial
in the Jacobian and form coefficients. Individual terms need
not be integrated separately.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes Boxes

variable {k n m u D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rowIndex (n m : ℕ) : (Fin n → Fin m) ≃ Fin (m^n) :=
  Fintype.equivFinOfCardEq (by simp)

def coefficients (ω : RealSpace (k+m) → Form n m E) (L : E →L[ℝ] ℝ)
    (z : RealSpace (k+m)) : RealSpace (m^n) :=
  fun i => L (ω z (frame m ∘ (rowIndex n m).symm i))

def contraction (a : Jet.Code n m) (c : RealSpace (m^n)) :=
  (multiplicity n)⁻¹ * ∑ I : Fin n → Fin m,
    (Matrix.of (fun i j => Jet.entry a i (I j))).det * c (rowIndex n m I)

theorem contraction_eq (ω : RealSpace (k+m) → Form n m E) (L : E →L[ℝ] ℝ)
    (g : RealSpace n → RealSpace m) (t : RealSpace k) (x : RealSpace n) :
    contraction (Jet.encode (fderiv ℝ g x)) (coefficients ω L (Fin.append t (g x))) =
      L (density g (fun y => ω (Fin.append t y)) x) := by
  rw [density_eq]
  simp only [contraction,Jet.entry_encode,coefficients,Equiv.symm_apply_apply,map_smul,map_sum,
    smul_eq_mul,minor_eq]

namespace Tests

theorem scale {f : RealSpace u → ℝ} (h : Rep f D) (a : ℝ) : Rep (fun x => a*f x) D := by
  simpa only [zero_add] using (Rep.const a 0).mul h

theorem determinant {A : RealSpace u → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, Rep (fun z => A z i j) D) : Rep (fun z => (A z).det) (n*D) := by
  have hi (σ : Equiv.Perm (Fin n)) : Rep (fun z => ∏ i, A z (σ i) i) (n*D) := by
    simpa only [Fintype.card_fin] using Rep.prod (fun i => h (σ i) i)
  simpa only [Matrix.det_apply'] using Rep.sum (fun σ => scale (hi σ) (Equiv.Perm.sign σ : ℤ))

theorem contraction {a : RealSpace u → Jet.Code n m} {c : RealSpace u → RealSpace (m^n)}
    (ha : Copy a) (hc : Copy c) : Rep (fun z => Cycles.contraction (a z) (c z)) (n+1) := by
  unfold Cycles.contraction
  apply scale
  apply Rep.sum
  intro I
  have he : Rep (fun z => (Matrix.of (fun i j => Jet.entry (a z) i (I j))).det) (n*1) :=
    determinant (fun i j => Rep.coordinate ha (finProdFinEquiv (i,I j)))
  rw [mul_one] at he
  exact he.mul (Rep.coordinate hc _)

theorem equation {f g : RealSpace u → ℝ} (hf : Rep f D) (hg : Rep g D) (hd : 1 ≤ D) :
    Signs {x | f x = g x} (2*D) := by
  simpa only [forall_const] using equations (fun _ : Unit => hf) (fun _ => hg) hd

end Tests


end SharpPeriods.Cycles
