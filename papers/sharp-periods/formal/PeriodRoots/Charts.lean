module

public import PeriodRoots.Families
public import PeriodRoots.Split
public import PeriodRoots.Conjugation

@[expose] public section

/-!
# Polynomial parametrizations of all real arrangements with simple roots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal SharpPeriods.AlgebraicChart

variable {r q d : ℕ}

abbrev dim (q r : ℕ) := q+(r+r)

def scales (x : RealSpace (dim q r)) (i : Fin q) := x (i.castAdd (r+r))

def gains (x : RealSpace (dim q r)) (i : Fin q) : ℂ := scales x i

def raw (x : RealSpace (dim q r)) (i : Fin r) : ℂ :=
  ⟨x ((i.castAdd r).natAdd q), x ((i.natAdd r).natAdd q)⟩

def roots (τ : Fin r → Fin r) (x : RealSpace (dim q r)) (i : Fin r) :=
  (raw x i + star (raw x (τ i))) / 2

def pack (c : Fin q → ℝ) (z : Space r) : RealSpace (dim q r) :=
  Fin.append c (Fin.append (fun i => (z i).re) (fun i => (z i).im))

theorem pack_scales (c : Fin q → ℝ) (z : Space r) : scales (pack c z) = c := by
  funext i
  simp [scales,pack]

theorem pack_raw (c : Fin q → ℝ) (z : Space r) : raw (pack c z) = z := by
  funext i
  simp only [raw,pack,Fin.append_right,Fin.append_left]

theorem pack_roots {τ : Fin r → Fin r} (c : Fin q → ℝ) {z : Space r} (hz : Conjugates τ z) :
    roots τ (pack c z) = z := by
  funext i
  simp only [roots,pack_raw,hz i,star_star]
  ring

theorem roots_matching {τ : Fin r → Fin r} (h : Function.Involutive τ) (x : RealSpace (dim q r)) :
    Conjugates τ (roots τ x) := by
  intro i
  unfold roots
  rw [h]
  simp [add_comm]

theorem gains_poly (i : Fin q) : PolyOnReal (fun x : RealSpace (dim q r) => gains x i) 1 :=
  PolyOnReal.coord _

theorem roots_poly (τ : Fin r → Fin r) (i : Fin r) :
    PolyOnReal (fun x : RealSpace (dim q r) => roots τ x i) 1 :=
  poly_div (poly_add (PolyOnReal.pair _ _) (poly_star (PolyOnReal.pair _ _))) _

abbrev Mask (q d : ℕ) := {τ : Fin (q*d) → Fin (q*d) // Involution (side q d) τ}

noncomputable instance maskType (q d : ℕ) : Fintype (Mask q d) := Fintype.ofFinite _

abbrev InputSpace (q d : ℕ) := RealSpace (dim q (q*d))

namespace Mask

variable (M : Mask q d) (x : InputSpace q d)

def list := roots M.val x

def label := labels (side q d) (M.list x) (gains x)

def values : Connection.Coeffs 1 d q := Connection.coefficients d (fun a => rp 1 (M.label x a))

theorem label_degree (i : Fin q) : (M.label x i).totalDegree ≤ d := by
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact (factors_degree _ _).trans (block_count i).le

theorem represents : Represents (side q d) (M.values x) (M.list x) (gains x) := by
  intro i
  have hd (a) : (rp 1 (M.label x a)).totalDegree ≤ d :=
    (SharpLN.Ordinary.coeffs_degree ..).trans (M.label_degree x a)
  rw [values,Connection.poly_rep _ hd i]
  exact conjugate_recover _ (M.property.real (roots_matching M.property.1 x) (scales x) i)

end Mask

theorem cover {s : Connection.Coeffs 1 d q} (hs : good s) (hl : ∀ a, lead s a ≠ 0) :
    ∃ (M : Mask q d) (x : InputSpace q d), M.values x = s := by
  obtain ⟨z,hz⟩ := split_labels s hl
  have hc (a) : (lead s a : ℂ) ≠ 0 := by exact_mod_cast hl a
  obtain ⟨τ,ht,he⟩ := hz.matching (hz.distinct hs) hc
  let M : Mask q d := ⟨τ,ht⟩
  let x := pack (lead s) z
  have hv : gains x = fun i => (lead s i : ℂ) := by funext i; rw [gains,pack_scales]
  have hu : M.list x = z := pack_roots _ he
  refine ⟨M,x,funext fun i => funext fun a => ?_⟩
  have h := M.represents x i
  rw [hu,hv,← hz] at h
  have hg := congrArg (fun p : CP 1 => (p.coeff a.val).re) h
  simpa [up,coeff_map,Connection.coeff_poly] using hg

end SharpPeriods.Roots
