module

public import PeriodCyclic.Dimension

@[expose] public section

/-!
# Smooth local sections of the projective quotient
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Projective space in Hermitian coordinates
-/

section Project

open SharpLN.LN
open scoped ComplexConjugate

variable {n : ℕ}

abbrev size (n : ℕ) := (n+2)*(n+2)
abbrev ambient (n : ℕ) := size n + size n
abbrev Ambient (n : ℕ) := RealSpace (ambient n)

def col (j : Fin (n+2)) : Ambient n →L[ℝ] Point n :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (finProdFinEquiv (j,i))).comp (Sphere.decode _)

def mass (u : Point n) := ∑ i, u i * conj (u i)

def ratio (u : Point n) (j : Fin (n+2)) := conj (u j) / mass u

/-- The rank-one orthogonal projector onto the line spanned by u. -/
def project (u : Point n) : Ambient n :=
  Sphere.write fun k => let a := finProdFinEquiv.symm k; ratio u a.1 * u a.2

theorem col_project (j : Fin (n+2)) (u : Point n) : col j (project u) = ratio u j • u := by
  funext i
  change Sphere.read (project u) (finProdFinEquiv (j,i)) = _
  simp only [project,Sphere.read_write,Equiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul]

theorem mass_ne_zero {u : Point n} (hu : u ≠ 0) : mass u ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hp : 0 < ∑ i, Complex.normSq (u i) := Finset.sum_pos'
    (fun i _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
  simp only [mass,Complex.mul_conj,← Complex.ofReal_sum]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

theorem ratio_ne_zero {u : Point n} {j : Fin (n+2)} (hu : u j ≠ 0) : ratio u j ≠ 0 := by
  have hn : u ≠ 0 := fun h => hu (congrFun h j)
  exact div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hu) (mass_ne_zero hn)

theorem mass_smul (c : ℂ) (u : Point n) : mass (c • u) = c * conj c * mass u := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem ratio_smul (c : ℂ) (hc : c ≠ 0) (u : Point n) (j : Fin (n+2)) :
    ratio (c • u) j * c = ratio u j := by
  have hi := (map_ne_zero (starRingEnd ℂ)).mpr hc
  simp only [ratio,Pi.smul_apply,smul_eq_mul,map_mul,mass_smul]
  rw [div_mul_eq_mul_div,show conj c * conj (u j) * c = (c * conj c) * conj (u j) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hc hi)]

theorem project_smul (c : ℂ) (hc : c ≠ 0) (u : Point n) : project (c • u) = project u := by
  unfold project
  congr 1
  funext a
  simp only [Pi.smul_apply,smul_eq_mul,← mul_assoc,ratio_smul c hc]

theorem project_eq_iff {u v : Point n} (hu : u ≠ 0) :
    project u = project v ↔ ∃ c : ℂ, c ≠ 0 ∧ u = c • v := by
  refine ⟨fun h => ?_,fun ⟨c,hc,he⟩ => he ▸ project_smul c hc v⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  have he := congrArg (col j) h
  rw [col_project,col_project] at he
  have hr := ratio_ne_zero hj
  have hv : ratio v j ≠ 0 := by
    intro h'
    rw [h',zero_smul] at he
    exact smul_ne_zero hr hu he
  refine ⟨(ratio u j)⁻¹ * ratio v j,mul_ne_zero (inv_ne_zero hr) hv,?_⟩
  rw [mul_smul,← he,inv_smul_smul₀ hr]

def normal (j : Fin (n+2)) (x : Ambient n) := (col j x j)⁻¹ • col j x

theorem normal_coord {j : Fin (n+2)} {x : Ambient n} (hj : col j x j ≠ 0) : normal j x j = 1 :=
  inv_mul_cancel₀ hj

theorem normal_project (u : Point n) {j : Fin (n+2)} (hu : u j ≠ 0) :
    normal j (project u) = (u j)⁻¹ • u := by
  simp only [normal,col_project,Pi.smul_apply,smul_eq_mul,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ (ratio_ne_zero hu),mul_one]

end Project

/-!
## Smooth local sections of the projective quotient
-/

section Smooth

open SharpLN.LN
open scoped ComplexConjugate

variable {m n d : ℕ}

def encode (m : ℕ) : Vec m →L[ℝ] Sphere.Space m := LinearMap.toContinuousLinearMap {
  toFun := Sphere.write
  map_add' := fun x y => by funext i; induction i using Fin.addCases <;> simp [Sphere.write,-Fin.natAdd_eq_addNat]
  map_smul' := fun c x => by funext i; induction i using Fin.addCases <;> simp [Sphere.write,-Fin.natAdd_eq_addNat]
}

theorem smooth_re_coord (i : Fin m) : ContDiff ℝ ⊤ (fun x : Vec m => x i) := (smooth_coord i).restrict_scalars ℝ

theorem smooth_mass : ContDiff ℝ ⊤ (mass (n := n)) :=
  ContDiff.sum fun i _ => (smooth_re_coord i).mul (Complex.conjCLE.contDiff.comp (smooth_re_coord i))

theorem smooth_ratio {u : Point n} (hu : u ≠ 0) (j : Fin (n+2)) : ContDiffAt ℝ ⊤ (fun y => ratio y j) u := by
  simp only [ratio,div_eq_mul_inv]
  exact (Complex.conjCLE.contDiff.comp (smooth_re_coord j)).contDiffAt.mul
    (smooth_mass.contDiffAt.inv (mass_ne_zero hu))

theorem smooth_project {u : Point n} (hu : u ≠ 0) : ContDiffAt ℝ ⊤ project u := by
  let f : Point n → Vec (size n) := fun y k =>
    let a := finProdFinEquiv.symm k; ratio y a.1 * y a.2
  have hf : ContDiffAt ℝ ⊤ f u := contDiffAt_pi.mpr fun k =>
    (smooth_ratio hu _).mul (smooth_re_coord _).contDiffAt
  exact (encode _).contDiff.contDiffAt.comp u hf

theorem smooth_normal {j : Fin (n+2)} {x : Ambient n} (hj : col j x j ≠ 0) :
    ContDiffAt ℝ ⊤ (normal j) x :=
  (((smooth_re_coord j).comp (col j).contDiff).contDiffAt.inv hj).smul (col j).contDiff.contDiffAt

namespace Fiber

variable (F : Fiber n d)

/-- All complex projective points of the homogeneous equation. -/
def locus := project '' (F.cone \ {0})

theorem project_mem {u : Point n} (hu : u ∈ F.cone) (hn : u ≠ 0) : project u ∈ F.locus :=
  ⟨u,⟨hu,hn⟩,rfl⟩

theorem col_mem {x : Ambient n} (hx : x ∈ F.locus) (j : Fin (n+2)) : col j x ∈ F.cone := by
  obtain ⟨u,⟨hu,_⟩,rfl⟩ := hx
  rw [col_project]
  exact F.cone_smul hu _

theorem normal_mem {x : Ambient n} (hx : x ∈ F.locus) (j : Fin (n+2)) : normal j x ∈ F.cone :=
  F.cone_smul (F.col_mem hx j) _

theorem pivot {x : Ambient n} (hx : x ∈ F.locus) : ∃ j, col j x j ≠ 0 := by
  obtain ⟨u,⟨_,hu⟩,rfl⟩ := hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show u ≠ 0 from hu)
  refine ⟨j,?_⟩
  rw [col_project]
  exact mul_ne_zero (ratio_ne_zero hj) hj

theorem project_normal {x : Ambient n} (hx : x ∈ F.locus) {j : Fin (n+2)} (hj : col j x j ≠ 0) :
    project (normal j x) = x := by
  obtain ⟨u,_,rfl⟩ := hx
  rw [col_project] at hj
  have hi : u j ≠ 0 := right_ne_zero_of_mul hj
  rw [normal_project u hi,project_smul _ (inv_ne_zero hi)]

theorem compact_locus : IsCompact F.locus := by
  let S := Metric.sphere (0 : Point n) 1
  have hS {u : Point n} (hu : u ∈ S) : u ≠ 0 := by intro h; simp [S,h] at hu
  have hc : IsClosed F.cone := isClosed_eq F.smooth_eqn.continuous continuous_const
  have he : F.locus = project '' (S ∩ F.cone) := by
    ext x
    constructor
    · rintro ⟨u,⟨hu,hn⟩,rfl⟩
      let a := (‖u‖ : ℂ)⁻¹
      have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
      refine ⟨a • u,⟨?_,F.cone_smul hu _⟩,project_smul _ ha u⟩
      rw [Metric.mem_sphere,dist_zero_right,norm_smul]
      simp [a,norm_ne_zero_iff.mpr (show u ≠ 0 from hn)]
    · rintro ⟨u,⟨hu,hf⟩,rfl⟩
      exact F.project_mem hf (hS hu)
  rw [he]
  exact ((isCompact_sphere 0 1).inter_right hc).image_of_continuousOn
    (fun _ hx => (smooth_project (hS hx.1)).continuousAt.continuousWithinAt)

end Fiber

end Smooth

end
end SharpPeriods.Cyclic
