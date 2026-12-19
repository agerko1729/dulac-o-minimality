module

public import PeriodCyclic.Form

@[expose] public section

/-!
# Properness and the Jacobian criterion on every affine chart
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The complex projective family over a principal Zariski open set
-/

section Alg

open SharpLN.LN Boxes MvPolynomial

variable {k m n d : ℕ}

def complexAt (t : Vec k) : RPoly k →+* ℂ := eval₂Hom Complex.ofRealHom t

theorem complexAt_real (t : RealSpace k) : complexAt (embed t) = Complex.ofRealHom.comp (eval t) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [complexAt]
  · intro i; simp [complexAt,embed]

def specialize (t : Vec k) (u : Vec m) : P m (RPoly k) →+* ℂ := eval₂Hom (complexAt t) u

theorem spec_X (t : Vec k) (u : Vec m) (i : Fin m) : specialize t u (X i) = u i := eval₂_X ..

def bend (p : Fam k n) : P (n+2) (RPoly k) := eval₂ C (fun i => X i.succ^2) p

theorem bend_hom {p : Fam k n} (hp : p.IsHomogeneous d) : (bend p).IsHomogeneous (2*d) :=
  hp.eval₂ C _ (isHomogeneous_C _) (fun i => isHomogeneous_X_pow i.succ 2)

theorem bend_spec (p : Fam k n) (t : Vec k) (u : Point n) :
    specialize t u (bend p) = eval (squares u) (map (complexAt t) p) := by
  rw [eval_map]
  change eval₂ _ _ (eval₂ C _ p) = _
  rw [← eval₂_assoc]
  simp only [eval₂_pow,eval₂_X]
  rfl

theorem smooth_specialize (p : P m (RPoly k)) :
    ContDiff ℂ ⊤ (fun z : Vec k × Vec m => specialize z.1 z.2 p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change ContDiff ℂ ⊤ (fun z : Vec k × Vec m => eval₂ _ _ (C c))
    simp only [eval₂_C]
    change ContDiff ℂ ⊤ (fun z : Vec k × Vec m => eval₂ Complex.ofRealHom z.1 c)
    simp only [eval₂_eq_eval_map]
    exact (smooth_poly _).comp contDiff_fst
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,spec_X]; exact hp.mul ((smooth_coord i).comp contDiff_snd)

namespace Data

variable (S : Data k n d)

def complexFiber (t : Vec k) : Fiber n d :=
  ⟨map (complexAt t) S.num,map (complexAt t) S.den,S.small.map _,S.large.map _⟩

theorem complexFiber_real (t : RealSpace k) : S.complexFiber (embed t) = S.fiber t := by
  simp only [complexFiber,complexAt_real,fiber]

def principal := {t : Vec k | complexAt t S.discriminant ≠ 0}

theorem clean_iff (t : Vec k) : (S.complexFiber t).clean ↔ t ∈ S.principal := by
  simp only [Fiber.clean,complexFiber,disc_map,principal,mem_ofPred_eq,discriminant]

theorem into_principal {t : RealSpace k} (ht : t ∈ S.good) : embed t ∈ S.principal := by
  rw [← clean_iff,complexFiber_real]
  exact S.clean ht

def equation := bend S.den - X 0 ^ (2*pole n d)

theorem homogeneous : S.equation.IsHomogeneous (2*pole n d) :=
  (bend_hom S.large).sub (isHomogeneous_X_pow _ _)

theorem equation_spec (t : Vec k) (u : Point n) :
    specialize t u S.equation = (S.complexFiber t).eqn u := by
  simp only [equation,map_sub,bend_spec,map_pow,spec_X,complexFiber,Fiber.eqn]

def edgePoly (j : Fin (n+1)) := 2 * X j.succ * bend (pderiv j S.den)

def factorPoly : P (n+2) (RPoly k) :=
  2^n * bend S.num * (∏ i : Fin (n+1), X i.succ ^ 2) * (↑(2*pole n d) : P (n+2) (RPoly k)) * X 0 ^ (pole n d-1)

theorem edge_spec (t : Vec k) (u : Point n) (j : Fin (n+1)) :
    specialize t u (S.edgePoly j) = (S.complexFiber t).edge u j := by
  simp only [edgePoly,map_mul,map_ofNat,spec_X,bend_spec,complexFiber,Fiber.edge,pderiv_map]

theorem factor_spec (t : Vec k) (u : Point n) :
    specialize t u S.factorPoly = (S.complexFiber t).factor u := by
  simp only [factorPoly,map_mul,map_ofNat,map_pow,map_natCast,map_prod,spec_X,bend_spec,
    complexFiber,Fiber.factor,Fiber.weight,squares]

/-- Each rational expression works on a principal open part of the
total space, including the locus Z = 0. -/
theorem regular_form (t : Vec k) {u : Point n} (hu : u ∈ (S.complexFiber t).cone)
    {j : Fin (n+1)} (hj : specialize t u (S.edgePoly j) ≠ 0) {v : Vectors n}
    (hv : ∀ i, (S.complexFiber t).tangent u (v i)) :
    (S.complexFiber t).residue u v = specialize t u S.factorPoly * (replace u v j).det /
      specialize t u (S.edgePoly j) := by
  rw [edge_spec] at hj
  rw [edge_spec,factor_spec]
  exact (S.complexFiber t).regular hu hv hj

theorem patches {t : Vec k} (ht : t ∈ S.principal) {u : Point n} (hu : u ∈ (S.complexFiber t).cone) (hn : u ≠ 0) :
    ∃ j, specialize t u (S.edgePoly j) ≠ 0 := by
  simp only [edge_spec]
  exact (S.complexFiber t).smooth ((S.clean_iff t).mpr ht) hu hn

end Data

end Alg

/-!
## Properness and the Jacobian criterion on every affine chart
-/

section Proper

open SharpLN.LN Boxes MvPolynomial

variable {k n d : ℕ}

namespace Data

variable (S : Data k n d)

theorem isOpen_principal : IsOpen S.principal := by
  have hf : Continuous (fun t : Vec k => complexAt t S.discriminant) := by
    change Continuous (fun t => eval₂ Complex.ofRealHom t S.discriminant)
    simp only [eval₂_eq_eval_map]
    exact (smooth_poly _).continuous
  exact isOpen_ne_fun hf continuous_const

def chart (i : Fin (n+2)) (t : Vec k) (u : Point n) : Vec 2 :=
  ![u i-1,specialize t u S.equation]

theorem smooth_chart (i : Fin (n+2)) : ContDiff ℂ ⊤ (Function.uncurry (S.chart i)) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact ((smooth_coord i).comp contDiff_snd).sub contDiff_const
  · exact smooth_specialize S.equation

theorem submersion {t : Vec k} (ht : t ∈ S.principal) (i : Fin (n+2)) {u : Point n}
    (hu : S.chart i t u = 0) : Function.Surjective (fderiv ℂ (S.chart i t) u) := by
  have hi : u i = 1 := sub_eq_zero.mp (congrFun hu 0)
  have he : u ∈ (S.complexFiber t).cone := (S.equation_spec t u).symm.trans (congrFun hu 1)
  have hd : DifferentiableAt ℂ (S.chart i t) u :=
    ((S.smooth_chart i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have hg : ⇑(fderiv ℂ (S.chart i t) u) = ⇑((S.complexFiber t).constraints u i) := by
    funext v j
    have hv := DFunLike.congr_fun (fderiv_apply hd j) v
    fin_cases j
    · change fderiv ℂ (fun y => y i - 1) u v = fderiv ℂ (S.chart i t) u v 0 at hv
      rw [((hasFDerivAt_apply (𝕜 := ℂ) i u).sub_const 1).fderiv] at hv
      exact hv.symm
    · change fderiv ℂ (fun y => specialize t y S.equation) u v = fderiv ℂ (S.chart i t) u v 1 at hv
      simp only [equation_spec] at hv
      exact hv.symm
  rw [hg]
  exact (S.complexFiber t).submersion ((S.clean_iff t).mpr ht) he hi

theorem chart_cover {t : Vec k} {x : Ambient n} (hx : x ∈ (S.complexFiber t).locus) :
    ∃ i, col i x i ≠ 0 ∧ S.chart i t (normal i x) = 0 ∧ project (normal i x) = x := by
  obtain ⟨i,hi⟩ := (S.complexFiber t).pivot hx
  refine ⟨i,hi,?_,(S.complexFiber t).project_normal hx hi⟩
  ext j
  fin_cases j
  · exact sub_eq_zero.mpr (normal_coord hi)
  · exact (S.equation_spec ..).trans ((S.complexFiber t).normal_mem hx i)

theorem proper {K : Set (Vec k)} (hK : IsCompact K) :
    IsCompact {z : Vec k × Ambient n | z.1 ∈ K ∧ z.2 ∈ (S.complexFiber z.1).locus} := by
  let B := Metric.sphere (0 : Point n) 1
  let A := {z : Vec k × Point n | specialize z.1 z.2 S.equation = 0}
  let f := fun z : Vec k × Point n => (z.1,project z.2)
  have hn {u : Point n} (hu : u ∈ B) : u ≠ 0 := by intro hz; simp [B,hz] at hu
  have hc : IsClosed A := isClosed_eq (smooth_specialize _).continuous continuous_const
  have hv : ContinuousOn f ((K ×ˢ B) ∩ A) := fun z hz =>
    (continuousAt_fst.prodMk ((smooth_project (hn hz.1.2)).continuousAt.comp continuousAt_snd)).continuousWithinAt
  have he : {z : Vec k × Ambient n | z.1 ∈ K ∧ z.2 ∈ (S.complexFiber z.1).locus} = f '' ((K ×ˢ B) ∩ A) := by
    ext ⟨t,x⟩
    constructor
    · rintro ⟨ht,u,⟨hu,hu'⟩,rfl⟩
      let b := (‖u‖ : ℂ)⁻¹
      have hb : b ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu'))
      refine ⟨(t,b • u),⟨⟨ht,?_⟩,?_⟩,Prod.ext rfl (project_smul _ hb u)⟩
      · rw [Metric.mem_sphere,dist_zero_right,norm_smul]
        simp [b,norm_ne_zero_iff.mpr (show u ≠ 0 from hu')]
      · exact (S.equation_spec t _).trans ((S.complexFiber t).cone_smul hu _)
    · rintro ⟨⟨t',u⟩,⟨⟨ht,hu⟩,he⟩,h⟩
      have h' : t' = t := congrArg Prod.fst h
      have h'' : project u = x := congrArg Prod.snd h
      subst t'; subst x
      exact ⟨ht,(S.complexFiber t).project_mem ((S.equation_spec t u).symm.trans he) (hn hu)⟩
  rw [he]
  exact ((hK.prod (isCompact_sphere 0 1)).inter_right hc).image_of_continuousOn hv

end Data

end Proper

end
end SharpPeriods.Cyclic
