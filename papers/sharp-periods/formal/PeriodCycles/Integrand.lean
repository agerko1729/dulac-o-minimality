module

public import PeriodCycles.Density
public import PeriodCycles.Differential
public import PeriodVolumes.Parts

@[expose] public section

/-!
# A semialgebraic formula for each simplex integrand

The quantified witnesses are a point of the image, the
Jacobian, and all coefficients of the form. The derivative
is taken after zero extension, which does not change
integration on a simplex.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes

variable {k n m D H : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def witnesses (n m : ℕ) := m+(n*m+m^n)

def densityCost (k n m D H : ℕ) :=
  let u := k+(n+1)+witnesses n m
  Tests.projectCost u (D+(Jet.derivativeCost u n m (Tests.totalCost (k+n) m D)+(H+2*(n+1))))

def component (S : Set (RealSpace (k+n))) (g : RealSpace (k+n) → RealSpace m)
    (ω : RealSpace (k+m) → Form n m E) (L : E →L[ℝ] ℝ) (t : RealSpace k) (x : RealSpace n) :=
  L (density (Jet.slice (S.indicator g) t) (fun y => ω (Fin.append t y)) x)

theorem density_signs {S : Set (RealSpace (k+n))} {W : Set (RealSpace (k+m))}
    {g : RealSpace (k+n) → RealSpace m} {ω : RealSpace (k+m) → Form n m E} {L : E →L[ℝ] ℝ}
    (hg : Signs (mapGraph S g) D) (hω : Signs (mapGraph W (coefficients ω L)) H)
    (hW : ∀ t x, Fin.append t x ∈ S → Fin.append t (g (Fin.append t x)) ∈ W) :
    Signs (familyGraph (fun t => {x | Fin.append t x ∈ S}) (component S g ω L))
      (densityCost k n m D H) := by
  let p := k+(n+1)
  let q := m+(n*m+m^n)
  let B : RealSpace (p+q) → RealSpace p := initial
  let C : RealSpace (p+q) → RealSpace q := suffix
  let t z := initial (B z)
  let v z := suffix (B z)
  let x z := Fin.init (v z)
  let y z := initial (C z)
  let a z := initial (suffix (C z))
  let c z := suffix (suffix (C z))
  have hB : Copy B := Copy.left p q
  have hC : Copy C := Copy.right p q
  have ht : Copy t := (Copy.left k (n+1)).comp hB
  have hv : Copy v := (Copy.right k (n+1)).comp hB
  have hx : Copy x := (Copy.init n).comp hv
  have hy : Copy y := (Copy.left m (n*m+m^n)).comp hC
  have ha : Copy a := (Copy.left (n*m) (m^n)).comp ((Copy.right m (n*m+m^n)).comp hC)
  have hc : Copy c := (Copy.right (n*m) (m^n)).comp ((Copy.right m (n*m+m^n)).comp hC)
  let G := Jet.slice (S.indicator g)
  let V := {z | (Fin.append (t z) (x z) ∈ S ∧ y z = g (Fin.append (t z) (x z))) ∧
    a z = Jet.encode (fderiv ℝ (G (t z)) (x z)) ∧
    (Fin.append (t z) (y z) ∈ W ∧ c z = coefficients ω L (Fin.append (t z) (y z))) ∧
    v z (Fin.last n) = contraction (a z) (c z)}
  have hV : Signs V (D+(Jet.derivativeCost (p+q) n m (Tests.totalCost (k+n) m D)+(H+2*(n+1)))) :=
    Tests.both (Tests.graph_pull hg (ht.append hx) hy)
      (Tests.both (Jet.derivative_signs (Tests.total hg) ht hx ha)
        (Tests.both (Tests.graph_pull hω (ht.append hy) hc)
          (Tests.equation ((Rep.coordinate hv _).mono (by omega)) (Tests.contraction ha hc) (by omega))))
  have heVal (u : RealSpace k) (b : RealSpace n) (hs : Fin.append u b ∈ S) :
      contraction (Jet.encode (fderiv ℝ (G u) b)) (coefficients ω L (Fin.append u (g (Fin.append u b)))) =
        component S g ω L u b := by
    have hh : G u b = g (Fin.append u b) := indicator_of_mem hs g
    rw [← hh,contraction_eq]
    rfl
  have he : familyGraph (fun t => {x | Fin.append t x ∈ S}) (component S g ω L) =
      {z | ∃ b : RealSpace q, Fin.append z b ∈ V} := by
    ext z
    let u := initial z
    let b := Fin.init (suffix z)
    let v₀ := suffix z (Fin.last n)
    change (Fin.append u b ∈ S ∧ v₀ = component S g ω L u b) ↔ _
    have h (w : RealSpace q) : Fin.append z w ∈ V ↔
        (Fin.append u b ∈ S ∧ initial w = g (Fin.append u b)) ∧
        initial (suffix w) = Jet.encode (fderiv ℝ (G u) b) ∧
        (Fin.append u (initial w) ∈ W ∧ suffix (suffix w) = coefficients ω L (Fin.append u (initial w))) ∧
        v₀ = contraction (initial (suffix w)) (suffix (suffix w)) := by
      let z' : RealSpace (p+q) := Fin.append z w
      have h₁ : B z' = z := initial_append _ _
      have h₂ : C z' = w := suffix_append _ _
      change ((Fin.append (t z') (x z') ∈ S ∧ y z' = g (Fin.append (t z') (x z'))) ∧
        a z' = Jet.encode (fderiv ℝ (G (t z')) (x z')) ∧
        (Fin.append (t z') (y z') ∈ W ∧ c z' = coefficients ω L (Fin.append (t z') (y z'))) ∧
        v z' (Fin.last n) = contraction (a z') (c z')) ↔ _
      simp only [t,x,v,y,a,c,u,b,v₀,h₁,h₂]
    constructor
    · rintro ⟨hs,he⟩
      let w := g (Fin.append u b)
      refine ⟨Fin.append w (Fin.append (Jet.encode (fderiv ℝ (G u) b))
        (coefficients ω L (Fin.append u w))),(h _).mpr ?_⟩
      simp only [initial_append,suffix_append,w]
      exact ⟨⟨hs,True.intro⟩,True.intro,⟨hW u b hs,True.intro⟩,he.trans (heVal _ _ hs).symm⟩
    · rintro ⟨w,hw⟩
      obtain ⟨⟨hs,hy⟩,ha,⟨_,hc⟩,ho⟩ := (h w).mp hw
      rw [ha,hc,hy,heVal _ _ hs] at ho
      exact ⟨hs,ho⟩
  rw [he]
  exact Tests.exBlock hV


end SharpPeriods.Cycles
