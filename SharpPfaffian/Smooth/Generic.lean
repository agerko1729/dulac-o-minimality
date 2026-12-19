module

public import SharpPfaffian.Smooth.ContactTest
public import SharpPfaffian.Smooth.Continuity

@[expose] public section

/-!
# Generic C¹ regularity in a sharp structure

Continuous partial functions admit upper and lower quadratic
supports on a dense open subset of their open domain. There the
derivative is obtained from the coefficients of the supports.
Cylindrical decomposition gives generic continuity of each
coefficient. No cost of a chosen cell enters the regularity test.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set SmoothSA Filter

open scoped Topology

namespace Contact

variable {L A : Assignment} {H : ℕ → ℕ} {F D w n : ℕ}
variable {U : Set (RealSpace n)} {f : RealSpace n → ℝ}

def joint (U : Set (RealSpace n)) (f : RealSpace n → ℝ) :=
  contact U f ∩ contact U (-f)

open Classical in
/-- The covector obtained from either support, on their common locus. -/
def slopes (f : RealSpace n → ℝ) (x : RealSpace n) : RealSpace n :=
  if h : ∃ p, HasFDerivAt f (dot p) x then h.choose else 0

theorem slopes_eq {x : RealSpace n} {p : RealSpace n} (h : HasFDerivAt f (dot p) x) :
    slopes f x = p := by
  have he : ∃ p, HasFDerivAt f (dot p) x := ⟨p, h⟩
  rw [slopes, dite_eq_left he]
  exact dot_injective (he.choose_spec.unique h)

theorem derivative {x : RealSpace n} (hx : x ∈ joint U f) :
    HasFDerivAt f (dot (slopes f x)) x := by
  obtain ⟨a, c, hh⟩ := hx.1.2
  have hd := hh.derivative hx.2.2
  rw [slopes_eq hd]
  exact hd

theorem dense_joint (h : Sharp L A H) (hg : GraphTest A F D w U f)
    (ho : IsOpen U) (hf : ContinuousOn f U) : U ⊆ closure (interior (joint U f)) := by
  have aux (s : ℝ) : U ⊆ closure (interior (contact U (fun y => s * f y))) := by
    have hc := (contact_test hg ho s id).cost
    exact h.interior_relative ⟨_, _, hc⟩ ho (dense_contact ho (continuousOn_const.mul hf))
  have hp : U ⊆ closure (interior (contact U f)) := by simpa using aux 1
  have hm : U ⊆ closure (interior (contact U (-f))) := by
    change U ⊆ closure (interior (contact U (fun y => -f y)))
    simpa using aux (-1)
  intro x hx
  rw [joint, interior_inter]
  apply mem_closure_iff.mpr
  intro V hv hx'
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp (hp hx) V hv hx'
  have hyu := (interior_subset hy').1
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp (hm hyu) (V ∩ interior (contact U f))
    (hv.inter isOpen_interior) ⟨hy, hy'⟩
  exact ⟨z, hz.1, hz.2, hz'⟩

def slopeWeight (n w : ℕ) := contactWeight n w + (touchWeight n w + 2 + 1 + n)

theorem slope_test (hg : GraphTest A F D w U f) (ho : IsOpen U) (i : Fin n) :
    GraphTest A F D (slopeWeight n w) (joint U f) (fun x => slopes f x i) := by
  intro σ x t
  have hm : Test A F D (contactWeight n w) (fun z => z ∘ x ∈ contact U (-f)) := by
    change Test _ _ _ _ (fun z => z ∘ x ∈ contact U (fun y => -f y))
    simpa only [neg_one_mul] using contact_test hg ho (-1) x
  have hp : Test A F D (touchWeight n w + 2 + 1 + n)
      (fun z => ∃ a c, (z ∘ x ∈ U ∧ Touch f (z ∘ x) a c) ∧ z t = gradient (z ∘ x) a c i) := by
    apply Test.existsVec
    apply Test.existsReal
    let X : Fin n → (σ ⊕ Fin n) ⊕ Fin 1 := fun j => .inl (.inl (x j))
    let B : Fin n → (σ ⊕ Fin n) ⊕ Fin 1 := fun j => .inl (.inr j)
    let C : (σ ⊕ Fin n) ⊕ Fin 1 := .inr 0
    let T : (σ ⊕ Fin n) ⊕ Fin 1 := .inl (.inl t)
    have hh := touch_test hg ho 1 X B C
    simp only [one_mul] at hh
    exact hh.both (Test.equal ((BExpr.var T).mono (show 1 ≤ 2 by decide)) (gradient_expr X B C i))
  apply (hm.both hp).congr
  intro z
  constructor
  · rintro ⟨hm', a, c, ⟨hu, hh⟩, he⟩
    exact ⟨⟨⟨hu, a, c, hh⟩, hm'⟩, he.trans (congrFun (slopes_eq (hh.derivative hm'.2)).symm i)⟩
  · rintro ⟨⟨⟨hu, a, c, hh⟩, hm'⟩, he⟩
    exact ⟨hm', a, c, ⟨hu, hh⟩, he.trans (congrFun (slopes_eq (hh.derivative hm'.2)) i)⟩

/-- The set V is open dense in the ambient space. Its intersection
with U is a C¹ locus with locally defined quadratic supports. -/
theorem generic (h : Sharp L A H) (hg : GraphTest A F D w U f)
    (ho : IsOpen U) (hf : ContinuousOn f U) :
    ∃ V : Set (RealSpace n), IsOpen V ∧ Dense V ∧
      ∀ x ∈ V, x ∈ U → x ∈ joint U f ∧ ContinuousAt (slopes f) x ∧ ContDiffAt ℝ 1 f x := by
  have hc (i : Fin n) := h.generic_continuity
    (show Expressible A (sectionGraph (joint U f) (fun x => slopes f x i)) from
      ⟨_, _, GraphTest.cost (slope_test hg ho i)⟩)
  choose B hb hd hi using hc
  let T := interior (joint U f) ∪ (closure U)ᶜ
  have ht : Dense T := dense_relative (dense_joint h hg ho hf)
  have hot : IsOpen T := isOpen_interior.union isClosed_closure.isOpen_compl
  let V := T ∩ ⋂ i, B i
  have hv : IsOpen V := hot.inter (isOpen_iInter_of_finite hb)
  have hv' : Dense V := ht.inter_of_isOpen_left (dense_iInter_of_isOpen hb hd) hot
  have aux (x) (hx : x ∈ V ∩ U) : x ∈ joint U f ∧ ContinuousAt (slopes f) x := by
    have hm : x ∈ joint U f :=
      interior_subset (hx.1.1.resolve_right (fun hn => hn (subset_closure hx.2)))
    exact ⟨hm, continuousAt_pi.mpr fun i => hi i x (mem_iInter.mp hx.1.2 i) hm⟩
  refine ⟨V, hv, hv', fun x hx hu => ?_⟩
  obtain ⟨hm, hc⟩ := aux x ⟨hx, hu⟩
  refine ⟨hm, hc, contDiffAt_one_iff.mpr ⟨dot ∘ slopes f, V ∩ U, (hv.inter ho).mem_nhds ⟨hx, hu⟩,
    fun y hy => ?_, fun y hy => derivative (aux y hy).1⟩⟩
  exact (dot_continuous.continuousAt.comp (aux y hy).2).continuousWithinAt

end Contact

end SharpLN.Extension
