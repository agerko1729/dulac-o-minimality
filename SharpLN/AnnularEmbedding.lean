module

public import SharpLN.AnnularProduct
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# The augmented coordinates of §4.1

When the Euler radii are positive, the graph of the reciprocal
coordinates is relatively closed in the ambient open polydisc.
This description fails on a filled axis. The finite-sample cutoff
in `PuncturedProducts` allows positive radii to be used here.
-/

set_option autoImplicit false

namespace SharpLN.Annular.Product

noncomputable section

variable {ι : Type*} (A : Product ι)

/-- The topology suffices for closedness. Any use of an area or
length formula must also specify the relevant Euclidean metric. -/
abbrev Ambient := (ι → ℂ) × (↥A.euler → ℂ)

def augment (z : ι → ℂ) : A.Ambient :=
  (z, fun j => (A.inner j.val : ℂ) / z j.val)

/-- Polynomial graph equations in the augmented ambient space. -/
def variety : Set A.Ambient :=
  {p | ∀ j : ↥A.euler, p.1 j.val * p.2 j = (A.inner j.val : ℂ)}

def box (R : ℝ) : Set A.Ambient :=
  {p | (∀ j, ‖p.1 j‖ < R) ∧ (∀ j, ‖p.2 j‖ < R)}

theorem isClosed_variety : IsClosed A.variety := by
  simp only [variety, Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  exact isClosed_eq (((continuous_apply j.val).comp continuous_fst).mul
    ((continuous_apply j).comp continuous_snd)) continuous_const

theorem augment_injective : Function.Injective A.augment :=
  fun _ _ h => congrArg Prod.fst h

theorem augment_diff [Fintype ι] {R : ℝ} {z : ι → ℂ} (hz : z ∈ A.P R) :
    DifferentiableAt ℂ A.augment z := by
  apply DifferentiableAt.prodMk differentiableAt_id
  apply differentiableAt_pi.mpr
  intro j
  have h : DifferentiableAt ℂ (fun t : ℂ => (A.inner j.val : ℂ) / t) (z j.val) :=
    (differentiableAt_const _).div differentiableAt_id (nonzero hz j.property)
  exact h.comp z (differentiableAt_apply j.val z)

/-- The reciprocal graph lies on the displayed polynomial variety
and exhausts it inside the open polydisc. -/
theorem augment_image {R : ℝ} (hpos : ∀ j ∈ A.euler, 0 < A.inner j) :
    A.augment '' A.P R = A.box R ∩ A.variety := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨ho, hi⟩ := (A.mem_P_iff R z).mp hz
    refine ⟨⟨ho, fun j => (hi _ j.property).2⟩, fun j => ?_⟩
    exact mul_div_cancel₀ _ (hi _ j.property).1
  · rintro ⟨⟨ho, hi⟩, he⟩
    have hne (j : ↥A.euler) : p.1 j.val ≠ 0 := by
      have h := he j
      have hn : (A.inner j.val : ℂ) ≠ 0 := by exact_mod_cast (hpos _ j.property).ne'
      exact left_ne_zero_of_mul (h.symm ▸ hn)
    have hx (j : ↥A.euler) : (A.inner j.val : ℂ) / p.1 j.val = p.2 j := by
      apply (div_eq_iff (hne j)).mpr
      rw [mul_comm]
      exact (he j).symm
    refine ⟨p.1, (A.mem_P_iff _ _).mpr ⟨ho, ?_⟩, Prod.ext rfl (funext hx)⟩
    intro j hj
    refine ⟨hne ⟨j, hj⟩, ?_⟩
    rw [hx ⟨j, hj⟩]
    exact hi _

/-- Closedness in the open ambient polydisc. -/
theorem augment_image_closed {R : ℝ} (hpos : ∀ j ∈ A.euler, 0 < A.inner j) :
    IsClosed ((fun x : A.box R => x.val) ⁻¹' (A.augment '' A.P R)) := by
  rw [augment_image _ hpos, Set.preimage_inter]
  have he : (fun x : A.box R => x.val) ⁻¹' A.box R = Set.univ :=
    Set.eq_univ_of_forall fun x => x.property
  rw [he, Set.univ_inter]
  exact (isClosed_variety A).preimage continuous_subtype_val

end

end SharpLN.Annular.Product
