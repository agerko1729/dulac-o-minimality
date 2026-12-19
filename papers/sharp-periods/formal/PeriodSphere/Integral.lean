module

public import PeriodSphere.Pairing
public import PeriodSphere.Square

@[expose] public section

/-!
# The signed orthant integrals equal the homology pairing
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Filter
open Volumes (Signs)

namespace System

variable {a n q : ℕ} (P : System a n q)

def integrand (s : CSpace a) (e : Orthant n) (x : RealSpace n) :=
  P.weight s (P.point s (orthant e (bary x)))

def period (s : CSpace a) := ∑ e : Orthant n, (orientation e : ℂ) * ∫ x in simplex n, P.integrand s e x

def surface (s : P.branch) (e : Orthant n) := (incl (P.bundle.locus s.val)).comp (P.simplexAt s e)

theorem surface_eq (s : P.branch) (e : Orthant n) {x : RealSpace n} (hx : x ∈ simplex n) :
    read (sample (P.surface s e) x) = P.point (read s.val) (orthant e (bary x)) := by
  rw [sample,asDelta_mem hx]
  change read (write (P.point _ (orthant e (coordinates n (enter ⟨x,hx⟩))))) = _
  rw [read_write,Stokes.coord_enter]

theorem surface_square (s : P.branch) (e : Orthant n) {x : RealSpace n} (hx : x ∈ simplex n) (j : Fin n) :
    square j (read (sample (P.surface s e) x)) = (x j : ℂ) := by
  rw [P.surface_eq s e hx,square,Y_point,extendReal,← Complex.ofReal_pow,
    orthant_sq e _ (((bary_mem _).mpr hx).1 _),bary,Fin.cons_succ]

theorem integral_chart (s : P.branch) (e : Orthant n) :
    integrate (P.surface s e) (P.omega s.val) = ∫ x in simplex n, P.integrand (read s.val) e x := by
  obtain ⟨d,hd⟩ := P.simplex_tame s e
  change Signs (mapGraph (simplex n) (sample (P.surface s e))) d at hd
  unfold integrate simplexIntegral
  rw [setIntegral_congr_set (interior_simplex_ae n).symm,setIntegral_congr_set (interior_simplex_ae n).symm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (analytic_ae hd),ae_restrict_mem isOpen_interior.measurableSet] with x hx hy
  have hs : x ∈ simplex n := interior_subset hy
  have he (j : Fin n) : ∀ᶠ y in 𝓝 x, square j (read (sample (P.surface s e) y)) = (y j : ℂ) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hy) (fun _ h => P.surface_square s e h j)
  rw [P.density_eq _ ((hx hs).differentiableAt (by simp)) he,P.surface_eq s e hs]
  rfl

theorem tame_cycle (s : P.branch) :
    mapping (P.lift.mapAt s) n (chain n) ∈ supports (tame (incl (P.bundle.locus s.val)) n) := by
  simp only [chain,map_sum,map_smul,mapping_atom]
  exact Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ (supported_atom (P.simplex_tame s e)))

theorem period_eq (s : P.branch) : P.pairing.value s.val (P.cycle s) = P.period (read s.val) := by
  have hc := P.tame_cycle s
  have hh := P.evaluates s.val _ hc (Stokes.full_tame hc) _ (P.lift.represents s)
  rw [show P.pairing.value s.val (P.cycle s) = _ from hh]
  simp only [chain,map_sum,map_smul,mapping_atom,period]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have he : extend (fun τ => integrate ((incl (P.bundle.locus s.val)).comp τ) 0) =
      (0 : Chain (P.bundle.space s.val) n.pred →ₗ[ℂ] ℂ) :=
    ext_atoms (fun _ => by rw [extend_atom,Stokes.integral_zero,LinearMap.zero_apply])
  simp only [functional,Chains.pairing,LinearMap.sub_apply,LinearMap.comp_apply,he,LinearMap.zero_apply,sub_zero,extend_atom]
  exact congrArg (fun u : ℂ => (orientation e : ℂ) * u) (P.integral_chart s e)

end System
end SharpPeriods.Sphere
