module

public import PeriodGeometry.TameExtension

@[expose] public section

/-!
# Full differential lattices and individual vectors

Twisting translates exponents by integers. A finite
full tame lattice is equivalent to tameness of every
vector, or just of the standard generators.
-/

noncomputable section

set_option autoImplicit false

open Set IsDiscreteValuationRing

namespace SharpPeriods.Lattice.EulerOp

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {r : ℕ}
    (E : EulerOp R (Row K r))

def Full := ∃ (N : Submodule R (Row K r)) (q : List ℚ),
    N.FG ∧ Submodule.span K (N : Set (Row K r)) = ⊤ ∧ E.Tame N q

theorem full_of_basis (h : ∀ a : Fin r, E.FiniteOrbit (Pi.single a 1)) : E.Full := by
  obtain ⟨N,q,hN,hs,hq⟩ := E.finite_collect Finset.univ (fun a => Pi.single a 1) (fun a _ => h a)
  refine ⟨N,q,hN,?_,hq⟩
  have he : standards K r ⊆ N := by rintro _ ⟨j,rfl⟩; exact hs j (Finset.mem_univ _)
  apply top_unique
  refine le_trans ?_ (Submodule.span_mono he)
  rw [span_standards]
  exact fun x _ j => ⟨_,rfl⟩

theorem Everywhere.full {E : EulerOp R (Row K r)} (h : E.Everywhere) : E.Full := E.full_of_basis fun _ => h _

variable [IsDomain R] [IsFractionRing R K]

omit [IsDomain R] in
theorem smul_injective {t : R} (ht : t ≠ 0) : Function.Injective (fun x : Row K r => t • x) := by
  intro x y he
  simp only [← IsScalarTower.algebraMap_smul K t] at he
  exact smul_right_injective _ (IsFractionRing.to_map_eq_zero_iff.not.mpr ht) he

theorem Tame.enlarged {E : EulerOp R (Row K r)} {N : Submodule R (Row K r)} {q : List ℚ}
    (h : E.Tame N q) (ht : E.t ≠ 0) (k : ℕ) :
    E.Tame (enlarge N (E.t^k)) (q.map (· - (k:ℚ))) := by
  have hn := pow_ne_zero k ht
  let B := enlarge N (E.t^k)
  have hh {x : Row K r} (hx : x ∈ B) : E.t^k • x ∈ N := (enlarge_iff N hn x).mp hx
  constructor
  · intro x hx
    apply (enlarge_iff N hn _).mpr
    have hg := N.sub_mem (h.stable (hh hx)) (N.smul_mem (E.constants k) (hh hx))
    rwa [op_pow,smul_add,smul_comm (E.constants _),add_sub_cancel_right] at hg
  · intro x hx
    obtain ⟨y,hy,he⟩ := h.factors (hh hx)
    change E.t • y = E.run q (E.t^k • x) at he
    let z := (algebraMap R K (E.t^k))⁻¹ • y
    have hz : E.t^k • z = y := by
      rw [← IsScalarTower.algebraMap_smul K]
      exact smul_inv_smul₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hn) _
    have he' : E.t • z = E.run (q.map (· - (k:ℚ))) x := by
      apply smul_injective (K := K) hn
      change E.t^k • E.t • z = E.t^k • E.run _ x
      rw [smul_comm,hz,he,← E.run_pow]
      simp [List.map_map,Function.comp_def]
    exact ⟨z,(enlarge_iff N hn z).mpr (hz.symm ▸ hy),he'⟩

variable [IsDiscreteValuationRing R]

theorem Full.everywhere {E : EulerOp R (Row K r)} (h : E.Full) (ht : Irreducible E.t) :
    E.Everywhere := by
  intro x
  obtain ⟨N,q,hN,hs,hq⟩ := h
  obtain ⟨k,hx⟩ := integral_power N ht (x := x) (by rw [hs]; trivial)
  exact ⟨_,_,hN.map _,(enlarge_iff _ (pow_ne_zero k ht.ne_zero) x).mpr hx,hq.enlarged ht.ne_zero k⟩

theorem full_iff (ht : Irreducible E.t) : E.Full ↔ E.Everywhere :=
  ⟨fun h => h.everywhere ht,Everywhere.full⟩

variable {s : ℕ} {E} {F : EulerOp R (Row K s)} {f : Row K r →ₗ[K] Row K s}
    (H : E.Intertwines F (f.restrictScalars R))

include H in
theorem Intertwines.full_sub (hf : Function.Injective f) (h : F.Full) (ht : Irreducible F.t) : E.Full := by
  apply Everywhere.full
  apply H.subobject (h.everywhere ht) hf
  rintro x ⟨y,hy⟩
  refine ⟨(algebraMap R K F.t)⁻¹ • y,?_⟩
  change f y = F.t • x at hy
  change f (_ • y) = x
  rw [map_smul,hy,← IsScalarTower.algebraMap_smul K F.t]
  exact inv_smul_smul₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr ht.ne_zero : algebraMap R K F.t ≠ 0) x

include H in
theorem Intertwines.full_quotient (hf : Function.Surjective f) (h : E.Full) (ht : Irreducible E.t) : F.Full :=
  (H.quotient (h.everywhere ht) hf).full

end SharpPeriods.Lattice.EulerOp