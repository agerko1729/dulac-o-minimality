module

public import PeriodGeometry.CommonLattice

@[expose] public section

/-!
# Regular singularity in one direction gives a common lattice

Over a discrete valuation ring, any finite module in a
rational vector space becomes integral in a full lattice
after a power of the parameter. The uniform resonance
bound applies to every finite derivative layer.
-/

noncomputable section

set_option autoImplicit false

open Set IsDiscreteValuationRing

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] {r : ℕ}
  (D : Operators R (Row K r) ι) (N : Submodule R (Row K r))

theorem Operators.layer_of_span (S : Set (Row K r)) (h : N = Submodule.span R S) (k : ℕ) :
    D.layer (N : Set _) k = D.layer S k := by
  have hw (w : List ι) {x : Row K r} (hx : x ∈ N) : D.word w x ∈ D.layer S w.length := by
    induction w with
    | nil =>
      rw [h] at hx
      exact Submodule.span_le.mpr (D.start S 0) hx
    | cons i w ih => exact D.step S _ i ih
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,w,he,rfl⟩
    exact D.layer_mono S he (hw w hx)
  apply Submodule.span_mono
  rintro _ ⟨x,hx,w,he,rfl⟩
  exact ⟨x,h.symm ▸ Submodule.subset_span hx,w,he,rfl⟩

theorem Operators.layer_fg [Finite ι] (h : N.FG) (k : ℕ) : (D.layer (N : Set _) k).FG := by
  obtain ⟨_,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  rw [D.layer_of_span N _ hf.symm]
  exact Submodule.fg_span (D.terms_finite _ (finite_range _) k)

variable [IsDomain R] [IsFractionRing R K] [IsDiscreteValuationRing R]

theorem integral_power {t : R} (ht : Irreducible t) {x : Row K r}
    (hx : x ∈ Submodule.span K (N : Set (Row K r))) : ∃ k : ℕ, t^k • x ∈ N := by
  obtain ⟨c,hc,h⟩ := integral_multiple N hx
  obtain ⟨k,u,rfl⟩ := eq_unit_mul_pow_irreducible hc ht
  have he := N.smul_mem (↑u⁻¹:R) h
  rw [← mul_smul,← mul_assoc,Units.inv_mul,one_mul] at he
  exact ⟨k,he⟩

theorem integral_fg {t : R} (ht : Irreducible t) (hs : Submodule.span K (N : Set (Row K r)) = ⊤)
    {P : Submodule R (Row K r)} (hp : P.FG) : ∃ k : ℕ, ∀ x ∈ P, t^k • x ∈ N := by
  obtain ⟨m,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hp
  choose k hk using fun i => integral_power N ht (x := f i) (by rw [hs]; trivial)
  let B := Finset.univ.sup k
  refine ⟨B,?_⟩
  have hB := pow_ne_zero B ht.ne_zero
  have he : P ≤ enlarge N (t^B) := by
    rw [← hf]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    apply (enlarge_iff N hB _).mpr
    have hi : k i ≤ B := Finset.le_sup (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hi,pow_add,mul_smul]
    exact N.smul_mem _ (hk i)
  exact fun x hx => (enlarge_iff N hB x).mp (he hx)

variable {D N} [Finite ι] {e : ι} {E : EulerOp R (Row K r)} {q : List ℚ}

theorem EulerOp.Compatible.finite_generated (H : E.Compatible D e) (ht : Irreducible E.t)
    (hs : Submodule.span K (N : Set (Row K r)) = ⊤) (hp : N.FG) (h : E.Tame N q) :
    (D.generated (N : Set _)).FG := by
  have he : Function.Injective (fun x : Row K r => E.t • x) := by
    intro x y h
    simp only [← IsScalarTower.algebraMap_smul K E.t] at h
    exact smul_right_injective _ (IsFractionRing.to_map_eq_zero_iff.not.mpr ht.ne_zero) h
  obtain ⟨B,hB⟩ := E.uniform_clear he h
  have hm (k : ℕ) := hB _ (H.tame_layer h k) (integral_fg N ht hs (D.layer_fg N hp k))
  have hv : D.generated (N : Set _) ≤ enlarge N (E.t^B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,w,rfl⟩
    exact (enlarge_iff _ (pow_ne_zero _ ht.ne_zero) _).mpr (hm w.length _
      (Submodule.subset_span ⟨x,hx,w,le_rfl,rfl⟩))
  exact (hp.map _).of_le hv

theorem EulerOp.Compatible.common_lattice (H : E.Compatible D e) (ht : Irreducible E.t)
    (hs : Submodule.span K (N : Set (Row K r)) = ⊤) (hp : N.FG) (h : E.Tame N q) :
    ∃ P : Submodule R (Row K r), P.FG ∧ Submodule.span K (P : Set (Row K r)) = ⊤ ∧
      D.Stable P ∧ E.Tame P q := by
  let S := (N : Set (Row K r))
  refine ⟨D.generated S,H.finite_generated ht hs hp h,?_,D.stable_generated S,H.tame_generated h⟩
  apply top_unique
  rw [← hs]
  exact Submodule.span_mono (fun x hx => D.layer_le S 0 (D.start S 0 hx))

end SharpPeriods.Lattice

end

/-!
## The residual matrix of a generating family

Modulo the parameter, the Euler derivation acts
linearly on the generators. An annihilating polynomial
of their coefficient matrix therefore annihilates the
lattice modulo the parameter.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ}

def packet (c : ℚ →+* R) (A : Matrix (Fin l) (Fin l) R) : List ℚ → Matrix (Fin l) (Fin l) R
  | [] => 1
  | a::q => (A - c a • 1) * packet c A q

def mix (A : Matrix (Fin l) (Fin l) R) (F : Fin l → M) (j : Fin l) := ∑ k, A j k • F k

theorem mix_one (F : Fin l → M) (j : Fin l) : mix (1 : Matrix (Fin l) (Fin l) R) F j = F j := by
  simp [mix,Matrix.one_apply]

theorem mix_mul (A B : Matrix (Fin l) (Fin l) R) (F : Fin l → M) (j : Fin l) :
    mix (A*B) F j = mix A (mix B F) j := by
  simp only [mix,Matrix.mul_apply,Finset.sum_smul,mul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem mix_step (A : Matrix (Fin l) (Fin l) R) (F : Fin l → M) (x : R) (j : Fin l) :
    mix (A - x • 1) F j = mix A F j - x • F j := by
  simp only [mix,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_smul,sub_smul,Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  change mix A F j - x • mix 1 F j = _
  rw [mix_one]
  rfl

namespace EulerOp.Compatible

variable {E : EulerOp R M} {D : Operators R M ι} {e : ι} (H : E.Compatible D e)
    {F : Fin l → M} {A : Matrix (Fin l) (Fin l) R} (hf : ∀ j, E.op (F j) = mix A F j)

include H hf in
theorem frame_stable : E.Stable (Submodule.span R (range F)) := by
  rw [Stable,H.axis]
  apply D.deriv_span le_rfl
  rintro _ ⟨j,rfl⟩
  rw [← H.axis,hf]
  unfold mix
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))

include H hf in
theorem frame_packet (q : List ℚ) (j : Fin l) :
    E.run q (F j) - mix (packet E.constants A q) F j ∈ lower (Submodule.span R (range F)) E.t := by
  let N := Submodule.span R (range F)
  let L := lower N E.t
  have hN : E.Stable N := H.frame_stable hf
  induction q generalizing j with
  | nil =>
    rw [packet,mix_one]
    change F j-F j ∈ L
    rw [sub_self]
    exact L.zero_mem
  | cons x q ih =>
    let B := A - E.constants x • 1
    have he : E.step x (F j) = mix B F j := by rw [apply_step,hf,mix_step]
    rw [run,AddMonoidHom.comp_apply,he,packet,mix_mul]
    change E.run q (∑ k, B j k • F k) - ∑ k, B j k • mix (packet E.constants A q) F k ∈ L
    rw [map_sum,← Finset.sum_sub_distrib]
    apply L.sum_mem
    intro k _
    have hk := H.run_scalar q hN (B j k) (Submodule.subset_span (mem_range_self k))
    have ht := L.add_mem hk (L.smul_mem (B j k) (ih k))
    rwa [smul_sub,sub_add_sub_cancel] at ht

include H hf in
theorem tame_frame {q : List ℚ} (hp : ∀ a b, E.t ∣ packet E.constants A q a b) :
    E.Tame (Submodule.span R (range F)) q := by
  let N := Submodule.span R (range F)
  let L := lower N E.t
  apply H.tame_span (H.frame_stable hf)
  rintro _ ⟨j,rfl⟩
  have h : mix (packet E.constants A q) F j ∈ L := by
    unfold mix
    apply L.sum_mem
    intro k _
    obtain ⟨v,hv⟩ := hp j k
    rw [hv,mul_smul]
    exact lower_mem N E.t (N.smul_mem v (Submodule.subset_span (mem_range_self _)))
  have he := L.add_mem (H.frame_packet hf q j) h
  rwa [sub_add_cancel] at he

end EulerOp.Compatible

end SharpPeriods.Lattice