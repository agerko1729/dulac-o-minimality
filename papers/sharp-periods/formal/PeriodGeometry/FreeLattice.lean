module

public import PeriodGeometry.MatrixLattice

@[expose] public section

/-!
# Free bases for a tame common lattice

In a basis the residual annihilator is an actual
matrix congruence. A spanning family in the rational
space also admits a rational left inverse.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix Module

namespace SharpPeriods.Lattice

variable {R K ι : Type*} [CommRing R] [Field K] [Algebra R K] {r l : ℕ}

theorem span_field {F : Fin l → Row K r} (h : Submodule.span K
    (Submodule.span R (range F) : Set (Row K r)) = ⊤) : Submodule.span K (range F) = ⊤ := by
  apply top_unique
  rw [← h]
  refine Submodule.span_le.mpr ?_
  change Submodule.span R (range F) ≤ (Submodule.span K (range F)).restrictScalars R
  exact Submodule.span_le.mpr Submodule.subset_span

theorem recover_of_span (F : Matrix (Fin l) (Fin r) K) (h : Submodule.span K (range fun i => F i) = ⊤) :
    ∃ G : Matrix (Fin r) (Fin l) K, G * F = 1 := by
  have ht (i : Fin r) : ∃ g : Fin l → K, ∑ j, g j • F j = (1 : Matrix (Fin r) (Fin r) K) i := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [h]
    trivial
  choose G hG using ht
  refine ⟨G,?_⟩
  ext i j
  have he := congrFun (hG i) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  exact he

variable (D : Operators R (Row K r) ι)

structure Framing (t : R) (γ : ℚ →+* R) (j : ι) (q : List ℚ) where
  size : ℕ
  rows : Matrix (Fin size) (Fin r) K
  recover : Matrix (Fin r) (Fin size) K
  identity : recover * rows = 1
  left : ι → Matrix (Fin size) (Fin size) R
  equation : ∀ i p, D.op i (rows p) = mix (left i) (fun a => rows a) p
  spectrum : ∀ a b, t ∣ packet γ (left j) q a b

variable {D} {e : ι} {E : EulerOp R (Row K r)} {N : Submodule R (Row K r)} {q : List ℚ}

theorem EulerOp.Compatible.free_frame (H : E.Compatible D e) (h : E.Tame N q)
    (hN : D.Stable N) (hs : Submodule.span K (N : Set (Row K r)) = ⊤)
    (b : Basis (Fin l) R N) : Nonempty (Framing D E.t E.constants e q) := by
  let F : Fin l → Row K r := N.subtype ∘ b
  have hi : LinearIndependent R F := b.linearIndependent.map' N.subtype N.ker_subtype
  have he : Submodule.span R (range F) = N := by
    rw [show range F = N.subtype '' range b from range_comp ..,← Submodule.map_span,b.span_eq,
      Submodule.map_top,N.range_subtype]
  have hv (j : Fin l) : F j ∈ N := (b j).property
  have hd (i) (a) : ∃ f : Fin l → R, ∑ k, f k • F k = D.op i (F a) := by
    apply (Submodule.mem_span_range_iff_exists_fun _).mp
    rw [he]
    exact hN i (hv a)
  choose L hL using hd
  let A : ι → Matrix (Fin l) (Fin l) R := L
  have hA (i j) : D.op i (F j) = mix (A i) F j := (hL i j).symm
  have h' (j) : E.op (F j) = mix (A e) F j := by rw [H.axis,hA]
  have hm : Submodule.span K (range F) = ⊤ := span_field (R := R) (by rw [he]; exact hs)
  obtain ⟨G,hG⟩ := recover_of_span F hm
  refine ⟨⟨_,F,G,hG,A,hA,?_⟩⟩
  intro j k
  have hk := H.frame_packet h' q j
  rw [he] at hk
  have hk' := (lower N E.t).sub_mem (h.factors (hv j)) hk
  rw [sub_sub_cancel] at hk'
  obtain ⟨x,hx,hx'⟩ := hk'
  rw [← he] at hx
  obtain ⟨S,hS⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
  let B := packet E.constants (A e) q
  have ht : ∑ a, (B j a - E.t*S a) • F a = 0 := by
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hS]
    exact sub_eq_zero.mpr hx'.symm
  have hh := Fintype.linearIndependent_iff.mp hi _ ht k
  exact ⟨S k,sub_eq_zero.mp hh⟩

variable [IsDomain R] [IsFractionRing R K] [IsDiscreteValuationRing R] [Finite ι]

theorem EulerOp.Compatible.framing (H : E.Compatible D e) (ht : Irreducible E.t)
    (hs : Submodule.span K (N : Set (Row K r)) = ⊤) (hp : N.FG) (h : E.Tame N q) :
    Nonempty (Framing D E.t E.constants e q) := by
  obtain ⟨P,hp,hs,hD,hT⟩ := H.common_lattice ht hs hp h
  have : Module.Finite R P := Module.Finite.of_fg hp
  exact H.free_frame hT hD hs (Module.finBasis R P)

end SharpPeriods.Lattice