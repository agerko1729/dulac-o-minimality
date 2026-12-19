module

public import PeriodVolumes.Tiling
public import PeriodVolumes.Polynomial

@[expose] public section

/-!
# Quantifying over interval endpoints

No order on the list of components is required. A single
additional variable tests containment and disjointness.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes SharpLN.Formula

namespace Line

variable {N k n F D E : ℕ} {P Q : RealSpace n → Prop}

private theorem both (hp : Psi n {z | P z} F D) (hq : Psi n {z | Q z} F E) :
    Psi n {z | P z ∧ Q z} F (D+E) :=
  (hp.inter hq).enlarge (by omega) le_rfl

private theorem implies (hp : Psi n {z | P z} F D) (hq : Psi n {z | Q z} F E) :
    Psi n {z | P z → Q z} F (D+E) := by
  have he : {z | P z → Q z} = {z | P z}ᶜ ∪ {z | Q z} := by ext; simp [imp_iff_not_or]
  rw [he]
  exact (hp.compl.union hq).enlarge (by omega) le_rfl

private theorem quantified {P : Fin N → RealSpace n → Prop}
    (hn : n ≤ F) (hp : ∀ i, Psi n {z | P i z} F D) :
    Psi n {z | ∀ i, P i z} F (N*D) ∧ Psi n {z | ∃ i, P i z} F (N*D) := by
  have h := finite_sum_cost Finset.univ (fun i => {z | P i z}) (fun _ => D) hn (fun i _ => hp i)
  have he : (⋂ i ∈ Finset.univ, {z | P i z}) = {z | ∀ i, P i z} := by ext; simp
  have he' : (⋃ i ∈ Finset.univ, {z | P i z}) = {z | ∃ i, P i z} := by ext; simp
  rw [he,he'] at h
  simpa using h

private theorem le_var (i j : Fin n) : Psi n {x | x i ≤ x j} (n+1) 3 := by
  have he : {x : RealSpace n | x i ≤ x j} = {x : RealSpace n | x j < x i}ᶜ := by ext; simp
  rw [he]
  exact (lt_var j i).compl

private theorem tiling_iff (S : Set ℝ) (a b : RealSpace N) :
    Tiling S a b ↔ (∀ i, a i ≤ b i) ∧ ∀ x,
      ((∃ i, x ∈ Ioo (a i) (b i)) → x ∈ S) ∧
      (x ∈ S → ∃ i, x ∈ Icc (a i) (b i)) ∧
      (∀ i j, i ≠ j → ¬(x ∈ Ioo (a i) (b i) ∧ x ∈ Ioo (a j) (b j))) := by
  constructor
  · intro h
    refine ⟨h.order,fun x => ⟨?_,fun hx => mem_iUnion.mp (h.outside hx),?_⟩⟩
    · rintro ⟨i,hi⟩
      exact h.inside i hi
    · rintro i j hij ⟨hi,hj⟩
      exact Set.disjoint_left.mp (h.disjoint i j hij) hi hj
  · rintro ⟨ho,h⟩
    exact ⟨ho,fun i x hx => (h x).1 ⟨i,hx⟩,fun x hx => mem_iUnion.mpr ((h x).2.1 hx),
      fun i j hij => Set.disjoint_left.mpr fun x hi hj => (h x).2.2 i j hij ⟨hi,hj⟩⟩

def endpointDegree (N D : ℕ) := 2*D+4+15*N+N*(N*12)

theorem tiling_cost {Q : Set (RealSpace (k+1))} (hQ : Psi (k+1) Q F D)
    {t : RealSpace n → RealSpace k} {a b : RealSpace n → RealSpace N}
    (ht : Copy t) (ha : Copy a) (hb : Copy b) :
    Psi n {z | Tiling (fiber Q (t z)) (a z) (b z)} (F+n+2) (endpointDegree N D) := by
  obtain ⟨α,hα⟩ := ha
  obtain ⟨β,hβ⟩ := hb
  let l := Fin.last n
  let G := F+n+2
  let U (i : Fin N) (z : RealSpace (n+1)) := z l ∈ Ioo (a (Fin.init z) i) (b (Fin.init z) i)
  let V (i : Fin N) (z : RealSpace (n+1)) := z l ∈ Icc (a (Fin.init z) i) (b (Fin.init z) i)
  let W (z : RealSpace (n+1)) := z l ∈ fiber Q (t (Fin.init z))
  have hn : n+1 ≤ G := by omega
  have hg : n+1+1 ≤ G := by omega
  have ho (i : Fin N) : Psi n {z | a z i ≤ b z i} G 3 := by
    simp only [hα,hβ]
    exact (le_var _ _).enlarge hn le_rfl
  have hu (i : Fin N) : Psi (n+1) {z | U i z} G 6 := by
    simp only [U,mem_Ioo,hα,hβ]
    exact (both (lt_var (α i).castSucc l) (lt_var l (β i).castSucc)).enlarge hg le_rfl
  have hv (i : Fin N) : Psi (n+1) {z | V i z} G 6 := by
    simp only [V,mem_Icc,hα,hβ]
    exact (both (le_var (α i).castSucc l) (le_var l (β i).castSucc)).enlarge hg le_rfl
  have hw : Psi (n+1) {z | W z} G (D+2) :=
    (((ht.comp (Copy.init n)).snoc l).cost hQ).enlarge (by omega) le_rfl
  have hpair (i j : Fin N) : Psi (n+1) {z | i ≠ j → ¬(U i z ∧ U j z)} G 12 := by
    by_cases h : i = j
    · have he : {z : RealSpace (n+1) | i ≠ j → ¬(U i z ∧ U j z)} = ∅ᶜ := by ext; simp [h]
      rw [he]
      exact (empty_cost hn).compl.enlarge le_rfl (by omega)
    · have he : {z : RealSpace (n+1) | i ≠ j → ¬(U i z ∧ U j z)} = {z | U i z ∧ U j z}ᶜ := by
        ext; simp [h]
      rw [he]
      exact (both (hu i) (hu j)).compl
  let M := {z : RealSpace (n+1) | ((∃ i, U i z) → W z) ∧
    (W z → ∃ i, V i z) ∧ ∀ i j, i ≠ j → ¬(U i z ∧ U j z)}
  have hm : Psi (n+1) M G (N*6+(D+2)+(D+2+N*6+N*(N*12))) :=
    both (implies (quantified hn hu).2 hw)
      (both (implies hw (quantified hn hv).2) (quantified hn fun i => (quantified hn (hpair i)).1).1)
  have he : {z | Tiling (fiber Q (t z)) (a z) (b z)} =
      {z | ∀ i, a z i ≤ b z i} ∩ forallLast M := by
    ext z
    simp only [mem_ofPred_eq,mem_inter_iff,tiling_iff,forallLast,M,U,V,W,l,Fin.snoc_last,Fin.init_snoc]
  rw [he]
  exact ((quantified (Nat.le_succ n |>.trans hn) ho).1.inter (forallLast_cost hm)).enlarge
    (by omega) (by unfold endpointDegree; omega)

end Line


end SharpPeriods.Volumes
