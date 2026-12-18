module

public import SharpLN.LiftConnected
public import SharpLN.VerticalPolynomial
import Mathlib.Tactic.Linarith

/-!
# The lifting and projection lists

Close the lifting list under differentiation and add the linear
coordinate. Survey the resulting polynomials and all pairwise
products over the base.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Polynomial

noncomputable section

variable {σ : Type*} {n D d : ℕ}

def initial (s : Finset (Base (Fin (n+1)))) : Finset (Family (Fin n)) :=
  insert X (s.image separate)

def lifting (s : Finset (Base (Fin (n+1)))) (D : ℕ) :=
  (initial s).biUnion (fun p => (Finset.range (D+3)).image (fun j => derivative^[j] p))

theorem lifting_mem {s : Finset (Base (Fin (n+1)))} {p : Family (Fin n)} :
    p ∈ lifting s D ↔ ∃ q ∈ initial s, ∃ j < D+3, derivative^[j] q = p := by
  simp only [lifting, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem initial_subset (s : Finset (Base (Fin (n+1)))) (D : ℕ) : initial s ⊆ lifting s D :=
  fun p hp => lifting_mem.mpr ⟨p, hp, 0, by omega, rfl⟩

theorem lifting_base {s : Finset (Base (Fin (n+1)))} {p : Base (Fin (n+1))} (hp : p ∈ s) :
    separate p ∈ lifting s D :=
  initial_subset s D (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))

theorem lifting_card {s : Finset (Base (Fin (n+1)))} (h : s.card ≤ D) :
    (lifting s D).card ≤ (D+2)^2 := by
  have hb : (initial s).card ≤ D+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans h) _)
  unfold lifting
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ initial s, (D+3) := Finset.sum_le_sum fun p _ =>
      Finset.card_image_le.trans_eq (Finset.card_range _)
    _ ≤ (D+1)*(D+3) := by simpa using Nat.mul_le_mul_right (D+3) hb
    _ ≤ _ := by nlinarith

theorem lifting_degree {s : Finset (Base (Fin (n+1)))} (h : ∀ q ∈ s, q.totalDegree ≤ D)
    {p : Family (Fin n)} (hp : p ∈ lifting s D) : Bounded p (D+1) := by
  obtain ⟨q,hq,j,_,rfl⟩ := lifting_mem.mp hp
  apply Bounded.iterate
  rcases Finset.mem_insert.mp hq with he | he
  · rw [he]; exact Bounded.axis.mono (by omega)
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
    exact (separate_bound r).mono ((h r hr).trans (Nat.le_succ D))

theorem lifting_full {s : Finset (Base (Fin (n+1)))} (h : ∀ q ∈ s, q.totalDegree ≤ D) :
    Full (lifting s D) (D+1) := by
  refine ⟨initial_subset s D (Finset.mem_insert_self _ _),
    fun p hp => (lifting_degree h hp).vertical, ?_⟩
  intro p hp
  obtain ⟨q,hq,j,hj,rfl⟩ := lifting_mem.mp hp
  by_cases h' : j+1 < D+3
  · exact lifting_mem.mpr ⟨q,hq,j+1,h',Function.iterate_succ_apply' _ _ _⟩
  have hd := (lifting_degree h (initial_subset s D hq)).vertical
  have hz : derivative^[j] q = 0 := iterate_derivative_eq_zero (by omega)
  simpa [hz] using hp

def products (P : Finset (Family σ)) : Finset (Family σ) := by
  classical
  exact P ∪ (P ×ˢ P).image (fun x => x.1 * x.2)

theorem products_card (P : Finset (Family σ)) : (products P).card ≤ P.card + P.card * P.card := by
  classical
  unfold products
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    (Finset.card_image_le.trans_eq (Finset.card_product _ _)) _)

def project (P : Finset (Family σ)) (d : ℕ) : Finset (Base σ) := by
  classical
  exact (products P).biUnion (fun p => survey p (2*d))

theorem project_card (P : Finset (Family σ)) (d : ℕ) :
    (project P d).card ≤ (P.card + P.card * P.card) * (2*(2*d+1)) := by
  classical
  unfold project
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ products P, 2*(2*d+1) := Finset.sum_le_sum fun p _ => survey_card p _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*(2*d+1)) (products_card P)

theorem project_degree {P : Finset (Family σ)} (h : ∀ p ∈ P, Bounded p d)
    {q : Base σ} (hq : q ∈ project P d) : q.totalDegree ≤ 4*(2*d+1)*(2*d) := by
  classical
  obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hq
  have hb : Bounded p (2*d) := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (h p hp).mono (by omega)
    obtain ⟨⟨r,s⟩,hm,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hr,hs⟩ := Finset.mem_product.mp hm
    simpa [two_mul] using (h r hr).mul (h s hs)
  exact survey_degree hb.base hq

theorem system {Y : Type*} [TopologicalSpace Y] {v : Y → σ → ℝ}
    {P : Finset (Family σ)} (hv : Continuous v) (h : Full P d)
    (he : ∀ x y, Same (project P d) (v x) (v y)) : System P v := by
  classical
  have hs (p : Family σ) (hp : p ∈ products P) (hd : p.natDegree ≤ 2*d) : Stable p v :=
    stable (fun x y => (he x y).mono (fun q hq => Finset.mem_biUnion.mpr ⟨p,hp,hq⟩)) hd
  refine ⟨hv, fun p hp => hs p (Finset.mem_union_left _ hp) ((h.deg _ hp).trans (by omega)), ?_⟩
  intro p hp q hq
  refine hs _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩)) ?_
  rw [two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (h.deg _ hp) (h.deg _ hq))

/-- Both costs of the projection list fit into one polynomial. -/
theorem project_budget {s : Finset (Base (Fin (n+1)))} (hc : s.card ≤ D)
    (h : ∀ q ∈ s, q.totalDegree ≤ D) :
    (project (lifting s D) (D+1)).card ≤ (D+2)^8 ∧
      ∀ p ∈ project (lifting s D) (D+1), p.totalDegree ≤ (D+2)^8 := by
  have ha := lifting_card hc
  constructor
  · refine (project_card _ _).trans ?_
    calc
      _ ≤ ((D+2)^2 + (D+2)^2 * (D+2)^2) * (2*(2*(D+1)+1)) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add ha (Nat.mul_le_mul ha ha))
      _ ≤ _ := by ring_nf; omega
  · intro p hp
    refine (project_degree (fun _ hq => lifting_degree h hq) hp).trans ?_
    ring_nf
    omega

end
end SharpLN.Delineation
