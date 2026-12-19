module

public import PeriodRoots.Cost
public import PeriodBridge.Closure

@[expose] public section

/-!
# A global graph theorem for the universal weighted volume in one variable
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Set Volumes Boxes MvPolynomial

theorem constant_label (l : ℕ) (s : Arrangement 1 0 l) (x y : RealSpace 1) (i : Fin (l+1)) :
    Volumes.labels s i x = Volumes.labels s i y := by
  have h := Connection.poly_degree s i.castSucc
  have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  unfold Volumes.labels
  rw [hc,eval_C,eval_C]

theorem constant_volume {l : ℕ} {s : Arrangement 1 0 l} (h : s ∈ admissible 1 0 l) :
    approximation s = 0 := by
  let z : RealSpace 1 := fun _ => 2
  have hz : z ∈ sphereTwo 1 := by norm_num [sphereTwo,Volumes.square,z]
  have he : active (Volumes.labels s) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hp := hx.2 0
    rw [constant_label l s x z 0] at hp
    exact (h.2 z hz).not_gt hp
  simp [approximation,weightedVolume,he]

theorem constant_cost (l : ℕ) :
    Psi _ (weightedGraph (Set.univ : Set (Arrangement 1 0 l)))
      (arity 1 0 l+2) (Bridge.admissibleDegree 1 0 l+2) := by
  let n := arity 1 0 l
  have he : weightedGraph (Set.univ : Set (Arrangement 1 0 l)) =
      Fin.init ⁻¹' Bridge.admissibleSet 1 0 l ∩ {z | ∀ _ : Fin 1, z (Fin.last n) = 0} := by
    ext y
    simp only [weightedGraph,Set.univ_inter,Volumes.graph,mem_ofPred_eq,mem_inter_iff,Set.mem_preimage,
      Bridge.admissibleSet,forall_const]
    exact and_congr_right fun hy => by rw [constant_volume hy]; rfl
  rw [he]
  have h := Rep.equalities (fun _ : Fin 1 => Rep.var (Fin.last n)) (fun _ => Rep.const 0 1)
  exact ((last_block (Bridge.admissible_cost 1 0 l) 1).inter h).enlarge (by unfold n; omega) le_rfl

def FullClaims : Prop :=
  ∀ d l, ∃ F D, Psi _ (weightedGraph (Set.univ : Set (Arrangement 1 d l))) F D

theorem full_verified : FullClaims := by
  intro d l
  by_cases h : d = 0
  · subst d
    exact ⟨_,_,constant_cost l⟩
  obtain ⟨_,_,_,_,_,_,_,_,hp⟩ := generic_verified d l (by omega)
  exact ⟨_,_,Bridge.full_cost hp⟩

end SharpPeriods.Roots
