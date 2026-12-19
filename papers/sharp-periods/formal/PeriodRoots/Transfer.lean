module

public import PeriodRoots.Source
public import PeriodGeometry.Cost

@[expose] public section

/-!
# Returning from root parameters to coefficient space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset SharpLN.Formula Volumes Boxes Set MvPolynomial

variable {d l : ℕ}

namespace Mask

variable (M : Mask (l+2) d) (p : Test d l)

def liftGraph := valueGraph (M.domain p) (M.pairing.value (moment M.values M.list))

def push (w : RealSpace ((1+1) + slots d l)) : RealSpace (arity 1 d l + 1) :=
  Fin.snoc (M.coefficients (fun i => w (i.natAdd (1+1)))) (w 0)

theorem push_poly (i : Fin (arity 1 d l+1)) : Rep (fun w => M.push w i) (d+1) := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [push,Fin.snoc_last]
    exact (Rep.var _).mono (by omega)
  · simp only [push,Fin.snoc_castSucc]
    obtain ⟨q,hq,he⟩ := M.encoded k
    refine ⟨rename (Fin.natAdd (1+1)) q,(totalDegree_rename_le ..).trans hq,fun w => ?_⟩
    rw [eval_rename]
    exact he _

def output (x : InputSpace (l+2) d) : RealSpace (arity 1 d l+1) :=
  Fin.snoc (M.coefficients x) (approximation (M.values x))

theorem push_eq (hd : 0 < d) (h : Usable p) (x : InputSpace (l+2) d) (hx : x ∈ M.domain p) :
    M.push (Fin.append (M.pairing.value (moment M.values M.list) x) x) = M.output x := by
  have hv : M.pairing.pair x (moment M.values M.list x) = fun _ => (approximation (M.values x) : ℂ) :=
    funext (M.pairing_value x hd h hx)
  have hr : (0 : Fin ((1+1)+slots d l)) = Fin.castAdd (slots d l) (0 : Fin (1+1)) := rfl
  unfold push output
  rw [hr,Fin.append_left,Horizontal.Pairing.value,hv]
  simp only [Fin.append_right]
  rfl

theorem image (hd : 0 < d) (h : Usable p) : M.push '' M.liftGraph p = M.output '' M.domain p := by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [← app_sides (n := 1+1) (a := slots d l) w] at hw ⊢
    obtain ⟨hx,he⟩ := (mem_valueGraph ..).mp hw
    rw [he,push_eq M p hd h _ hx]
    exact ⟨_,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(mem_valueGraph ..).mpr ⟨hx,rfl⟩,push_eq M p hd h x hx⟩

end Mask

theorem union_eq (p : Test d l) (h : Usable p) :
    weightedGraph (genericSet p) = ⋃ M : Mask (l+2) d, M.output '' M.domain p := by
  ext y
  constructor
  · rintro ⟨hs,he⟩
    change decode (Fin.init y) ∈ generic p at hs
    obtain ⟨M,x,hx⟩ := cover (h.2 _ hs).1 (h.2 _ hs).2
    refine Set.mem_iUnion.mpr ⟨M,x,show M.values x ∈ generic p by rwa [hx],?_⟩
    change y (Fin.last _) = approximation (decode (Fin.init y)) at he
    unfold Mask.output Mask.coefficients
    rw [hx,encode_decode,← he,Fin.snoc_init_self]
  · intro hy
    obtain ⟨M,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    simp only [weightedGraph,Volumes.graph,Set.mem_preimage,mem_ofPred_eq,Mask.output,
      Fin.init_snoc,Fin.snoc_last,Mask.coefficients,decode_encode,and_true]
    exact hx

end SharpPeriods.Roots
