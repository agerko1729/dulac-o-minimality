module

public import PeriodVolumes.Coordinates
public import PeriodVolumes.Limits

@[expose] public section

/-!
# Taking the weighted limit in coefficient space

Center the perturbations at the original arrangement. Requiring
a downward change of every label is a quantified polynomial
test. The period cost is charged only once.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes Connection Filter SharpLN.Formula MvPolynomial
open scoped Topology

variable {m d l n F D : ℕ}

theorem forall_app {S : Set (RealSpace (n+m))} (h : Psi (n+m) S F D) :
    Psi n {z | ∀ x : RealSpace m, Fin.append z x ∈ S} F D := by
  have he : {z | ∀ x : RealSpace m, Fin.append z x ∈ S} =
      {z | ∃ x : RealSpace m, Fin.append z x ∈ Sᶜ}ᶜ := by ext; simp
  rw [he]
  exact (project_app h.compl).compl

theorem Rep.copy {p : RealSpace n → RealSpace m} {f : RealSpace m → ℝ}
    (h : Rep f d) (hp : Copy p) : Rep (fun z => f (p z)) d := by
  obtain ⟨q,hq,he⟩ := h
  simpa only [he] using Rep.evaluate hp q hq

theorem below_cost {s t : RealSpace n → Arrangement m d l}
    (hs : ∀ i e, Rep (fun z => s z i e) 1) (ht : ∀ i e, Rep (fun z => t z i e) 1) :
    Psi n {z | t z ∈ below (s z)} (n+m+1) (4+(l+1)*(d+3)) := by
  let a := front (Nat.le_add_right n m)
  let x := back (Nat.le_add_left m n)
  have ha : Copy a := Copy.left _ _
  have hx : Copy x := Copy.right _ _
  let W (i : Fin (l+1)) := {z | labels (t (a z)) i (x z) < labels (s (a z)) i (x z)}
  have hw (i) : Psi (n+m) (W i) (n+m+1) (d+3) := by
    have h₁ := eval_rep (fun j e => (hs j e).copy ha) hx i.castSucc
    have h₂ := eval_rep (fun j e => (ht j e).copy ha) hx i.castSucc
    simpa only [W, labels, sub_pos, show 1+d+2 = d+3 by omega] using (h₁.sub h₂).pos
  have hh : Psi (n+m) (⋂ i, W i) (n+m+1) ((l+1)*(d+3)) := by
    simpa using (finite_sum_cost Finset.univ W (fun _ => d+3)
      (show n+m ≤ n+m+1 by omega) (fun i _ => hw i)).1
  let V := {z | 4 < square (x z)}
  have hv : Psi (n+m) V (n+m+1) 4 := by
    simpa only [V,sub_pos] using ((square_rep hx).sub (Rep.const 4 2)).pos
  have he : {z | t z ∈ below (s z)} = {z | ∀ y : RealSpace m, Fin.append z y ∈ V ∪ ⋂ i, W i} := by
    ext z
    simp only [mem_ofPred_eq,below,closedTwo,mem_union,mem_iInter,V,W,a,x,front_app,back_app]
    exact forall_congr' fun y => by rw [imp_iff_not_or, not_le]
  rw [he]
  exact forall_app ((hv.union hh).enlarge (by omega) le_rfl)

variable (G : Set (Arrangement m d l))

def approach (b : RealSpace (arity m d l)) :=
  {y | decode (b+y) ∈ G ∩ admissible m d l ∩ below (decode b)}

def centered := bundle (approach G) (fun b y => approximation (decode (b+y)))

theorem centered_cost (h : Psi (arity m d l+1) (weightedGraph G) F D) :
    let v := arity m d l
    Psi (v+(v+1)) (centered G) (F+2*v+m+2) (D+6+(l+1)*(d+3)) := by
  let v := arity m d l
  let a := front (Nat.le_add_right v (v+1))
  let b := back (Nat.le_add_left (v+1) v)
  let p (z) := a z + Fin.init (b z)
  let q (z) : RealSpace (v+1) := Fin.snoc (p z) (b z (Fin.last v))
  have ha : Copy a := Copy.left _ _
  have hb : Copy b := Copy.right _ _
  have hp (i) : Rep (fun z => p z i) 1 :=
    (Rep.coordinate ha _).add (Rep.coordinate ((Copy.init v).comp hb) _)
  have hq : ∀ i, Rep (fun z => q z i) 1 := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [q,Fin.snoc_last] using Rep.coordinate hb (Fin.last v)
    · simpa only [q,Fin.snoc_castSucc] using hp i
  have ht (i : Fin (l+2)) (e : Power m d) : Rep (fun z => decode (p z) i e) 1 := hp _
  have hd := below_cost (decode_rep ha) ht
  have he : centered G = q ⁻¹' weightedGraph G ∩ {z | decode (p z) ∈ below (decode (a z))} := by
    ext z
    change ((decode (p z) ∈ G ∩ admissible m d l ∩ below (decode (a z))) ∧
      b z (Fin.last v) = approximation (decode (p z))) ↔
      (Fin.snoc (p z) (b z (Fin.last v)) ∈ weightedGraph G ∧ decode (p z) ∈ below (decode (a z)))
    simp only [weightedGraph,mem_graph,mem_inter_iff,mem_preimage]
    tauto
  rw [he]
  exact ((Rep.pull h hq).inter hd).enlarge (by omega) (by omega)

theorem centered_dense (b : RealSpace (arity m d l)) (hG : Dense G)
    (hs : ∀ x, roof (decode b) x = product (labels (decode b)) x)
    (h₀ : ∀ x ∈ sphereTwo m, labels (decode b) 0 x < 0) :
    0 ∈ closure (approach G b) := by
  have he := approximation_dense (decode b) hG hs h₀
  obtain ⟨t,ht,hl⟩ := mem_closure_iff_seq_limit.mp he
  refine mem_closure_iff_seq_limit.mpr ⟨fun n => encode (t n) - b, ?_, ?_⟩
  · intro n
    change decode (b + (encode (t n) - b)) ∈ G ∩ admissible m d l ∩ below (decode b)
    rw [show b + (encode (t n) - b) = encode (t n) by abel,decode_encode]
    exact ht n
  · have h := ((encode_continuous m d l).tendsto _).comp hl
    rw [encode_decode] at h
    simpa only [Function.comp_def, sub_self] using h.sub_const b

theorem centered_limit (b : RealSpace (arity m d l))
    (hs : ∀ x, roof (decode b) x = product (labels (decode b)) x) :
    Tendsto (fun y => approximation (decode (b+y))) (𝓝[approach G b] 0)
      (𝓝 (volume (active (labels (decode b)))).toReal) := by
  have hc : Continuous (fun y => decode (b+y)) :=
    (decode_continuous m d l).comp (continuous_const.add continuous_id)
  have ht : Tendsto (fun y => decode (b+y)) (𝓝[approach G b] 0)
      (𝓝[G ∩ admissible m d l ∩ below (decode b)] (decode b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin⟩
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (approximation_limit (decode b) G hs).comp ht

theorem mem_prepared (b : RealSpace (arity m d l)) (a : ℝ) (hG : Dense G)
    (hs : ∀ x, roof (decode b) x = product (labels (decode b)) x)
    (h₀ : ∀ x ∈ sphereTwo m, labels (decode b) 0 x < 0) :
    Fin.snoc b a ∈ limits (centered G) ↔ a = (volume (active (labels (decode b)))).toReal := by
  have he : Fin.append b ⁻¹' centered G =
      graph (approach G b) (fun y => approximation (decode (b+y))) := by ext; simp [centered,bundle]
  simp only [limits,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last,he]
  exact at_graph_limit (centered_dense G b hG hs h₀) (centered_limit G b hs)

theorem prepared_cost (h : Psi (arity m d l+1) (weightedGraph G) F D) :
    let v := arity m d l
    Psi (v+1) (limits (centered G)) (F+4*v+m+6) (D+15+(l+1)*(d+3)) :=
  (limits_cost (centered_cost G h)).enlarge (by omega) (by omega)

end SharpPeriods.Volumes
