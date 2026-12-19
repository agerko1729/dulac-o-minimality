module

public import PeriodVolumes.Tails
public import PeriodVolumes.LineCosts

@[expose] public section

/-!
# Integrating polynomials over variable subsets of the real line

This bound needs only a filtration estimate for the total set
and a uniform component count in the fibers. Neither boundedness
nor any sign condition on the polynomial is required.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes MvPolynomial SharpLN.Filtration SharpLN.Formula

namespace Line

variable {k N n F D d : ℕ}

theorem equation {f g : RealSpace n → ℝ} (hf : Rep f d) (hg : Rep g d) :
    Psi n {z | f z = g z} n d := by
  obtain ⟨p,hp,he⟩ := hf.sub hg
  have h : {z | f z = g z} = zeros p := by ext z; simp only [zeros,mem_ofPred_eq,he,sub_eq_zero]
  rw [h]
  exact (Cost.poly p).enlarge le_rfl hp

theorem differences_rep {t : RealSpace n → RealSpace k} {a b : RealSpace n → RealSpace N}
    (ht : Copy t) (ha : Copy a) (hb : Copy b) (p : RPoly (k+1)) (hd : p.totalDegree ≤ d) :
    Rep (fun z => differences p (t z) (a z) (b z)) (d+1) := by
  obtain ⟨α,hα⟩ := ha
  obtain ⟨β,hβ⟩ := hb
  have he := (primitive_degree p).trans (Nat.add_le_add_right hd 1)
  unfold differences integrand
  simp only [hα,hβ]
  exact Rep.sum fun i => ((Rep.evaluate (ht.snoc (β i)) _ he).sub
    (Rep.evaluate (ht.snoc (α i)) _ he))

variable (Q : Set (RealSpace (k+1))) (p : RPoly (k+1))

def domain : Set (RealSpace k) := {t | IntegrableOn (integrand p t) (fiber Q t)}

def integral (t : RealSpace k) := ∫ x in fiber Q t, integrand p t x

def boundedGraph (N : ℕ) : Set (RealSpace (k+1)) :=
  {z | ∃ a b : RealSpace N, Tiling (fiber Q (Fin.init z)) a b ∧
    z (Fin.last k) = differences p (Fin.init z) a b}

def zeroGraph : Set (RealSpace (k+1)) :=
  {z | (∀ x, integrand p (Fin.init z) x = 0) ∧ z (Fin.last k) = 0}

theorem graph_eq (hc : ∀ t, ENat.card (ConnectedComponents (fiber Q t)) ≤ N) :
    graph (domain Q p) (integral Q p) = zeroGraph p ∪ boundedGraph Q p N := by
  ext z
  exact integral_iff (hc _) _ _ _

theorem zeroGraph_cost (hd : p.totalDegree ≤ d) :
    Psi (k+1) (zeroGraph p) (k+2) (d+1) := by
  let v (z : RealSpace (k+2)) : RealSpace (k+1) :=
    Fin.snoc (Fin.init (Fin.init z)) (z (Fin.last (k+1)))
  have hv : Copy v := ((Copy.init k).comp (Copy.init (k+1))).snoc _
  have he : zeroGraph p = forallLast {z | eval (v z) p = 0} ∩ {z | z (Fin.last k) = 0} := by
    ext z
    simp only [zeroGraph,mem_ofPred_eq,mem_inter_iff,forallLast,integrand,v,Fin.snoc_last,Fin.init_snoc]
  rw [he]
  exact ((forallLast_cost (equation (Rep.evaluate hv p hd) (Rep.const 0 d))).inter
    (equation (Rep.var _) (Rep.const 0 1))).enlarge (by omega) le_rfl

def format (k N F : ℕ) := F+k+2*N+3

def degree (N D d : ℕ) := endpointDegree N D + 2*(d+1)

theorem bounded_cost (hQ : Psi (k+1) Q F D) (hd : p.totalDegree ≤ d) (N : ℕ) :
    Psi (k+1) (boundedGraph Q p N) (format k N F) (endpointDegree N D+(d+1)) := by
  let L := SharpLN.Formula.front (Nat.le_add_right (k+1) (N+N))
  let R := back (Nat.le_add_left (N+N) (k+1))
  let t z := Fin.init (L z)
  let a z := SharpLN.Formula.front (Nat.le_add_right N N) (R z)
  let b z := back (Nat.le_add_left N N) (R z)
  have hl : Copy L := Copy.left _ _
  have hr : Copy R := Copy.right _ _
  have ht : Copy t := (Copy.init k).comp hl
  have ha : Copy a := (Copy.left N N).comp hr
  have hb : Copy b := (Copy.right N N).comp hr
  let W := {z | Tiling (fiber Q (t z)) (a z) (b z)} ∩
    {z | L z (Fin.last k) = differences p (t z) (a z) (b z)}
  have hw : Psi (k+1+(N+N)) W (format k N F) (endpointDegree N D+(d+1)) :=
    ((tiling_cost hQ ht ha hb).inter (equation ((Rep.coordinate hl _).mono (by omega))
      (differences_rep ht ha hb p hd))).enlarge (by unfold format; omega) le_rfl
  have he : boundedGraph Q p N = {z | ∃ c : RealSpace (N+N), Fin.append z c ∈ W} := by
    ext z
    simp only [boundedGraph,mem_ofPred_eq,W,mem_inter_iff,t,a,b,L,R,front_app,back_app]
    constructor
    · rintro ⟨a,b,h⟩
      exact ⟨Fin.append a b,by simpa only [front_app,back_app] using h⟩
    · rintro ⟨c,h⟩
      exact ⟨_,_,h⟩
  rw [he]
  exact project_app hw

/-- The scalar Lebesgue integral of a polynomial on exactly the
parameters of absolute convergence. -/
theorem polynomial_cost (hQ : Psi (k+1) Q F D) (hd : p.totalDegree ≤ d)
    (hc : ∀ t, ENat.card (ConnectedComponents (fiber Q t)) ≤ N) :
    Psi (k+1) (graph (domain Q p) (integral Q p)) (format k N F) (degree N D d) ∧
    Psi k (domain Q p) (format k N F) (degree N D d) := by
  have h : Psi (k+1) (graph (domain Q p) (integral Q p)) (format k N F) (degree N D d) := by
    rw [graph_eq Q p hc]
    exact ((zeroGraph_cost p hd).union (bounded_cost Q p hQ hd N)).enlarge
      (by unfold format; omega) (by unfold degree; omega)
  exact ⟨h,graph_domain h⟩

end Line


end SharpPeriods.Volumes
