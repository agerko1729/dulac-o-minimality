module

public import PeriodWitness.Disc
public import PeriodWitness.Geometry
public import PeriodKatz.Theorem

@[expose] public section

/-!
# Recovering genuine analytic windows from scalar tests
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart MvPolynomial Horizontal Metric Set Packing

namespace Source

variable {n a j r l : ℕ} {W : Source n a j} {V : Neighborhood n a}
  {e : Equiv.Perm (Fin n)} {k : Fin (n+1)}
  {A : Affine n a} {B : Ordinary j r} {P : CPoly j} {C : Ordinary.Numerators j r}
  {G : Gauge n a r l}

theorem target_eq (he : A.eqs = W.eqs) (z : Space n) :
    W.target V e z = evaluate (A.targets V.center V.scale e) z := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · simp only [target,Fin.append_left,Affine.targets_first,Source.u,Affine.u,he]
  · simp only [target,Fin.append_right,Pi.zero_apply,Affine.targets_last]

def disc (h : W.valid G V P C) (hs : W.selects V e k) : (affine h).Disc where
  center := V.center
  inside := hs.1
  R := V.radius
  ρ := V.scale
  radius := hs.2.1
  scale := hs.2.2.1
  s := k
  axes := Nat.lt_succ_iff.mp k.isLt
  order := e
  first := hs.2.2.2.1
  sub := hs.2.2.2.2.1
  safe := hs.2.2.2.2.2.1
  select z hz := by
    rw [← target_eq (W := W) (A := affine h) rfl]
    exact hs.2.2.2.2.2.2 z hz

variable {s T : ℕ}

theorem to_estimates (hb : B.OnPrincipal P C) (h : W.valid G V P C) (hs : W.selects V e k)
    (hh : W.estimates G V e T) (hW : W.degree s) (hG : G.degree s)
    (hn : n+a ≤ s) (hl : l ≤ s) (ht : s ≤ T) (ht' : 0 < T) :
    Estimates (model h hb) (disc h hs) T := by
  obtain ⟨he,ha,hp,hR,hρ,hv⟩ := hh
  refine ⟨ht',by omega,by omega,by omega,fun i => ⟨(hW.1 i).trans ht,he i⟩,
    fun i t q => ⟨(hG.2 i t q).1.trans ht,(ha i t q).1⟩,
    fun i t q => ⟨(hG.2 i t q).2.trans ht,(ha i t q).2⟩,hp,hR,hρ,?_⟩
  intro z y hz hy he
  apply hv z y hz hy
  rw [target_eq (A := affine h) rfl]
  exact he

theorem to_lift (hp : P ≠ 0) (hb : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hW : W.degree s) (hn : n+a ≤ s) (ht : s ≤ T) (ht' : 0 < T)
    {x : Space (n+a)} (h : W.lift s P C T x) : W.raw.GoodLift B T x := by
  obtain ⟨hx,hb',l,e,k,G,V,hG,hv,hd,hs,he,hc⟩ := h
  let M := model hv hb
  have hi : MapsTo (point M.map) (affine hv).good {y | eval y P ≠ 0} :=
    fun y hy => (hv.2.2 y hy).2.1
  have hM := M.circles_of_nil hp hb N hi ((W.dominant_iff V).mp hd)
  let v : W.raw.Window B := ⟨l,affine hv,M,disc hv hs,rfl,rfl,hM⟩
  exact ⟨hx,hb',v,to_estimates hb hv hs he hW hG hn (Nat.lt_succ_iff.mp l.isLt) ht ht',
    fun y hy => hc y hy.1 hy.2⟩

end Source

end SharpPeriods.Witness
