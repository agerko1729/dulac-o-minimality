module

public import PeriodGeometry.PullPrime

@[expose] public section

/-!
# Transport from the ordinary arithmetic model

A differential subring of the chart field containing
the pulled generators and coordinates inherits
nilpotence whenever its Euler derivation reduces to
a periodic derivation.
-/

noncomputable section

set_option autoImplicit false

open Set Function SharpPeriods.Boxes Filter Matrix SharpLN.LN SharpPeriods.Lattice SharpPeriods.Arithmetic
open SharpPeriods.AlgebraicChart SharpPeriods.Horizontal SharpPeriods.Arithmetic.RowEquation

namespace SharpPeriods.Horizontal.Principal.NilModel

variable {n r : ℕ} {P : CPoly n} {C : Ordinary.Numerators n r}
    (N : NilModel P C)

def source := ofField ordinary (rationalMatrix P C)

theorem closed (i : Fin n) : (source (P := P) (C := C) i).Closed N.S :=
  ⟨N.stable i,N.matrix i⟩

def X (i : Fin n) := (source (P := P) (C := C) i).restrict (N.closed i)

theorem commute {B : Ordinary n r} (hp : P ≠ 0) (h : B.OnPrincipal P C) (i j : Fin n) :
    Function.Commute (N.X i).op (N.X j).op := by
  intro x
  have he (k y) : send N.S.subtype ((N.X k).op y) = ordinary.row (rationalMatrix P C) k (send N.S.subtype y) :=
    ((source k).inclusion (N.closed k)).action y
  have ht : send N.S.subtype ((N.X i).op ((N.X j).op x)) = send N.S.subtype ((N.X j).op ((N.X i).op x)) := by
    rw [he,he,he,he]
    exact ordinary.flat_commutes _ ordinary_commutes (flat P C h hp) ..
  exact funext fun a => Subtype.ext (congrFun ht a)

theorem kills : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i, ∃ k, (N.X i).Kills p (p*k) := by
  filter_upwards [N.nil] with p h hp i
  obtain ⟨k,hk⟩ := h hp i
  refine ⟨k,fun b => ?_⟩
  have he := ((source i).inclusion (N.closed i)).powers (p*k) (Pi.single b 1)
  rw [send_basis,Module.End.pow_apply (source i).op] at he
  funext a
  obtain ⟨x,hx,ht⟩ := hk b a
  refine (residue_zero ..).mpr ⟨⟨x,hx⟩,Subtype.ext ?_⟩
  exact (congrFun he a).trans ht

end SharpPeriods.Horizontal.Principal.NilModel

namespace SharpPeriods.Arithmetic.RowEquation

variable {K : Type*} [Field K] {r : ℕ} (Y : RowEquation K r) (T : Subring K)

def Nil := ∀ᶠ p : ℕ in atTop, p.Prime → ∃ m, ∀ b a, ∃ x ∈ T,
    (Y.V p^m) (Pi.single b 1) a = (p : K)*x

theorem nil_lift (h : Y.Closed T)
    (hn : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ m, ∀ b,
      send (residue T p) (((Y.restrict h).V p^m) (Pi.single b 1)) = 0) : Y.Nil T := by
  filter_upwards [hn] with p hq hp
  obtain ⟨m,hm⟩ := hq hp
  refine ⟨m,fun b a => ?_⟩
  obtain ⟨x,hx⟩ := (residue_zero ..).mp (congrFun (hm b) a)
  have he := (Y.inclusion h).curvature p m (Pi.single b 1)
  rw [send_basis] at he
  exact ⟨x,x.2,(congrFun he.symm a).trans (congrArg Subtype.val hx)⟩

end SharpPeriods.Arithmetic.RowEquation

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a j r : ℕ} {A : Affine n a} (D : A.Disc)

structure Projection (P : CPoly j) (C : Ordinary.Numerators j r) where
  π : Fin j → D.Field
  up : Principal.FunctionField j →+* D.Field
  action : D.Actions r
  pulls : PullAction Principal.ordinary (rationalMatrix P C) D.calculus action up
  speed : ∀ i t, pulls.speed i t = D.calculus.diff i (π t)

end SharpPeriods.AlgebraicChart.Affine.Disc

namespace SharpPeriods.Alteration.Projective.Window

variable {n r : ℕ} {P : CPoly n} (W : Window P) (D : W.V.Disc) (C : Ordinary.Numerators n r)

def projection : D.Projection P C := ⟨W.π D,W.up D,W.action D C,W.pulls D C,fun _ _ => rfl⟩

end SharpPeriods.Alteration.Projective.Window

namespace SharpPeriods.AlgebraicChart.Affine.Disc.Projection

variable {n a j r : ℕ} {P : CPoly j} {A : Affine n a} {D : A.Disc} {C : Ordinary.Numerators j r}
    (W : D.Projection P C) (i : Fin n) (T : Subring D.Field)

theorem commuting {B : Ordinary j r} (hp : P ≠ 0) (h : B.OnPrincipal P C) :
    D.calculus.CommutingRows W.action := by
  apply W.pulls.commuting
  · exact Principal.ordinary.flat_commutes _ Principal.ordinary_commutes (Principal.flat P C h hp)
  · exact D.commutes
  intro i k t
  rw [W.speed,W.speed]
  exact D.commutes i k (W.π t)

def transverseEq := ofField D.calculus (W.action) (D.order.symm i)

theorem pull_nil {B : Ordinary j r} (hp : P ≠ 0) (h : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hg : MapsTo (W.up) N.S T) (hz : ∀ j, W.π j ∈ T)
    (hY : (W.transverseEq i).Closed T)
    (hper : ∀ p : ℕ, p.Prime → Periodic ((W.transverseEq i).restrict hY).E p) :
    (W.transverseEq i).Nil T := by
  let X := N.X
  let Y := W.transverseEq i
  let Z := Y.restrict hY
  let f : N.S →+* T := ((W.up).comp N.S.subtype).codRestrict T fun x => hg x.2
  let v := fun j => (⟨W.π j,hz j⟩ : T)
  let a := fun j => Z.E.op (v j)
  have hc (x) : Z.op (send f x) = ∑ j, a j • send f ((X j).op x) := by
    have ho (j y) : send N.S.subtype ((X j).op y) =
        Principal.ordinary.row (rationalMatrix P C) j (send N.S.subtype y) :=
      ((Principal.NilModel.source j).inclusion (N.closed j)).action y
    have he (y : Fin r → N.S) : send T.subtype (send f y) = W.up ∘ send N.S.subtype y := rfl
    have ht : send T.subtype (Z.op (send f x)) = send T.subtype (∑ j, a j • send f ((X j).op x)) := by
      rw [(Y.inclusion hY).action,he,map_sum]
      simp only [send_smul,he,ho]
      have hh := W.pulls.vector (D.order.symm i) (send N.S.subtype x)
      simp only [W.speed] at hh
      exact hh
    exact funext fun b => Subtype.ext (congrFun ht b)
  apply Y.nil_lift T hY
  filter_upwards [N.kills] with p hk hprime
  exact RowEquation.pull_nil X Z f a hc (N.commute hp h) hprime v (fun _ => rfl) (hper p hprime) (hk hprime)

end SharpPeriods.AlgebraicChart.Affine.Disc.Projection