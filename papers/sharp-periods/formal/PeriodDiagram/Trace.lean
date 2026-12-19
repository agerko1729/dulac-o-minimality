module

public import PeriodCycles.Size

@[expose] public section

/-!
# Complexity during repeated chain corrections

The dimensions in the elimination blocks do not
increase with the number of columns. Starting above
all the elimination exponents makes the entire
recursion elementary in the starting size.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes

namespace SharpPeriods.Diagram

def price (d j : ℕ) := d^(d^j)

namespace price

variable {d j k a b : ℕ}

theorem zero (d : ℕ) : price d 0 = d := by simp [price]

theorem step (d j : ℕ) : price d (j+1) = (price d j)^d := by rw [price,pow_succ,pow_mul]; rfl

theorem primitive : Primrec₂ price := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.comp₂ .left hp

theorem within {N p q : ℕ} (h : Size.Fits N p d) (hj : Size.Fits N q j) :
    Size.Fits N (max p q+2) (price d j) := (h.pow (h.pow hj)).widen (by omega)

variable [h : Fact (4 ≤ d)]

theorem mono : Monotone (price d) := by
  have hp : 0 < d := lt_of_lt_of_le (by decide) h.out
  exact fun _ _ he => Nat.pow_le_pow_right hp (Nat.pow_le_pow_right hp he)

theorem start (j : ℕ) : d ≤ price d j := (zero d).symm.le.trans (mono (Nat.zero_le _))

theorem large (j : ℕ) : 4 ≤ price d j := h.out.trans (start j)

theorem power (ha : a ≤ price d j) (hb : b ≤ d) : a^b ≤ price d (j+1) := by
  rw [step]
  exact (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right ((large j).trans_lt' (by decide)) hb)

theorem mul (ha : a ≤ price d j) (hb : b ≤ price d j) : a*b ≤ price d (j+1) := by
  have hp := power (a := price d j) le_rfl ((by decide : 2 ≤ 4).trans h.out)
  rw [pow_two] at hp
  exact (Nat.mul_le_mul ha hb).trans hp

theorem add (ha : a ≤ price d j) (hb : b ≤ price d j) : a+b ≤ price d (j+1) := by
  have ht := mul (d := d) (j := j) (a := 2) ((by decide : 2 ≤ 4).trans (large j)) (le_refl _)
  omega

theorem project (ha : 10^a ≤ d) (hb : b ≤ price d j) : Tests.projectCost a b ≤ price d (j+3) := by
  have ht (n : ℕ) : 2 ≤ price d n := (by decide : 2 ≤ 4).trans (large n)
  exact mul (ht _) (power (add hb (ht j)) ha)

end price

end SharpPeriods.Diagram

end

/-!
## Sign tests at elementary prices

The price of an entire quantifier block only
uses the number of coordinates before projection.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes

namespace SharpPeriods.Diagram

def Test {n : ℕ} (d j : ℕ) (p : RealSpace n → Prop) := Signs {x | p x} (price d j)

namespace Test

variable {n m d j l : ℕ} {p q : RealSpace n → Prop}

theorem of_signs {S : Set (RealSpace n)} (h : Signs S d) : Test d 0 (· ∈ S) := by
  unfold Test
  rw [price.zero]
  exact h

theorem iff (h : Test d j p) (he : ∀ x, p x ↔ q x) : Test d j q := by
  rw [← funext (fun x => propext (he x))]
  exact h

theorem copy (h : Test d j p) {f : RealSpace m → RealSpace n} (hf : Copy f) :
    Test d j (fun z => p (f z)) := Tests.pull h hf

theorem affine (h : Test d j p) {f : RealSpace m → RealSpace n} (hf : PolyMap f 1) :
    Test d j (fun z => p (f z)) := by
  have ht := Signs.pull h hf le_rfl
  rw [mul_one] at ht
  exact ht

theorem negative (h : Test d j p) : Test d j (fun z => ¬ p z) := Tests.compl h

variable [hd : Fact (4 ≤ d)]

theorem widen (h : Test d j p) (hl : j ≤ l) : Test d l p := Signs.mono h (price.mono hl)

theorem both (h : Test d j p) (g : Test d j q) : Test d (j+1) (fun z => p z ∧ q z) :=
  (Signs.inter h g).mono (price.add le_rfl le_rfl)

theorem implies (h : Test d j p) (g : Test d j q) : Test d (j+1) (fun z => p z → q z) :=
  (Tests.implies h g).mono (price.add le_rfl le_rfl)

theorem ex {P : RealSpace (n+m) → Prop} (h : Test d j P) (hm : 10^(n+m) ≤ d) :
    Test d (j+3) (fun x => ∃ y, P (Fin.append x y)) := (Tests.exBlock h).mono (price.project hm le_rfl)

theorem every {P : RealSpace (n+m) → Prop} (h : Test d j P) (hm : 10^(n+m) ≤ d) :
    Test d (j+3) (fun x => ∀ y, P (Fin.append x y)) := (Tests.allBlock h).mono (price.project hm le_rfl)

theorem eq {f g : RealSpace n → RealSpace m} (hf : Copy f) (hg : Copy g) : Test d j (fun z => f z = g z) :=
  (Tests.copy_eq hf hg).mono ((by decide : 2 ≤ 4).trans (price.large j))

theorem poly_eq {f g : RealSpace n → RealSpace m} (hf : ∀ i, Rep (fun z => f z i) 2)
    (hg : ∀ i, Rep (fun z => g z i) 2) : Test d j (fun z => f z = g z) := by
  have he : Test d j (fun z => ∀ i, f z i = g z i) :=
    (Tests.equations hf hg (by decide)).mono (price.large j)
  exact he.iff fun _ => funext_iff.symm

end Test

end SharpPeriods.Diagram

end

/-!
## Semialgebraic descriptions in varying ambient spaces

A correspondence is represented by two coordinate
maps on the same index set. To compose, identify
the shared coordinates and eliminate that block.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory

namespace SharpPeriods.Diagram

variable {X Y : Type} {n m p q d j l : ℕ}

def Trace (a : X → RealSpace n) (b : X → RealSpace m) (u : RealSpace n) (v : RealSpace m) :=
  ∃ x, a x = u ∧ b x = v

def Graph (d j : ℕ) (a : X → RealSpace n) (b : X → RealSpace m) :=
  Test d j (fun z : RealSpace (n+m) => Trace a b (initial z) (suffix z))

def join (a : X → RealSpace n) (b : X → RealSpace m) (x : X) := Fin.append (a x) (b x)

def cross (a : X → RealSpace n) (b : Y → RealSpace m) (x : X × Y) := Fin.append (a x.1) (b x.2)

theorem join_iff {s : RealSpace n} {t : RealSpace m} {z : RealSpace (n+m)} :
    Fin.append s t = z ↔ s = initial z ∧ t = suffix z := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl,rfl⟩
    exact append_split _

theorem cross_inj {a : X → RealSpace n} {b : Y → RealSpace m}
    (ha : Function.Injective a) (hb : Function.Injective b) : Function.Injective (cross a b) := by
  intro x y he
  obtain ⟨hs,ht⟩ := join_iff.mp he
  exact Prod.ext (ha (hs.trans (initial_append ..))) (hb (ht.trans (suffix_append ..)))

namespace Graph

variable {a : X → RealSpace n} {b : X → RealSpace m}

theorem read (h : Graph d j a b) {f : RealSpace p → RealSpace n} {g : RealSpace p → RealSpace m}
    (hf : Copy f) (hg : Copy g) : Test d j (fun z => Trace a b (f z) (g z)) := by
  simpa only [initial_append,suffix_append] using Test.copy h (hf.append hg)

theorem affine (h : Graph d j a b) {f : RealSpace p → RealSpace n} {g : RealSpace p → RealSpace m}
    (hf : PolyMap f 1) (hg : PolyMap g 1) : Test d j (fun z => Trace a b (f z) (g z)) := by
  simpa only [initial_append,suffix_append] using Test.affine h (hf.append hg)

theorem flip (h : Graph d j a b) : Graph d j b a :=
  (h.read (Copy.right m n) (Copy.left m n)).iff (fun _ => exists_congr fun _ => and_comm)

theorem reindex (h : Graph d j a b) {f : Y → X} (hf : Function.Surjective f) :
    Graph d j (a ∘ f) (b ∘ f) := Test.iff h (fun _ =>
    ⟨fun ⟨x,hx⟩ => by obtain ⟨y,rfl⟩ := hf x; exact ⟨y,hx⟩,fun ⟨y,hy⟩ => ⟨f y,hy⟩⟩)

variable [Fact (4 ≤ d)]

theorem widen (h : Graph d j a b) (hl : j ≤ l) : Graph d l a b := Test.widen h hl

theorem post {t : Y → RealSpace m} {s : Y → RealSpace p} {f : X → Y}
    (h : Graph d j a b) (g : Graph d j t s) (he : ∀ x, t (f x) = b x)
    (hi : Function.Injective t) (hd : 10^(n+p+m) ≤ d) :
    Graph d (j+4) a (s ∘ f) := by
  have hu := h.read ((Copy.left n p).comp (Copy.left _ m)) (Copy.right (n+p) m)
  have hv := g.read (Copy.right (n+p) m) ((Copy.right n p).comp (Copy.left _ m))
  have hh := (hu.both hv).ex hd
  refine hh.iff (fun z => ?_)
  simp only [initial_append,suffix_append]
  constructor
  · rintro ⟨v,⟨x,hx,hb⟩,y,hy,hy'⟩
    exact ⟨x,hx,(congrArg s (hi ((he x).trans (hb.trans hy.symm)))).trans hy'⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨b x,⟨x,hx,rfl⟩,f x,he x,hy⟩

theorem fork {c : X → RealSpace p} (h : Graph d j a b) (g : Graph d j a c)
    (hi : Function.Injective a) : Graph d (j+1) a (join b c) := by
  have hu := h.read (Copy.left n (m+p)) ((Copy.left m p).comp (Copy.right n (m+p)))
  have hv := g.read (Copy.left n (m+p)) ((Copy.right m p).comp (Copy.right n (m+p)))
  refine (hu.both hv).iff fun z => ?_
  constructor
  · rintro ⟨⟨x,hx,hb⟩,y,hy,hc⟩
    obtain rfl := hi (hx.trans hy.symm)
    exact ⟨x,hx,join_iff.mpr ⟨hb,hc⟩⟩
  · rintro ⟨x,hx,hb⟩
    obtain ⟨hb',hc⟩ := join_iff.mp hb
    exact ⟨⟨x,hx,hb'⟩,x,hx,hc⟩

theorem copy_of_range (h : Test d j (· ∈ range a)) {f : RealSpace n → RealSpace m} (hf : Copy f) :
    Graph d (j+1) a (f ∘ a) := by
  have ht := h.copy (Copy.left n m)
  refine (ht.both (Test.eq (hf.comp (Copy.left n m)) (Copy.right n m))).iff fun z => ?_
  exact ⟨fun ⟨⟨x,hx⟩,he⟩ => ⟨x,hx,(congrArg f hx).trans he⟩,
    fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,(congrArg f hx).symm.trans he⟩⟩

end Graph

end SharpPeriods.Diagram