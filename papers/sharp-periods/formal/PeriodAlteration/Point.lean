module

public import PeriodAlteration.Extract

@[expose] public section

/-!
# Cost of division by a monomial
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Recording the actual center separately from the local displacement
-/

section CenteredTag

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

/-- `Point C k b f` represents the germ in centered variables `z`
by equations using the actual local parameters `b+z`. The coordinates
of the center need not belong to the coefficient palette. -/
def Point (C : Palette) (k : ℕ) (b : E) (f : E → F) := Tag C k (fun x => f (x-b)) b

variable {b : E} {a : F} {f g : E → F}

omit [Layout E] [NormedSpace ℂ E] in
theorem to_origin (b : E) : Tendsto (fun x => x-b) (𝓝 b) (𝓝 0) := by
  simpa using (show ContinuousAt (fun x => x-b) b from continuousAt_id.sub continuousAt_const).tendsto

omit [Layout E] [NormedSpace ℂ E] in
theorem from_origin (b : E) : Tendsto (fun x => b+x) (𝓝 0) (𝓝 b) := by
  simpa using (show ContinuousAt (fun x => b+x) 0 from continuousAt_const.add continuousAt_id).tendsto

theorem Point.mk (h : Tag C k f b) (he : ∀ᶠ t in 𝓝 0, f (b+t) = g t) : Point C k b g := by
  refine h.congr ?_
  filter_upwards [(to_origin b).eventually he] with t ht
  simpa using ht

theorem Point.regular (h : Point C k b f) : Regular f 0 := by
  have ha : Regular (fun x => f (x-b)) (b+0) := by simpa using (Tag.regular h)
  simpa using ha.pre (x := 0) (f := fun t : E => b+t) ((PolyMap.const _).add .identity)

theorem Point.mono (h : Point C k b f) (hk : k ≤ l) : Point C l b f := Tag.mono h hk

theorem Point.more {D : Palette} (h : Point C k b f) (hC : C.values ⊆ D.values) : Point D k b f :=
  Tag.more h hC

theorem Point.congr (h : Point C k b f) (he : f =ᶠ[𝓝 0] g) : Point C k b g :=
  Tag.congr h ((to_origin b).eventually he)

theorem Point.of_map (h : Map C k f) (b : E) : Point C k b (fun t => f (b+t)) :=
  Point.mk (h.tag b) (.of_forall fun _ => rfl)

theorem Point.unshifted (b : E) : Point C 0 b (fun t => b+t) :=
  Point.of_map Map.identity b

theorem Point.zero (b : E) : Point C 0 b (fun _ => (0 : F)) := Map.zero.tag _

theorem Point.const (b : E) {z : ℂ} (hc : z ∈ C.values) : Point C 0 b (fun _ => z) :=
  (Map.const hc).tag _

theorem Point.post {g : F → G} (hf : Point C k b f) (hg : Map C l g) :
    Point C (k+l) b (fun z => g (f z)) := Tag.post hf hg

theorem Point.tag_post {g : F → G} (hf : Point C k b f) (hg : Tag C l g (f 0)) :
    Point C (k+l) b (fun z => g (f z)) := by
  have ht : Tag C l g (f (b-b)) := by simpa using hg
  exact ht.comp (f := fun z => f (z-b)) hf

theorem Point.pre {g : F → G} (hg : Point C l a g) (hf : Point C k b (fun t => a + f t))
    (h₀ : f 0 = 0) : Point C (k+l) b (fun t => g (f t)) := by
  have ht : Tag C l (fun x => g (x-a)) (a+f 0) := by rw [h₀,add_zero]; exact hg
  simpa using hf.tag_post ht

theorem Point.pair {g : E → G} (hf : Point C k b f) (hg : Point C l b g) :
    Point C (k+l) b (fun z => (f z,g z)) := Tag.pair hf hg

theorem Point.add (hf : Point C k b f) (hg : Point C l b g) :
    Point C (k+l+1) b (fun z => f z + g z) := (hf.pair hg).post (Map.fst.add .snd)

theorem Point.sub (hf : Point C k b f) (hg : Point C l b g) :
    Point C (k+l+2) b (fun z => f z - g z) := (hf.pair hg).post (Map.fst.sub .snd)

theorem Point.mul {f g : E → ℂ} (hf : Point C k b f) (hg : Point C l b g) :
    Point C (k+l+1) b (fun z => f z * g z) := (hf.pair hg).post (Map.fst.mul .snd)

theorem Point.coord (h : Point C k b f) (i : Fin (dim F)) :
    Point C k b (fun z => atCoord i (f z)) := h.post (Map.var i)

theorem Point.sum {I : Type*} (s : Finset I) {f : I → E → F} (hf : ∀ i ∈ s, Point C k b (f i)) :
    Point C (s.card*(k+1)) b (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Point.zero (C := C) (F := F) b
  | @insert i s h ih =>
    simp_rw [Finset.sum_insert h,Finset.card_insert_of_notMem h,Nat.succ_mul]
    have he := (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact he.mono (by omega)

theorem Point.vector {r : ℕ} {v : E → Space r} (h : ∀ i, Point C k b (fun z => v z i)) :
    Point C (r*(k+2)) b v := by
  have he : v = fun t => ∑ i, v t i • (Pi.single i 1 : Space r) := by
    ext t j; simp [Pi.single_apply]
  have hh (i : Fin r) : Point C (k+1) b (fun t => v t i • (Pi.single i 1 : Space r)) :=
    (h i).post (Map.identity.smul (Map.single i))
  rw [he]
  simpa [Nat.add_assoc] using Point.sum Finset.univ (fun i _ => hh i)

end Circuit

end CenteredTag

/-!
## Which variables can occur in the local monomial
-/

section Marks

namespace Circuit

variable {n k l : ℕ} {b : Space n} {e p : Exp n} {f g : Space n → ℂ}

def Fits (b : Space n) (e : Exp n) := ∀ i, b i ≠ 0 → e i = 0

theorem Fits.zero (b : Space n) : Fits b 0 := fun _ _ => rfl

theorem Fits.pow (h : Fits b e) (k : ℕ) : Fits b (fun i => e i*k) := by
  intro i hi; simp [h i hi]

theorem Fits.mono (h : Fits b e) (he : p ≤ e) : Fits b p :=
  fun i hi => Nat.eq_zero_of_le_zero ((he i).trans_eq (h i hi))

theorem Fits.mark (h : Fits b e) {i : Fin n} (hi : e i ≠ 0) : b i = 0 :=
  by_contra fun hm => hi (h i hm)

theorem Fits.apply (h : Fits b e) (x : Space n) : mon e (b+x) = mon e x := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : b i = 0
  · simp [hi]
  simp [h i hi]

def Keeps (b : Space n) (f : Space n → ℂ) :=
  ∀ i, b i ≠ 0 → ¬ Null (fun t => f (wipe i t)) 0

theorem Keeps.congr (h : Keeps b f) (he : f =ᶠ[𝓝 0] g) : Keeps b g := by
  intro i hi hz
  apply h i hi
  filter_upwards [(wipe_cont i).eventually he,hz] with t ht hh
  exact ht.trans hh

theorem Keeps.fits (h : Keeps b f) {u : Space n → ℂ}
    (he : ∀ᶠ t in 𝓝 0, f t = mon e t*u t) : Fits b e := by
  intro i hi
  by_contra hn
  apply h i hi
  filter_upwards [(wipe_cont i).eventually he] with t ht
  rw [ht,mon_vanish hn (axis_wipe i t),zero_mul]

theorem Keeps.unit (h : f 0 ≠ 0) : Keeps b f :=
  fun i _ => nonzero_of_value (by simpa using h)

theorem Keeps.mon (h : Fits b e) : Keeps b (Alteration.mon e) := by
  intro i hi
  simpa only [mon_wipe (h i hi)] using mon_nonzero e

theorem Keeps.mul (h : Keeps b f) (h' : Keeps b g) (hf : Regular f 0) (hg : Regular g 0) :
    Keeps b (fun t => f t*g t) := fun i hi => nonzero_mul (hf.wiped i) (hg.wiped i) (h i hi) (h' i hi)

theorem Keeps.factor (h : Keeps b (fun t => f t*g t)) : Keeps b f := by
  intro i hi hz
  apply h i hi
  filter_upwards [hz] with t ht
  simp only [ht,zero_mul]

def Marked (b : Space n) (k : ℕ) (f : Space n → ℂ) := Bounded k f ∧ Keeps b f

theorem marked {u : Space n → ℂ} (h : Fits b e) (he : degree e ≤ k)
    (hu : Regular u 0) (hn : u 0 ≠ 0) (hh : ∀ᶠ t in 𝓝 0, f t = mon e t*u t) : Marked b k f :=
  ⟨bounded he hu hn hh,((Keeps.mon h).mul (.unit hn) (mon_regular _ _) hu).congr
    (show f =ᶠ[𝓝 0] fun t => mon e t*u t from hh).symm⟩

theorem Marked.unit (hf : Regular f 0) (hn : f 0 ≠ 0) : Marked b 0 f :=
  ⟨.unit hf hn,.unit hn⟩

theorem Marked.mon (h : Fits b e) : Marked b (degree e) (Alteration.mon e) := ⟨.mon e,.mon h⟩

theorem Marked.mono (h : Marked b k f) (hk : k ≤ l) : Marked b l f := ⟨h.1.mono hk,h.2⟩

theorem Marked.congr (h : Marked b k f) (he : f =ᶠ[𝓝 0] g) : Marked b k g :=
  ⟨h.1.congr he,h.2.congr he⟩

theorem Marked.mul (h : Marked b k f) (h' : Marked b l g) : Marked b (k+l) (fun x => f x*g x) :=
  ⟨h.1.mul h'.1,h.2.mul h'.2 h.1.1.regular h'.1.1.regular⟩

theorem Marked.factor (h : Marked b k (fun t => f t*g t)) (hf : Regular f 0) (hg : Regular g 0) :
    Marked b k f := ⟨h.1.factor hf hg,h.2.factor⟩

theorem Marked.data (h : Marked b k f) : ∃ A : Term f, degree A.e ≤ k ∧ Fits b A.e := by
  obtain ⟨A⟩ := h.1.1.term
  exact ⟨A,h.1.degree A.regular A.nonzero A.eqn,h.2.fits A.eqn⟩

end Circuit

end Marks

/-!
## Cost of division by a monomial
-/

section OrderQuotient

namespace Circuit

variable {n k : ℕ} {C : Palette} {b : Space n} {e : Exp n} {f g : Space n → ℂ}

theorem Point.mon (h : Fits b e) : Point C (degree e+n) b (Alteration.mon e) :=
  (Point.of_map (Map.mon e) b).congr (.of_forall (h.apply))

theorem Point.divide {i : Fin n} (hf : Point C k b f) (hg : Regular g 0)
    (hi : b i = 0) (he : ∀ᶠ t in 𝓝 0, f t = t i * g t) : Point C (3*k) b g := by
  have hh : Regular (fun t => g (t-b)) b := by
    have hr : Regular g (b-b) := by simpa using hg
    exact hr.pre (f := fun t : Space n => t-b) (PolyMap.identity.sub (.const _))
  apply Tag.divide hf hh hi
  filter_upwards [(to_origin b).eventually he] with t ht
  simpa [hi] using ht

theorem Point.divide_mon (hf : Point C k b f) (hg : Regular g 0)
    (he : Fits b e) (h : ∀ᶠ t in 𝓝 0, f t = Alteration.mon e t * g t) :
    Point C (3^degree e*k) b g := by
  generalize hd : degree e = d
  induction d using Nat.strong_induction_on generalizing e f k with
  | h d ih =>
    by_cases hz : e = 0
    · subst e
      subst d
      simp only [mon_zero,one_mul] at h
      simpa [degree] using hf.congr h
    obtain ⟨i,p,hp⟩ := split_exp hz
    have hi : b i = 0 := he.mark (by simp [hp])
    have he' : Fits b p := he.mono (by rw [hp]; exact fun _ => Nat.le_add_left ..)
    let v t := Alteration.mon p t * g t
    have hu : Point C (3*k) b v := by
      refine hf.divide ((mon_regular _ _).mul hg) hi ?_
      filter_upwards [h] with t ht
      simp only [v,ht,hp,mon_add,mon_single,mul_assoc]
    rw [hp,degree_step] at hd
    have hv := ih (degree p) (by omega) hu he' (.of_forall fun _ => rfl) rfl
    simpa only [← hd,Nat.one_add,pow_succ,mul_assoc] using hv

end Circuit

end OrderQuotient

end
end SharpPeriods.Alteration
