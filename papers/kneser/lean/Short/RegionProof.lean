import Short.RegionStatement
import Short.TilingSeed
import Short.TilingTheorem
import Short.TetrationGrowth

noncomputable section
namespace Short.Kneser

/-- Only a local holomorphic input is needed. The two real functions,
the inverse graph and the o-minimality conclusion are obtained in Lean. -/
theorem region_reduction (hc : ClassicalTheorem) : RegionTheorem := by
  intro L F h
  obtain ⟨hL,hp,hπ,hF,hi,hn,hr,he⟩ := h
  let pt : IsUpperFixed L := ⟨hL,hp,hπ⟩
  obtain ⟨A,hA,heq⟩ := initialData_of_initialRegion pt hF hi hn hr
    (fun z hz hw => he z hw (hz.2.trans_eq pt.radius.symm))
  have ha := (spec_iff A).mp (hA.spec)
  let T := tetration A
  have ht : ∀ t : ℝ, -2 < t → T (t+1) = Real.exp (T t) :=
    fun _ h => ha.tetration_add_one h
  obtain ⟨heG,ho,ho'⟩ := hc.2 A T hA ha.tetration_abel
  exact ⟨A,T,heq,hA,ha.tetration_abel,heG,ha.tetration_zero,ht,
    fun _ h => ⟨ha.tetration_analytic h,ha.tetration_deriv_pos h⟩,
    fun t h => by simp [T,tetration,not_lt_of_ge h],
    fun n _ h => tetration_growth ht n h, ho, ho'⟩

end Short.Kneser
