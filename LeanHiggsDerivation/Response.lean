import LeanHiggsDerivation.Vacuum
namespace C19Higgs
open LeanDirac
noncomputable section

def line (c u : C3) (t : ℝ) : C3 := fun i => c i + (t : ℂ) * u i
def mixed (c u : C3) : ℝ :=
  ∑ i, 2 * ((c i).re * (u i).re + (c i).im * (u i).im)

theorem lineDensity (c u : C3) (t : ℝ) :
    density (line c u t) = density c + t * mixed c u + t^2 * density u := by
  simp only [density,line,mixed,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.normSq_apply]
  ring

/-- Exact restriction for every homogeneous direction of BOTH complex
three-vectors. The only term of degree two comes from the matter direction. -/
theorem jointExpansion (c p u : C3) (hc : density c = 361) (t : ℝ) :
    energy (line 0 p t) (line c u t) =
      361 * density p / 2 * t^2 +
      mixed c u * density p / 2 * t^3 +
      (density u * density p / 2 + density p^2/4) * t^4 +
      t^6 * (mixed c u + t*density u)^6 / (4*19^8) := by
  have zero : mixed 0 p = 0 := by simp [mixed]
  rw [energy,lineDensity,lineDensity,hc,zero,(density_zero 0).mpr rfl]
  unfold substrateRadialWell
  rw [show (361 : ℝ) + t * mixed c u + t^2 * density u - 19^2 =
      t * (mixed c u + t*density u) by ring, mul_pow]
  ring

/-- No positive quadratic response is possible in a pure uniform chi
direction, including a complex or tangential displacement. -/
theorem chiFlat (c u : C3) (hc : density c = 361) (t : ℝ) :
    energy 0 (line c u t) =
    t^6 * (mixed c u + t*density u)^6 / (4*19^8) := by
  have zero : line 0 0 t = 0 := by funext i; simp [line]
  simpa [zero, (density_zero 0).mpr rfl] using jointExpansion c 0 u hc t

/-- Exact local response of the matter mass squared to a changing background. -/
theorem modulation (c u : C3) (hc : density c = 361) (t : ℝ) :
    deriv (deriv (matter (line c u t))) 0 =
      361 + t * mixed c u + t^2 * density u := by
  rw [matterCurvature,lineDensity,hc]

/-- A common final pair at a fixed present layer determines the past. -/
theorem noExactMerge {S : Type} [Fintype S] (g : C19Lattice S)
    (dt : ℝ) (q p r : State S)
    (h : LeanGauge.advance dt (c19Bond g) p q =
      LeanGauge.advance dt (c19Bond g) r q) : p = r := by
  have e := congrArg (fun z => LeanGauge.advance dt (c19Bond g) z q) h
  simpa only [LeanGauge.advance_reverse] using e

end
end C19Higgs
