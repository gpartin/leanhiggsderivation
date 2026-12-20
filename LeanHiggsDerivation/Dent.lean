import LeanHiggsDerivation.Vacuum

/-! Test a radial dent even when a uniform matter population is present.
Derivatives are partial derivatives with matter held fixed. -/
namespace C19Higgs
open LeanDirac
noncomputable section

def loaded (p : C3) (r : ℝ) := energy p (axis r)

theorem loadedSlope (p : C3) (r : ℝ) :
    deriv (loaded p) r = 3*r*(r^2-361)^5/19^8 + r*density p := by
  have he : loaded p = fun x : ℝ =>
      (x^2-361)^6/(4*19^8) + x^2*density p/2 + density p^2/4 := by
    funext x
    norm_num [loaded,energy,axisNorm,substrateRadialWell]
  rw [he]
  have a := ((((hasDerivAt_id' r).pow 2).sub_const 361).pow 6).div_const (4*19^8)
  have b := (((hasDerivAt_id' r).pow 2).mul_const (density p)).div_const 2
  apply HasDerivAt.deriv
  convert (a.add b).add_const (density p^2/4) using 1
  norm_num [Pi.pow_apply]
  ring

theorem balance (p : C3) (r : ℝ) (hr : 0 < r) :
    deriv (loaded p) r = 0 ↔ density p = -3*(r^2-361)^5/19^8 := by
  rw [loadedSlope,show 3*r*(r^2-361)^5/19^8 + r*density p =
    r * (density p - -3*(r^2-361)^5/19^8) by ring,mul_eq_zero,
    or_iff_right hr.ne',sub_eq_zero]

theorem loadedSecond (p : C3) (r : ℝ) :
    deriv (deriv (loaded p)) r =
      (3*(r^2-361)^5 + 30*r^2*(r^2-361)^4)/19^8 + density p := by
  rw [show deriv (loaded p) = fun x : ℝ =>
    3*x*(x^2-361)^5/19^8 + x*density p by funext x; exact loadedSlope p x]
  have a := (((hasDerivAt_id' r).const_mul 3).mul
    ((((hasDerivAt_id' r).pow 2).sub_const 361).pow 5)).div_const (19^8)
  apply HasDerivAt.deriv
  convert a.add ((hasDerivAt_id' r).mul_const (density p)) using 1
  norm_num [Pi.pow_apply]
  ring

theorem loadedThird (p : C3) (r : ℝ) :
    deriv (deriv (deriv (loaded p))) r =
      (90*r*(r^2-361)^4 + 240*r^3*(r^2-361)^3)/19^8 := by
  rw [show deriv (deriv (loaded p)) = fun x : ℝ =>
    (3*(x^2-361)^5 + 30*x^2*(x^2-361)^4)/19^8 + density p by
      funext x; exact loadedSecond p x]
  have a := (hasDerivAt_id' r).pow 2
  have b := a.sub_const 361
  have d := (((b.pow 5).const_mul 3).add ((a.const_mul 30).mul (b.pow 4))).div_const (19^8)
  apply HasDerivAt.deriv
  convert d.add_const (density p) using 1
  norm_num [Pi.pow_apply]
  ring

/-- Any positive stationary dent violates the derivative ratio of a
quartic at its minimum. The depth and matter population are arbitrary. -/
theorem dentMismatch (p : C3) (r : ℝ) (hr : 0 < r) (hd : r < 19)
    (stationary : deriv (loaded p) r = 0) :
    r * deriv (deriv (deriv (loaded p))) r < 3 * deriv (deriv (loaded p)) r := by
  rw [loadedThird,loadedSecond,(balance p r hr).mp stationary]
  have pos : 0 < 240*r^4*(361-r^2)^3/19^8 := by
    have a : 0 < 361-r^2 := by nlinarith
    positivity
  linarith only [pos]

theorem quarticRatio (b v off : ℝ) :
    v * deriv (deriv (deriv (quartic b v off))) v =
    3 * deriv (deriv (quartic b v off)) v := by
  have d2 : deriv (deriv (quartic b v off)) = fun x : ℝ => 12*b*x^2-4*b*v^2 := by
    rw [show deriv (quartic b v off) = fun x => 4*b*x*(x^2-v^2) by
      funext x; exact stdSlope b v off x]
    funext x
    have d := ((hasDerivAt_id' x).const_mul (4*b)).mul
      (((hasDerivAt_id' x).pow 2).sub_const (v^2))
    apply HasDerivAt.deriv
    convert d using 1
    norm_num [Pi.pow_apply]
    ring
  rw [d2]
  have d := (((hasDerivAt_id' v).pow 2).const_mul (12*b)).sub_const (4*b*v^2)
  have hd := d.deriv
  simp only [Pi.pow_apply] at hd
  rw [hd]
  norm_num
  ring

end
end C19Higgs
