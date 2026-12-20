import C19Core.Step
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Uniform-sector comparison of the V3.7 substrate action with a quartic.
The comparator is used solely in the last theorems. All energies are native. -/
open LeanDirac
noncomputable section
namespace C19Higgs

variable {S : Type} [Fintype S]

def uniform (p c : C3) : State S := ⟨fun _ => p, fun _ => c⟩
def motion (p c : C3) : Velocity S := ⟨fun _ => p, fun _ => c⟩
def energy (p c : C3) : ℝ :=
  substrateRadialWell 19 (density c) + density c * density p / 2 + density p ^ 2 / 4

theorem uniformU (g : C19Lattice S) (p c : C3) :
    substrateC19Potential 19 (uniform p c) g = (Fintype.card S : ℝ) * energy p c := by
  have dz : density 0 = 0 := by simp [density]
  have same (v : C3) : difference v v = 0 := by funext k; simp [difference]
  simp [substrateC19Potential,substratePotential,substrateSitePotential,uniform,
    exteriorAreaBond,substrateChiSpringBond,same,dz,energy]
  ring

theorem action (g : C19Lattice S) (p c v w : C3) :
    substrateC19Lagrangian 19 1 (uniform p c) (motion v w) g =
      (Fintype.card S : ℝ) * ((density v + density w)/2 - energy p c) := by
  change kinetic 1 (motion v w : Velocity S) - substrateC19Potential 19 (uniform p c) g = _
  rw [uniformU]
  simp [kinetic,motion]
  ring

theorem nonneg (v : C3) : 0 ≤ density v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

theorem density_zero (v : C3) : density v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have le : Complex.normSq (v i) ≤ density v :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
    have z := le_antisymm (le.trans h.le) (Complex.normSq_nonneg _)
    simpa using z
  · rintro rfl
    simp [density]

theorem wellZero (p c : C3) : energy p c = 0 ↔ p = 0 ∧ density c = 361 := by
  have h : 0 ≤ substrateRadialWell 19 (density c) := by
    unfold substrateRadialWell
    positivity
  have m : 0 ≤ density c * density p / 2 :=
    div_nonneg (mul_nonneg (nonneg c) (nonneg p)) (by norm_num)
  constructor
  · unfold energy
    intro z
    have u : density p = 0 := by nlinarith [sq_nonneg (density p)]
    have w : substrateRadialWell 19 (density c) = 0 := by rw [u] at z; simpa using z
    norm_num [substrateRadialWell] at w
    exact ⟨(density_zero p).mp u,by linarith⟩
  · rintro ⟨rfl,hc⟩
    norm_num [energy,substrateRadialWell,hc,(density_zero 0).mpr rfl]

def axis (x : ℝ) : C3 := ![(x:ℂ),0,0]
theorem axisNorm (x : ℝ) : density (axis x) = x^2 := by
  simp [axis,density,Fin.sum_univ_succ,Complex.normSq_apply,pow_two]

/-- Complete classification among uniform configurations, compared to
every competitor including nonuniform states. -/
theorem minima [Nonempty S] (g : C19Lattice S) (p c : C3) :
    (∀ q : State S, substrateC19Potential 19 (uniform p c) g ≤ substrateC19Potential 19 q g)
      ↔ p = 0 ∧ density c = 361 := by
  have lo (q : State S) : 0 ≤ substrateC19Potential 19 q g :=
    substrate_potential_nonnegative 19 q (c19Bond g) (by norm_num)
      (fun e => (c19_weight_positive e.2).le)
  have ref : energy 0 (axis 19) = 0 := (wellZero _ _).mpr ⟨rfl,by norm_num [axisNorm]⟩
  constructor
  · intro h
    have up := h (uniform 0 (axis 19))
    rw [uniformU,uniformU,ref,mul_zero] at up
    have low := lo (uniform p c)
    rw [uniformU] at low
    have z := le_antisymm up low
    exact (wellZero _ _).mp ((mul_eq_zero.mp z).resolve_left (by positivity))
  · intro eq q
    rw [uniformU,(wellZero _ _).mpr eq,mul_zero]
    exact lo q

theorem phase (p c : C3) (z : ℂ) (unit : Complex.normSq z = 1) :
    energy p (fun i => z * c i) = energy p c := by
  simp [energy,density,map_mul,unit]

theorem symmetryChoice (p : C3) :
    energy p (axis 19) = energy p (axis (-19)) ∧ axis 19 ≠ axis (-19) := by
  constructor
  · norm_num [energy,axisNorm]
  · intro h
    have e := congrFun h 0
    norm_num [axis] at e

def V (r : ℝ) := energy 0 (axis r)
theorem profile (r : ℝ) :
    V r = (r^2 - 361)^6 / (4 * 19^8) := by
  norm_num [V,energy,axisNorm,substrateRadialWell,(density_zero 0).mpr rfl]

theorem trough (r : ℝ) :
    V (19+r) = r^6 * (38+r)^6 / (4*19^8) := by
  rw [profile,show (19+r)^2 - 361 = r*(38+r) by ring,mul_pow]

theorem hill (r : ℝ) (h : 0 < r^2) (u : r^2 < 361) : V r < V 0 := by
  rw [profile,profile]
  have k := pow_lt_pow_left₀ (show 361-r^2 < 361 by linarith)
    (show 0 ≤ 361-r^2 by linarith) (by decide : (6:ℕ) ≠ 0)
  apply div_lt_div_of_pos_right _ (by norm_num)
  linarith only [k]

/-- Exact small-field expansion with a remainder, not a new action. -/
theorem quarticPart (r : ℝ) :
    V r = V 0 - 1083/2*r^2 + 15/4*r^4 +
      r^6 * (r^6 - 6*361*r^4 + 15*361^2*r^2 - 20*361^3) / (4*19^8) := by
  rw [profile,profile]
  ring

theorem slope (r : ℝ) : deriv V r = 3*r*(r^2-361)^5/19^8 := by
  have h := ((((hasDerivAt_id' r).pow 2).sub_const 361).pow 6).div_const (4*19^8)
  apply HasDerivAt.deriv
  rw [show V = fun x : ℝ => (x^2-361)^6/(4*19^8) by funext x; exact profile x]
  convert h using 1
  norm_num [Pi.pow_apply]
  ring

theorem curvature (r : ℝ) :
    deriv (deriv V) r =
      (3*(r^2-361)^5 + 30*r^2*(r^2-361)^4)/19^8 := by
  rw [show deriv V = fun x : ℝ => 3*x*(x^2-361)^5/19^8 by funext x; exact slope x]
  have h := (((hasDerivAt_id' r).const_mul 3).mul
    ((((hasDerivAt_id' r).pow 2).sub_const 361).pow 5)).div_const (19^8)
  apply HasDerivAt.deriv
  convert h using 1
  norm_num [Pi.pow_apply]
  ring

theorem center_and_vacuum :
    deriv V 0 = 0 ∧ deriv (deriv V) 0 = -1083 ∧
    deriv V 19 = 0 ∧ deriv (deriv V) 19 = 0 := by
  norm_num [curvature,slope]

def matter (c : C3) (x : ℝ) := energy (axis x) c

theorem matterProfile (c : C3) (x : ℝ) :
    matter c x = substrateRadialWell 19 (density c) +
       density c * x^2 / 2 + x^4/4 := by
  rw [matter,energy,axisNorm]
  ring

theorem matterSlope (c : C3) (x : ℝ) :
    deriv (matter c) x = density c * x + x^3 := by
  have h := (((((hasDerivAt_id' x).pow 2).const_mul (density c)).div_const 2).const_add
    (substrateRadialWell 19 (density c))).add (((hasDerivAt_id' x).pow 4).div_const 4)
  rw [show matter c = fun t : ℝ => substrateRadialWell 19 (density c) +
      density c*t^2/2 + t^4/4 by funext t; exact matterProfile c t]
  apply HasDerivAt.deriv
  convert h using 1
  norm_num [Pi.pow_apply]
  ring

theorem matterCurvature (c : C3) :
    deriv (deriv (matter c)) 0 = density c := by
  rw [show deriv (matter c) = fun t : ℝ => density c*t+t^3 by
    funext t; exact matterSlope c t]
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (density c)).add
    ((hasDerivAt_id' (0 : ℝ)).pow 3)
  apply HasDerivAt.deriv
  convert h using 1
  norm_num [Pi.pow_apply]

theorem gap (c : C3) (hc : density c = 361) :
    deriv (deriv (matter 0)) 0 = 0 ∧
    deriv (deriv (matter c)) 0 = 19^2 ∧
    Real.sqrt (deriv (deriv (matter c)) 0) = 19 := by
  rw [matterCurvature,matterCurvature,hc]
  norm_num [density_zero,show Real.sqrt 361 = 19 by
    rw [show (361:ℝ) = 19^2 by norm_num,Real.sqrt_sq (by norm_num)]]

/-- Even allowing an energy offset and arbitrary signed coefficients. -/
theorem noExactQuartic (offset a b : ℝ) :
    ¬ ∀ r : ℝ, V r = offset - a*r^2 + b*r^4 := by
  intro h
  have p := h 0
  have q := h 19
  have u := h 38
  have w := h 57
  norm_num [profile] at p q u w
  linarith


/-- The unperturbed central state is fixed by the full centered update. -/
theorem exactTop (g : C19Lattice S) (dt : ℝ) :
    LeanGauge.advance dt (c19Bond g) (uniform 0 0) (uniform 0 0) =
      uniform 0 0 := by
  have h (d : State S) :
      substratePotentialFirstVariation 19 (uniform 0 0) d (c19Bond g) = 0 := by
    simp [substratePotentialFirstVariation,substrateSitePotentialFirstVariation,
      substrateRadialWellFirstVariation,substrateChiSpringBondFirstVariation,
      exteriorAreaBondFirstVariation,chiBondDifference,bondAreaDifference,
      uniform,density,c3RealPair,difference]
  have z (v : ℂ → State S) :
      LeanGauge.force (uniform 0 0) (c19Bond g) v = 0 := by
    apply Complex.ext <;> simp [LeanGauge.force,h]
  unfold LeanGauge.advance
  dsimp only [LeanGauge.acceleration]
  simp only [z,mul_zero,add_zero]
  simp [uniform]
  rfl

/-- Standard quartic written in completed-square form. The curvature
at its chosen nonzero minimum is strictly positive. -/
def quartic (b v off x : ℝ) := off + b*(x^2-v^2)^2

theorem stdSlope (b v off x : ℝ) :
    deriv (quartic b v off) x = 4*b*x*(x^2-v^2) := by
  have h := (((((hasDerivAt_id' x).pow 2).sub_const (v^2)).pow 2).const_mul b).const_add off
  unfold quartic
  apply HasDerivAt.deriv
  convert h using 1
  norm_num [Pi.pow_apply]
  ring

theorem contrast (b v off : ℝ) (hb : 0 < b) (hv : 0 < v) :
    deriv (deriv V) 19 < deriv (deriv (quartic b v off)) v := by
  rw [center_and_vacuum.2.2.2, show deriv (quartic b v off) =
    fun x => 4*b*x*(x^2-v^2) by funext x; exact stdSlope b v off x]
  have h := (((hasDerivAt_id' v).const_mul (4*b)).mul
    (((hasDerivAt_id' v).pow 2).sub_const (v^2)))
  have d : deriv (fun x : ℝ => 4*b*x*(x^2-v^2)) v = 8*b*v^2 := by
    apply HasDerivAt.deriv
    convert h using 1
    norm_num [Pi.pow_apply]
    ring
  rw [d]
  positivity

def flip (q : State S) : State S := ⟨q.psi,fun i => -q.chi i⟩
def flipV (v : Velocity S) : Velocity S := ⟨v.psiDot,fun i => -v.chiDot i⟩

theorem symmetry (g : C19Lattice S) (q : State S) (v : Velocity S) :
    substrateC19Lagrangian 19 1 (flip q) (flipV v) g =
    substrateC19Lagrangian 19 1 q v g := by
  have negD (u : C3) : density (-u) = density u := by simp [density]
  have negW (u w : C3) : wedge (-u) w = -wedge u w := by
    funext i
    fin_cases i <;> simp [wedge] <;> ring
  have negB (u w : C3) : difference (-u) (-w) = -difference u w := by
    funext i
    simp [difference]
    ring
  simp only [substrateC19Lagrangian,substrateLagrangian,kinetic,substratePotential,
    substrateSitePotential,exteriorAreaBond,substrateChiSpringBond,
    flip,flipV,negW,negB,negD]


end C19Higgs
end
