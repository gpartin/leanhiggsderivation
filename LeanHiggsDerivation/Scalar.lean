import LeanHiggsDerivation.Root
import LeanHiggsDerivation.Vacuum
import KleinGordonFormal.Core.KleinGordon005Operator

/-! The KG result uses real pairs for complex coordinates. Adapt the onsite
energy and identify the mass coefficient on the selected branch. -/
namespace C19Higgs
noncomputable section
open KleinGordonFormal

def pairC (z : ℝ × ℝ) : ℂ := ⟨z.1,z.2⟩
def asVector (u : C3 ℝ) : LeanDirac.C3 := ![pairC u.a,pairC u.b,pairC u.c]

theorem vectorDensity (u : C3 ℝ) : LeanDirac.density (asVector u) = rho u := by
  simp [LeanDirac.density,Fin.sum_univ_three,asVector,pairC,Complex.normSq_apply,
    rho,pairNorm,square]

theorem onsiteAgreement (u : Cell ℝ) :
    onsite (RingHom.id ℝ) u = energy (asVector u.psi) (asVector u.chi) := by
  simp only [onsite,energy,vectorDensity,LeanDirac.substrateRadialWell,
    square,chi0,RingHom.id_apply]
  ring

theorem transverse (u : Site → ℝ × ℝ) :
    tangentAcceleration (fun _ => vacuumCell 19) (polarization ∘ u)
      (fun x => polarization (scalarForce 19 (fun y => (u y).1) x,
        scalarForce 19 (fun y => (u y).2) x)) :=
  scalar_tangent 19 u

/-- Replace the imported mass coefficient by the actual second derivative
of the matter slice. Also report the independent radial curvature. -/
theorem massIdentification (c : LeanDirac.C3) (hc : LeanDirac.density c = 361)
    (ms : List ModeSpec) (t x y z : ℝ) :
    kgOperator speedSq (deriv (deriv (matter c)) 0) (waveSum ms) t x y z = 0 ∧
    deriv (deriv V) 19 = 0 ∧ deriv (deriv (matter c)) 0 = 361 := by
  rw [matterCurvature,hc]
  refine ⟨?_,center_and_vacuum.2.2.2,rfl⟩
  have h : square chi0 = 361 := by norm_num [square,chi0]
  rw [← h]
  exact derived_waves_solve_KG ms t x y z

end
end C19Higgs
