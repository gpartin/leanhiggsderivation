import C19Core.Stationarity
import C19Core.Step

/-! The stationary discrete action gives the two force equations. The last
identity ties the two field encodings together before taking any limit. -/
namespace C19Higgs
open LeanEinstein.V37Substrate LeanEinstein.Stage1
open Stage1Native (stateLine purePsiDirection pureChiDirection centeredSecondDifference
  psiMomentumPair chiMomentumPair psiEulerLagrangeForce chiEulerLagrangeForce c19Bond)
noncomputable section
variable {S : Type} [Fintype S]

theorem stationarity (g : C19Lattice S) (h : ℝ) (hh : h ≠ 0)
    (p q r : State S) :
    (∀ e : S → C3,
      HasDerivAt (fun t => twoStepAction g h p (stateLine q (purePsiDirection e) t) r) 0 0 ∧
      HasDerivAt (fun t => twoStepAction g h p (stateLine q (pureChiDirection e) t) r) 0 0) ↔
    ∀ e : S → C3,
      psiMomentumPair (centeredSecondDifference h p q r) e =
        psiEulerLagrangeForce chi0 q (c19Bond g) e - LeanEinstein.FlatClock.variationDelta g q (purePsiDirection e) ∧
      chiMomentumPair 1 (centeredSecondDifference h p q r) e =
        chiEulerLagrangeForce chi0 q (c19Bond g) e - LeanEinstein.FlatClock.variationDelta g q (pureChiDirection e) :=
  LeanEinstein.Stage1.equations_of_motion g h hh p q r

def geometry (g : C19Lattice S) : LeanDirac.C19Lattice S :=
  ⟨g.neighbor, g.neighbor_reverse⟩

theorem sameAction (g : C19Lattice S) (q : State S) (v : Velocity S) :
    action g q v = LeanDirac.substrateC19Lagrangian 19 1
      ⟨q.psi, q.chi⟩ ⟨v.psiDot, v.chiDot⟩ (geometry g) := by
  rfl

end
end C19Higgs
