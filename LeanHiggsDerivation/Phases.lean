import LeanHiggsDerivation.Vacuum

namespace C19Higgs
open LeanDirac
noncomputable section
variable {S : Type} [Fintype S]

def rot (a : ℂ) (x : C3) : C3 := fun i => a * x i

/-- Global, independent phases for the two fields. Both bond types remain live. -/
theorem phases (g : C19Lattice S) (q : State S) (v : Velocity S)
    (a b : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) :
    substrateC19Lagrangian 19 1
      ⟨fun i => rot a (q.psi i), fun i => rot b (q.chi i)⟩
      ⟨fun i => rot a (v.psiDot i), fun i => rot b (v.chiDot i)⟩ g =
    substrateC19Lagrangian 19 1 q v g := by
  have n (z : ℂ) (h : Complex.normSq z = 1) (x : C3) :
      density (rot z x) = density x := by simp [density,rot,map_mul,h]
  have w (x y : C3) : wedge (rot b x) (rot a y) = rot (b*a) (wedge x y) := by
    funext i
    fin_cases i <;> simp [rot,wedge] <;> ring
  have d (z : ℂ) (x y : C3) :
      difference (rot z x) (rot z y) = rot z (difference x y) := by
    funext i
    simp [difference,rot,mul_sub]
  have hab : Complex.normSq (b*a) = 1 := by simp [map_mul,ha,hb]
  simp only [substrateC19Lagrangian,substrateLagrangian,kinetic,substratePotential,
    substrateSitePotential,exteriorAreaBond,substrateChiSpringBond,
    w,d,n a ha,n b hb,n (b*a) hab]

end
end C19Higgs
