import roadmap.ellipsoid_clt_coefficient

/-! # Check the closed form of the one-row drift and the proposed center -/

open EllipsoidFitting.CriticalCLT

example : angularDrift / 2 = 352 / (225 * Real.pi ^ 2) := angularDrift_half
#print axioms angularDrift_half

namespace AngularCoefficient

#print axioms expansion
#print axioms drift_eq
#print axioms correction_eq
#print axioms unique_minimum
#print axioms correction_four
#print axioms center_eq

end AngularCoefficient
