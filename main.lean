import Ellipsoid.CLT

/-!
# Central limit theorem for Gaussian ellipsoid fitting

`infinite_threshold_CLT` is Theorem 1.1 on the infinite standard Gaussian
sample. The comparator uses `ellipsoid_threshold_CLT`, its equivalent
finite formulation after subtracting the full center. Both follow from
the fitting probabilities in `fitting_window`.
-/

namespace EllipsoidFitting

export CriticalCLT (surplus_CLT fitting_window infinite_threshold_CLT ellipsoid_threshold_CLT)

end EllipsoidFitting
