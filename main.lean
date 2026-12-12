import Ellipsoid.CLT

/-!
# Central limit theorem for Gaussian ellipsoid fitting

`EllipsoidFitting.ellipsoid_threshold_CLT` gives the Gaussian limit of the
largest fitting prefix, centered at d(d+1)/4 − 352d/(225π²) and divided by d.
The proof is in `Ellipsoid.CLT`.
-/

namespace EllipsoidFitting

export CriticalCLT (ellipsoid_threshold_CLT)

end EllipsoidFitting
