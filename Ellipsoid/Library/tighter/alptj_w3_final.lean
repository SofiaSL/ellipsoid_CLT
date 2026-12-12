import Mathlib
import Ellipsoid.Library.tighter.alptj_w1_l9
import Ellipsoid.Library.tighter.alptj_w1_netexists
import Ellipsoid.Library.tighter.alptj_w3_52

/-! # ALPTJ Theorem 5.1 (5.1), r = 1, unconditional (W3) -/

namespace EllipsoidFitting.TighterWindow

/-- **ALPTJ (5.2), r = 1**, unconditional. -/
theorem alptj52 : ALPTJ52 := alptj52_of_netExists alptjNetExists

/-- **ALPTJ Theorem 5.1 (5.1), r = 1, centered form**, unconditional. -/
theorem alptj51c : ALPTJ51c := alptj51c_of_alptj52 alptj52

end EllipsoidFitting.TighterWindow
