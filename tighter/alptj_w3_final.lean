import tighter.alptj_w3_52
import tighter.alptj_w1_netexists
import tighter.alptj_w1_l9

/-!
# ALPTJ Theorem 5.1 (5.1), r = 1, unconditional (W3)

`alptj52 : ALPTJ52` combines W3's assembly `alptj52_of_netExists` with W1's `alptjNetExists`.
`alptj51c : ALPTJ51c` then follows from W1's L9 `alptj51c_of_alptj52`.
-/

namespace EllipsoidFitting.TighterWindow

/-- **ALPTJ (5.2), r = 1**, unconditional. -/
theorem alptj52 : ALPTJ52 := alptj52_of_netExists alptjNetExists

/-- **ALPTJ Theorem 5.1 (5.1), r = 1, centered form**, unconditional. -/
theorem alptj51c : ALPTJ51c := alptj51c_of_alptj52 alptj52

end EllipsoidFitting.TighterWindow
