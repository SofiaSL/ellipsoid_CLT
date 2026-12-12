# From a section of the cone to an ellipsoid

The [CLT proof](critical-clt.md) rescales the points to $g_i=\sqrt d\,v_i$.
At the end of the construction it needs a matrix fitting the original
points. The cap used during the construction makes that step explicit.

Let $d>4$, $c=1-4/d$, and suppose $X$ is a nonzero positive semidefinite
matrix such that
$$
dX\preceq10\operatorname{tr}(X)I,\qquad
g_i^\top Xg_i=c\operatorname{tr}(X)\quad (i\le m).
$$

The trace is positive. Dividing by it yields a trace-one witness
$Y=X/\operatorname{tr}(X)$ with $dY\preceq10I$. Conversely any such witness
is nonzero and belongs to the section. This equivalence is
[`cappedFit_iff_nonzero_section`](../roadmap/ellipsoid_clt_capped.lean).

Set $\Lambda=dY/c$. Then $\Lambda\succeq0$ and
$v_i^\top\Lambda v_i=g_i^\top Yg_i/c=1$. A successful capped construction
therefore gives a fit for the original sample.

For the converse probability bound the proof must consider witnesses of
every trace and operator norm. The [exclusion argument](overview.md#excluding-a-fit)
does this by comparing nearby levels on the same sample and bounding the
effect of removing the cap.
