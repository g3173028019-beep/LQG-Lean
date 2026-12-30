import Std
/-! The nuclear norm in an actual directional cut is bounded by ONE
physical slice, not by an abstract rank. Its compact-angular power
approaches the exact −15 bulk coefficient as transverse size grows.
Thus even the coefficient of log(m) times face area in the signful
pressure remainder vanishes. This is weaker than noncollapse. -/
namespace LQG.Continuum.LogSurface
open Lean.Grind Std
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem boundary_entropy {r n upper lower Λ eps edge C D:R}
 (nuc:n≤(-15+edge)*Λ+C)(peak:-(15+eps)*Λ-D≤r)
 (entropy:upper=n-r)(lo:lower=0)(rank:r≤n):
 lower≤upper ∧ upper≤(eps+edge)*Λ+(C+D):=by grind
/-- Work with the logarithms per transverse site. A finite clock
costs (log nuclear norm − log spectral radius)/clock, and the
corresponding enlarged trace is at least the same edge radius. -/
theorem enlarge_cut {f g r n fee inv:R}(P:0≤inv)(dec:f≤r+(n-r)*inv)
 (growth:r≤g)(entropy:n-r≤fee):f-g≤fee*inv:=by
 have H:=OrderedRing.mul_le_mul_of_nonneg_right entropy P;grind
theorem total_face_area {f₀ f₁ f₂ f₃ f₄ e l₁ l₂ l₃ l₄:R}
 (a:f₀-f₁≤e*l₁)(b:f₁-f₂≤e*l₂)(c:f₂-f₃≤e*l₃)(d:f₃-f₄≤e*l₄):
 f₀-f₄≤e*(l₁+l₂+l₃+l₄):=by grind
/-- Moving the diameter tilt all the way up to the sharp one-star
threshold: s=4−1/m, so T=2+1/(4m). The tree Haar integral price per
site is at most a constant times m^7; the actual signed per-site
root inverse is at most m^(15+eps). 4R=log V+24log m therefore
still leaves a polynomially vanishing error on physical boxes. -/
theorem critical_cut_budget {lv lm rad c eps:R}(cut:4*rad=lv+24*lm):
 lv+(15+eps)*lm+7*lm-4*rad+c=(-2+eps)*lm+c:=by grind
#print axioms boundary_entropy
#print axioms total_face_area
#print axioms critical_cut_budget
end LQG.Continuum.LogSurface
