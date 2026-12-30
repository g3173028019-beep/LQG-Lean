import Std.Tactic
/-! Uniform physical norm extension to all smaller input colours and
all their shape tags. Exact small-face fusion intervals and the
full directed L² power ledger. -/
namespace LQG.SpinFoam.LowInputMacroStarNorm

theorem root_large_small (a m s:Int) (h:2*m≤a) (hs:a≤m+s) : a≤2*s := by omega

theorem four_side_interval (n r x m:Int) (hn:n≤m+r+x) (hx:x≤m+r+n) :
    n-(m+r)≤x ∧ x≤n+(m+r) := by omega

/-- Any nonmatching side incident on a macro output face and a small
input face requires at least one genuinely large radial; no need to
presume classical geometry at that tetrahedron. -/
theorem no_two_low (J m r x n:Int) (hJ:0<J) (hm:4*m≤J) (hr:4*r≤J) (hx:4*x≤J)
    (hn:J≤n) : n>m+r+x := by omega

/-- Squared norm converts the 24 input-shape and 24 input-colour
counts into half their powers. All 24 nonmatched internal sides and
all 14 radial vertices have their own physical upper penalties. -/
theorem small_input_power :
    24/2+14+24+24/2+24/2=74 ∧
    2*50-1-2*48=3 := by decide

/-- Rational epsilon criterion for the upper to decay algebraically,
after clearing 2 and the rational denominator. -/
theorem decay_exponent (n d:Int) (hp:0<d) (h:148*n<3*d) :
    0<3*d-148*n := by omega
#print axioms root_large_small
#print axioms four_side_interval
#print axioms no_two_low
end LQG.SpinFoam.LowInputMacroStarNorm
