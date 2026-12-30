import LQG.Continuum.ClockFourCubePressureReadout
/-! The fixed-cutoff thermodynamic step of the double-box test, in
ordered-ring arithmetic. D_i is the *measured* pressure-density
remainder times the reference volume at dilation (1+n_i q). At fixed
cutoff D_i→0. Scale q is held fixed, no rate in the regulator is
assumed and no division or exchange of infinite limits is needed. -/
namespace LQG.Continuum.ClockPressureReadout
open Std Lean.Grind
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem nonneg4 (x:R):0≤x^4:=by
 have p:0≤(x^2)^2:=OrderedRing.sq_nonneg;grind
private theorem pos4 {x:R}(p:0<x):0<x^4:=by
 have q:=OrderedRing.mul_pos p p;have r:=OrderedRing.mul_pos q q;grind
private theorem power_volume {v:R}(p:0≤v):v^4≤(1+v)^4:=by
 have a:0≤v^2:=OrderedRing.sq_nonneg
 have b:=OrderedRing.mul_nonneg a p
 have o:0<(1:R):=OrderedRing.zero_lt_one;grind
/-- A finite observation at the larger dilated cube already gives a
lower estimate for the target cost. Here B is its measured log ratio,
M belongs to the small (q+1)-cube, and growth is four-cut Jensen. -/
theorem finite_thermo_secant {q n G D B M:R}
 (qp:0≤q)(np:0<n)(rate:0≤G-D)
 (physical:B=(1+n*q)^4*(G-D))(growth:B≤n^4*M):
 q^4*(G-D)≤M:=by
 have mult:=OrderedRing.mul_nonneg (show 0≤n by grind) qp
 have cmp:=OrderedRing.mul_le_mul_of_nonneg_right (power_volume mult) rate
 have np4:=pos4 np
 have strict:∀z:R,0<z→0<n^4*z:=fun z zp=>OrderedRing.mul_pos np4 zp
 have con:=strict (q^4*(G-D)-M);grind
/-- The only thermodynamic input is that the actual D_i becomes
arbitrarily small at this cutoff. No separate upper bound on G from
the pressure subtraction is used. -/
theorem lower_from_thermodynamic_limit (q G M:R)(n D B:Nat→R)
 (qp:0≤q)(np:∀i,0<n i)(rate:∀i,0≤G-D i)
 (balance:∀i,B i=(1+n i*q)^4*(G-D i))(grow:∀i,B i≤(n i)^4*M)
 (thermal:∀e:R,0<e→∃i,q^4*D i<e):
 q^4*G≤M:=by
 have sec(i):q^4*(G-D i)≤M:=finite_thermo_secant qp (np i) (rate i) (balance i) (grow i)
 apply Classical.byContradiction;intro h
 have gap:0<q^4*G-M:=by grind
 obtain ⟨i,E⟩:=thermal _ gap
 have b:=sec i;grind
/-- If the doubled-cube cost stays below M and the z-fold costs
are available at *one* regulator, the two measured costs bracket
the anchor without separately evaluating its normalization. -/
theorem compare_two_regulators {e a b k G J U V:R}
 (kp:0≤k)(E0:0≤e)(gap: -e≤U-V ∧ U-V≤e)
 (a0:0≤G)(b0:0≤J)(aC:G≤a)(bC:J≤b)
 (x:k^4*G≤U ∧ U≤(k+1)^4*G)(y:k^4*J≤V ∧ V≤(k+1)^4*J):
 let delta:=(k+1)^4*(G-J);
 -(e+4*(k+1)^3*b)≤delta ∧ delta≤e+4*(k+1)^3*a:=by
 have X:=four_volume_width kp a0 x.1 x.2;have Y:=four_volume_width kp b0 y.1 y.2
 have one:0<(1:R):=OrderedRing.zero_lt_one
 have base:0≤k+1:=by grind
 have b2:=OrderedRing.mul_nonneg base base
 have b3:=OrderedRing.mul_nonneg b2 base
 have coeff:0≤4*(k+1)^3:=by grind
 have ca:=OrderedRing.mul_le_mul_of_nonneg_left aC coeff
 have cb:=OrderedRing.mul_le_mul_of_nonneg_left bC coeff
 dsimp only at X Y ⊢;grind
#print axioms finite_thermo_secant
#print axioms lower_from_thermodynamic_limit
#print axioms compare_two_regulators
end LQG.Continuum.ClockPressureReadout
