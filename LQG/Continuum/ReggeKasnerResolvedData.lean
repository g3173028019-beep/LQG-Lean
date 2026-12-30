import LQG.Continuum.ReggeKasnerInitialBracket
import LQG.Continuum.ReggeKasnerPhysicalAngles
import Mathlib.Topology.Order.IntermediateValue
/-! Real attachment of the all-resolution, exact timelike-strut initial
condition on a nonflat Kasner torus. Bracket endpoints are genuine
rational certified bounds at each n; the answer is not a fit to an
unconstrained trajectory. Pinned Mathlib source only after reset. -/
noncomputable section
namespace LQG.Continuum.KasnerPhysical
open Real Set
def disk (m a:ℝ):ℝ:=1-(a^2+(2/3:ℝ)^2)/(4*m)
def measured (m a:ℝ):ℝ:=
 4*m/√(disk m a)*arctan ((a*(2/3))/(4*m*√(disk m a)))
def centerLow (m:ℝ):ℝ:=1/3+1/(36*m)
def centerHigh (m:ℝ):ℝ:=centerLow m+1/(144*m^2)

private theorem atan_lower (x:ℝ)(xp:0≤x):x-x^3/3≤arctan x:=by
 let f:ℝ→ℝ:=fun t=>arctan t-t+t^3/3
 have D(t:ℝ):HasDerivAt f (t^4/(1+t^2)) t:=by
   have A:=((hasDerivAt_arctan t).sub (hasDerivAt_id t)).add (((hasDerivAt_id t).pow 3).div_const 3)
   convert A using 1 <;> simp [f] <;> field_simp [show 1+t^2≠0 by positivity] <;> ring
 have M:=monotone_of_hasDerivAt_nonneg D (fun t=>by positivity)
 have H:=M xp
 simp only [f,Real.arctan_zero,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_div,add_zero] at H
 linarith

theorem rough_enclosure {m a:ℝ}(mp:0<m)(ap:0≤a)(D:0<disk m a):
 let y:=a*(2/3:ℝ)
 let d:=disk m a
 y/d*(1-y^2/(48*m^2*d))≤measured m a ∧ measured m a≤y/d:=by
 let r:=√(disk m a)
 have rp:0<r:=sqrt_pos.mpr D
 have ss:r^2=disk m a:=sq_sqrt D.le
 let y:=a*(2/3:ℝ)
 let z:=y/(4*m*r)
 have zp:0≤z:=by dsimp [z,y];positivity
 have P:0≤4*m/r:=by positivity
 have H:=mul_le_mul_of_nonneg_left (atan_lower z zp) P
 have U:=mul_le_mul_of_nonneg_left (Real.arctan_le_self zp) P
 change y/_*(1-y^2/(48*m^2*disk m a))≤4*m/r*arctan z ∧
   4*m/r*arctan z≤y/disk m a
 constructor
 · apply le_trans _ H
   dsimp only [z];rw [←ss]
   field_simp [mp.ne',rp.ne'];ring_nf;exact le_rfl
 · apply U.trans;dsimp only [z];rw [←ss]
   field_simp [mp.ne',rp.ne'];ring_nf;exact le_rfl

theorem rational_enclosure {m p q:ℝ}(mp:0<m)(pp:0<p)(qp:0<q)
 (dd:0<KasnerInitial.disc m p q):
 let d:=KasnerInitial.disc m p q
 8*p*q*(3*m*d-p^2)/d^2≤measured m (p/q) ∧
 measured m (p/q)≤24*m*p*q/d:=by
 have D:disk m (p/q)=KasnerInitial.disc m p q/(36*m*q^2):=by
   unfold disk KasnerInitial.disc;field_simp;ring
 have posD:0<disk m (p/q):=by rw [D];positivity
 obtain ⟨A,B⟩:=rough_enclosure mp (div_nonneg pp.le qp.le) posD
 dsimp only at A B ⊢
 rw [D] at A B
 constructor
 · apply le_trans _ A
   apply le_of_eq;field_simp [mp.ne',qp.ne',dd.ne'];ring
 · apply B.trans;apply le_of_eq;field_simp [mp.ne',qp.ne',dd.ne'];ring

theorem measured_increases {m:ℝ}(M:1≤m):
 StrictMonoOn (measured m) (Icc 0 (2/3:ℝ)):=by
 intro a ha b hb lt
 have mp:0<m:=by linarith
 have pd (t:ℝ)(ht:t∈Icc 0 (2/3:ℝ)):0<disk m t:=by
   rcases ht with ⟨t0,t1⟩
   unfold disk
   have q:t^2≤(2/3:ℝ)^2:=by nlinarith [(show 0≤((2/3:ℝ)-t)*((2/3:ℝ)+t) from mul_nonneg (by linarith) (by linarith))]
   apply sub_pos.mpr;apply (div_lt_iff₀ (by positivity)).mpr;linarith
 have rA:=sqrt_pos.mpr (pd a ha)
 have rB:=sqrt_pos.mpr (pd b hb)
 have w:√(disk m b)≤√(disk m a):=by
   apply sqrt_le_sqrt;unfold disk;apply sub_le_sub_left;apply div_le_div_of_nonneg_right _ (by positivity)
   nlinarith [show 0≤(b-a)*(b+a) from mul_nonneg (by linarith) (by linarith [ha.1,hb.1])]
 have ia:0≤a*(2/3:ℝ)/(4*m*√(disk m a)):=by apply div_nonneg <;> first | positivity | nlinarith [ha.1]
 have D:a*(2/3:ℝ)/(4*m*√(disk m a)) < b*(2/3:ℝ)/(4*m*√(disk m b)):=by
   apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
   have E:=mul_le_mul_of_nonneg_left w (show 0≤a*(2/3:ℝ)*(4*m) from by first | positivity | nlinarith [ha.1])
   have F:=mul_lt_mul_of_pos_right lt (show 0 < (2/3:ℝ)*(4*m)*√(disk m a) from by positivity)
   nlinarith only [E,F]
 have pre:4*m/√(disk m a)≤4*m/√(disk m b):=div_le_div_of_nonneg_left (by positivity) rB w
 unfold measured
 apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right pre (Real.arctan_nonneg.mpr ia))
 exact mul_lt_mul_of_pos_left (Real.arctan_strictMono D) (by positivity)

/-- All admissible cutoffs. Existence is via IVT before any refinement
limit. The exact positive rational bracket is of order m⁻² in width. -/
theorem physical_root (M:Int)(hm:1≤M):
 let m:ℝ:=M
 ∃! a:ℝ,a∈Icc 0 (2/3:ℝ) ∧
   2*measured m a=measured m (2/3) ∧ centerLow m<a ∧ a<centerHigh m:=by
 let m:ℝ:=M
 have mp:1≤m:=by exact_mod_cast hm
 have pos:0<m:=by linarith
 let pl:=KasnerInitial.lp m
 let ql:=KasnerInitial.lq m
 let pu:=KasnerInitial.up m
 let qu:=KasnerInitial.uq m
 obtain ⟨A,B,C,D⟩:=KasnerInitial.cutoff_signs M hm
 have A':0<KasnerInitial.lowSign m:=by
   dsimp [KasnerInitial.lowSign,KasnerInitial.disc,KasnerInitial.lp,KasnerInitial.lq,m] at *;exact_mod_cast A
 have B':0<KasnerInitial.highSign m:=by
   dsimp [KasnerInitial.highSign,KasnerInitial.disc,KasnerInitial.up,KasnerInitial.uq,m] at *;exact_mod_cast B
 have C':0<KasnerInitial.disc m pl ql:=by
   unfold pl ql m;dsimp [KasnerInitial.lp,KasnerInitial.lq,KasnerInitial.disc] at C ⊢;exact_mod_cast C
 have D':0<KasnerInitial.disc m pu qu:=by
   unfold pu qu m;dsimp [KasnerInitial.up,KasnerInitial.uq,KasnerInitial.disc] at D ⊢;exact_mod_cast D
 have pe:0<pl:=by dsimp [pl,KasnerInitial.lp];positivity
 have qe:0<ql:=by dsimp [ql,KasnerInitial.lq];positivity
 have pf:0<pu:=by dsimp [pu,KasnerInitial.up];positivity
 have qf:0<qu:=by dsimp [qu,KasnerInitial.uq];positivity
 have I:pl/ql=centerLow m:=by dsimp [pl,ql,KasnerInitial.lp,KasnerInitial.lq,centerLow];field_simp;ring
 have J:pu/qu=centerHigh m:=by dsimp [pu,qu,KasnerInitial.up,KasnerInitial.uq,centerHigh,centerLow];field_simp;ring
 have d0:KasnerInitial.disc m 2 3=36*(9*m-2):=by unfold KasnerInitial.disc;ring
 have d1:0<9*m-2:=by linarith
 have X:=rational_enclosure (p:=2) (q:=3) pos (by norm_num) (by norm_num)
   (show 0<KasnerInitial.disc m 2 3 by rw [d0];positivity)
 have Y:=(rational_enclosure pos pe qe C').2
 have Z:=(rational_enclosure pos pf qf D').1
 dsimp only at X Y Z
 rw [d0] at X;rw [I] at Y;rw [J] at Z
 have L:2*measured m (centerLow m)<measured m (2/3):=by
   apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left Y (by norm_num))
   apply lt_of_lt_of_le _ X.1
   change 0<4*(27*m*(9*m-2)-1)*KasnerInitial.disc m pl ql-
     1296*m*pl*ql*(9*m-2)^2 at A'
   field_simp [C'.ne',d1.ne'];nlinarith only [A']
 have H:measured m (2/3)<2*measured m (centerHigh m):=by
   apply lt_of_le_of_lt X.2
   apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left Z (by norm_num))
   change 0<16*pu*qu*(3*m*KasnerInitial.disc m pu qu-pu^2)*(9*m-2)-
     4*m*(KasnerInitial.disc m pu qu)^2 at B'
   field_simp [D'.ne',d1.ne'];nlinarith only [B']
 have L0:0<centerLow m:=by unfold centerLow;positivity
 have LH:centerLow m<centerHigh m:=by unfold centerHigh;positivity
 have H1:centerHigh m<2/3:=by
   dsimp [centerHigh,centerLow]
   have h1:(1:ℝ)/(36*m)≤1/36:=by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
   have h2:(1:ℝ)/(144*m^2)≤1/144:=by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith [sq_nonneg (m-1)])
   linarith
 have cont:ContinuousOn (fun a=>2*measured m a) (Icc (centerLow m) (centerHigh m)):=by
   intro a ha
   have R:0<disk m a:=by
     have t0:=ha.1.trans' L0.le
     have t1:=ha.2.trans H1.le
     unfold disk;apply sub_pos.mpr;apply (div_lt_iff₀ (by positivity)).mpr
     nlinarith [show 0≤((2/3:ℝ)-a)*((2/3:ℝ)+a) from mul_nonneg (by linarith) (by linarith)]
   have rr:√(disk m a)≠0:=(sqrt_pos.mpr R).ne'
   apply ContinuousAt.continuousWithinAt
   unfold measured;fun_prop (disch:=first | assumption | positivity | exact mul_ne_zero (by positivity) rr)
 obtain ⟨a,ha,E⟩:=intermediate_value_Icc LH.le cont ⟨L.le,H.le⟩
 have A0:a∈Icc 0 (2/3:ℝ):=⟨L0.le.trans ha.1,ha.2.trans H1.le⟩
 refine ⟨a,⟨A0,E,lt_of_le_of_ne ha.1 ?_,lt_of_le_of_ne ha.2 ?_⟩,?_⟩
 · rintro rfl;linarith
 · rintro rfl;linarith
 · rintro b ⟨hb,eb,_,_⟩
   exact (measured_increases mp).injOn hb A0 (by linarith)
#print axioms rough_enclosure
#print axioms measured_increases
#print axioms physical_root
end LQG.Continuum.KasnerPhysical
