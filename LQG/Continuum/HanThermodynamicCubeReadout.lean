import LQG.Continuum.ClockThermodynamicPressureTrap
import LQG.Continuum.HanAbsolutePhysicalShapeWindow
import LQG.Continuum.HanPhysicalShapeNoncollapse
/-! The absolute thermodynamic counterterm is not an independent box
measurement. At each admissible cutoff first take an honest infinite
lattice volume; no exchange with the ultraviolet limit is used.
For C a reference cube and z>=2 an integer,
  (z-1)^4 log Z_comp(C) <= -log R(z C) <= z^4 log Z_comp(C).
In particular noncollapse of the pressure-free *two-box* measurement
R(2C) is equivalent to boundedness of the absolute reference.
The theorem does not assume or establish noncollapse for actual Han. -/
noncomputable section
open Real Filter Finset
open scoped Topology NNReal
namespace LQG.Continuum.HanCubeReadout
open CubeStar HanPolar HanBulk Pocket CenterResidue HanReflect
def side (k q:ℕ):ℕ:=k+(k+1)*q
def ratio (k m q:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=
 let a:=side k q;shapeRatio k a a a a m t g h
def cost (k m q:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:= -log (ratio k m q t g h)
def anchor (k m:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=log (renBox k k k k m t g h)
def rawCube (a m:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=
 rawBox (generators a a a a) (3*m+1) (t^3/4) g h
private theorem volume (k q:ℕ):
 (vbox (side k q) (side k q) (side k q) (side k q):ℝ)=
 (vbox k k k k:ℝ)*((q:ℝ)+1)^4:=by
 simp only [vbox,period,side];push_cast;ring
private theorem log_balance (k m q:ℕ)(t g:ℝ)(h:ℝ≥0)
 (rawPos:0<rawCube (side k q) m t g h):
 let a:=side k q;let V:ℝ:=vbox a a a a;let V0:ℝ:=vbox k k k k
 cost k m q t g h=((q:ℝ)+1)^4*(anchor k m t g h-
  V0*(log (rawCube a m t g h)/V-physicalPressure m t g h)):=by
 let a:=side k q
 have eq:=volume k q
 have nv:(vbox k k k k:ℝ)≠0:=by exact_mod_cast (box_cells_pos ..).ne'
 have vv:(vbox a a a a:ℝ)≠0:=by exact_mod_cast (box_cells_pos ..).ne'
 have qp:0<(q:ℝ)+1:=by positivity
 change -log (exp (-(refPressure k m t g h)*(vbox a a a a:ℝ))*rawCube a m t g h)=_
 rw [Real.log_mul (exp_pos _).ne' rawPos.ne',log_exp,refPressure]
 change -(_+_)=((q:ℝ)+1)^4*(log (renBox k k k k m t g h)-
      (vbox k k k k:ℝ)*(log (rawCube a m t g h)/(vbox a a a a:ℝ)-physicalPressure m t g h))
 change (vbox a a a a:ℝ)=_ at eq
 rw [eq];field_simp [nv,qp.ne'] <;> ring
/-- All lattice cutoffs share the certified asymptotic band, but use
their own actual unweighted even-time transfer lists and true pressure. -/
theorem finite_shape_growth {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k q n:ℕ,cost k m (q*(n+1)) t g h≤((n:ℝ)+1)^4*cost k m q t g h:=by
 filter_upwards [reference_range ht nt g hp,eventually_ge_atTop (1:ℕ)] with m range hm
 intro k q n
 let F:=fun a b c d=>shapeRatio k (k+a) (k+b) (k+c) (k+d) m t g h
 have R(a b c d):0<F a b c d ∧ F a b c d≤1:=range k _ _ _ _ (by omega) (by omega) (by omega) (by omega)
 have tp:0<t:=lt_of_lt_of_le (by norm_num [lowerT]:0<lowerT) ht.1
 have modes(a b c):∃z:ℕ,∃L:List ℝ,(∀x∈L,0≤x) ∧ ∀d,F a b c d=SpectralTail.totalPower (z+d) L:=by
   obtain ⟨L,P,M⟩:=actual_modes (k+a) (k+b) (k+c) 0 m hm tp g h (refPressure k m t g h)
   refine ⟨k+1,L,P,?_⟩;intro d
   simpa [F,shapeRatio,boxClock,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using M (k+d)
 have G:=ClockPressureReadout.four_cuts F (fun a b c d=>(R a b c d).1.le)
    (fun a b c=>(R a b c 0).2)
    (fun a b c d=>ratio_cycle k _ _ _ _ m t g h hm tp) modes ((k+1)*q) n
 have P:=Real.log_le_log (pow_pos (R _ _ _ _).1 _) G
 rw [Real.log_pow] at P
 change -log (F ((k+1)*(q*(n+1))) ((k+1)*(q*(n+1))) ((k+1)*(q*(n+1))) ((k+1)*(q*(n+1))))≤
   ((n:ℝ)+1)^4*(-log (F ((k+1)*q) ((k+1)*q) ((k+1)*q) ((k+1)*q)))
 simp only [Nat.mul_assoc] at P;push_cast at P;linarith only [P]
/-- Exact bracket, in a single physical regulator, using arbitrary
integer dilation z=q+1. Finite-volume Jensen is divided by n^4 before
taking the thermodynamic pressure along the boxes (1+nq)C, n→∞. -/
theorem readout {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k q:ℕ,0<q→
 (q:ℝ)^4*anchor k m t g h≤cost k m q t g h ∧
 cost k m q t g h≤((q:ℝ)+1)^4*anchor k m t g h:=by
 filter_upwards [finite_shape_growth ht nt g hp,physical_density_limit ht nt g hp,
  compensated_even_floor ht nt g hp,uniform_even_raw_signed ht nt g hp (ε:=1) one_pos,
  reference_range ht nt g hp] with m growth limit floor positive range
 intro k q qp
 let b:=fun n:ℕ=>side k (q*(n+1))
 have gb:Tendsto b atTop atTop:=by
   apply tendsto_atTop.mpr;intro N;filter_upwards [eventually_ge_atTop N] with n hn
   have a:n+1≤q*(n+1):=Nat.le_mul_of_pos_left _ qp
   have c:q*(n+1)≤(k+1)*(q*(n+1)):=Nat.le_mul_of_pos_left _ (by omega)
   dsimp [b,side];omega
 have D:=limit b b b b gb gb gb gb
 let G:=anchor k m t g h;let V:ℝ:=vbox k k k k;let p:=physicalPressure m t g h
 let density:=fun i:ℕ=>log (rawCube i m t g h)/(vbox i i i i:ℝ)
 let N:=fun n:ℕ=>(n:ℝ)+1
 let rem:=fun n:ℕ=>V*(density (b n)-p)
 let obs:=fun n:ℕ=>cost k m (q*(n+1)) t g h
 have D':Tendsto (fun n=>density (b n)) atTop (𝓝 p):=D
 have rem0:Tendsto rem atTop (𝓝 0):=by simpa [rem] using (D'.sub_const p).const_mul V
 have thermal:Tendsto (fun i=>(q:ℝ)^4*rem i) atTop (𝓝 0):=by simpa using rem0.const_mul ((q:ℝ)^4)
 have balance(n):obs n=(1+N n*(q:ℝ))^4*(G-rem n):=by
   have e:=log_balance k m (q*(n+1)) t g h (positive ..).1
   dsimp only at e;push_cast at e
   simpa only [obs,N,rem,G,V,density,b,p,mul_comm (q:ℝ),add_comm _ (1:ℝ)] using e
 have nonneg(n):0≤obs n:=by
   have side_le:k≤b n:=by dsimp [b,side];omega
   have R:=range k _ _ _ _ side_le side_le side_le side_le
   exact neg_nonneg.mpr (Real.log_nonpos R.1.le R.2)
 refine ⟨ClockPressureReadout.lower_from_thermodynamic_limit (q:ℝ) G (cost k m q t g h) N rem obs
    (by positivity) (fun n=>by dsimp [N];positivity) ?_ balance (growth k q) ?_,?_⟩
 · intro n
   have B:=nonneg n;rw [balance] at B
   exact nonneg_of_mul_nonneg_right B (by dsimp [N];positivity)
 · intro ε ep;exact (thermal.eventually_lt_const ep).exists
 · let a:=side k q
   have E:=log_balance k m q t g h (positive a a a a).1
   have vpos:0<(vbox a a a a:ℝ):=by exact_mod_cast box_cells_pos ..
   have rawpos:0<rawCube a m t g h:=(positive ..).1
   have fl:=Real.log_nonneg (floor a a a a)
   change 0≤log (exp (-(physicalPressure m t g h)*(vbox a a a a:ℝ))*rawCube a m t g h) at fl
   rw [Real.log_mul (exp_pos _).ne' rawpos.ne',log_exp] at fl
   have pd:0≤density a-p:=by apply sub_nonneg.mpr;apply (le_div_iff₀ vpos).mpr;linarith only [fl]
   have vv:0≤V:=Nat.cast_nonneg _
   dsimp only at E;rw [E];apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact sub_le_self _ (mul_nonneg vv pd)
/-- A directly observable positive lower bound on the doubled-cube
shape ratio yields an absolute upper bound on the reference partition. -/
theorem doubled_test {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k:ℕ,
 let G:=anchor k m t g h;let B:=cost k m 1 t g h
 G≤B ∧ B≤16*G:=by
 filter_upwards [readout ht nt g hp] with m H
 intro k;simpa using H k 1 (by decide)
theorem finite_relative_error {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k q:ℕ,0<q→
 let G:=anchor k m t g h;let est:=cost k m q t g h/((q:ℝ)+1)^4
 0≤G-est ∧ G-est≤4*G/((q:ℝ)+1):=by
 filter_upwards [readout ht nt g hp,compensated_even_floor ht nt g hp] with m H floor
 intro k q qp
 have g0:0≤anchor k m t g h:=log_nonneg (floor ..)
 have V:=ClockPressureReadout.four_volume_width (Nat.cast_nonneg (α:=ℝ) q) g0 (H k q qp).1 (H k q qp).2
 dsimp only at V ⊢
 have qp0:0<(q:ℝ)+1:=by positivity
 constructor
 · apply sub_nonneg.mpr;exact (div_le_iff₀ (by positivity)).mpr (by linarith only [(H k q qp).2])
 · field_simp [qp0.ne'];nlinarith only [V.2]
#print axioms finite_shape_growth
#print axioms readout
#print axioms doubled_test
#print axioms finite_relative_error
end LQG.Continuum.HanCubeReadout
