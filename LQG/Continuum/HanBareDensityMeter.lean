import LQG.Continuum.HanDyadicPressureRecovery
import LQG.Continuum.ClockFiniteBoxPressureMeter
/-! Two original signed *finite* tori directly bracket the true
pressure p∞. At any admissible cutoff, for the bare densities of B
and 2B, 16 f(2B)-15 f(B) ≤ p∞ ≤ f(2B). No numerical evaluations
of the original integrals, full Gibbs measure or reference partition
are supplied by the inequality. -/
noncomputable section
open Filter Real
open scoped Topology NNReal
namespace LQG.Continuum.HanCubeReadout
open CubeStar HanPolar HanBulk CenterResidue Pocket HanReflect
def bare (a b c d m:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=
 log (rawBox (generators a b c d) (3*m+1) (t^3/4) g h)
def density (k m:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=bare k k k k m t g h/(vbox k k k k:ℝ)
private theorem free_energy (a b c d m:ℕ)(t g:ℝ)(h:ℝ≥0)
 (P:0<rawBox (generators a b c d) (3*m+1) (t^3/4) g h):
 log (renBox a b c d m t g h)=bare a b c d m t g h-(vbox a b c d:ℝ)*physicalPressure m t g h:=by
 unfold renBox compensated bare
 rw [Real.log_mul (exp_pos _).ne' P.ne',Real.log_exp];ring
private theorem doubled_volume (k:ℕ):
 (vbox (side k 1) (side k 1) (side k 1) (side k 1):ℝ)=16*(vbox k k k k:ℝ):=by
 simp only [vbox,side,period];push_cast;ring
theorem density_trap {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k:ℕ,
 let f:=density k m t g h;let f2:=density (side k 1) m t g h
 16*f2-15*f≤physicalPressure m t g h ∧ physicalPressure m t g h≤f2:=by
 filter_upwards [doubled_test ht nt g hp,splitting ht nt g hp,
   uniform_even_raw_signed ht nt g hp (ε:=1) one_pos] with m trap split pos
 intro k
 let V:ℝ:=vbox k k k k;let b:=side k 1
 have pV:0<V:=by exact_mod_cast box_cells_pos ..
 have Vb:0<(vbox b b b b:ℝ):=by exact_mod_cast box_cells_pos ..
 have same(i):anchor i m t g h=(vbox i i i i:ℝ)*(density i m t g h-physicalPressure m t g h):=by
   have nv:(vbox i i i i:ℝ)≠0:=by exact_mod_cast (box_cells_pos ..).ne'
   unfold anchor density;rw [free_energy _ _ _ _ _ _ _ _ (pos ..).1];field_simp [nv] <;> ring
 apply ClockPressureReadout.bare_double_density (G:=anchor k m t g h) (S:=cost k m 1 t g h) pV (same k) _ (trap k)
 have E:=split k 1
 norm_num at E
 rw [E,same k,same b,doubled_volume];ring
def volumeFraction (k a b c d:ℕ):ℝ:=(vbox a b c d:ℝ)/(vbox k k k k:ℝ)
def relativeBare (k a b c d m:ℕ)(t g:ℝ)(h:ℝ≥0):ℝ:=
 bare a b c d m t g h-volumeFraction k a b c d*bare k k k k m t g h
/-- Actual rectangular target (not necessarily enclosing the reference):
two bare references plus the target give a certified interval for
the *absolute* log Z_comp of this target. The bound k is arbitrary,
so independent reference dilations can be intersected. -/
theorem target_from_observations {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k a b c d:ℕ,
 let W:=relativeBare k a b c d m t g h;let f:=volumeFraction k a b c d
 let S:=16*bare k k k k m t g h-bare (side k 1) (side k 1) (side k 1) (side k 1) m t g h
 let A:=log (renBox a b c d m t g h)
 16*W+f*S≤16*A ∧ A≤W+f*S:=by
 filter_upwards [doubled_test ht nt g hp,splitting ht nt g hp,
   uniform_even_raw_signed ht nt g hp (ε:=1) one_pos] with m trap split pos
 intro k a b c d
 let z:=side k 1
 have base:=free_energy k k k k m t g h (pos ..).1
 have target:=free_energy a b c d m t g h (pos ..).1
 have double:=free_energy z z z z m t g h (pos ..).1
 let f:=volumeFraction k a b c d
 have posf:0≤f:=by unfold f volumeFraction;positivity
 have nv:(vbox k k k k:ℝ)≠0:=by exact_mod_cast (box_cells_pos ..).ne'
 have A:log (renBox a b c d m t g h)=relativeBare k a b c d m t g h+f*anchor k m t g h:=by
   unfold relativeBare f volumeFraction anchor;rw [base,target];field_simp [nv] <;> ring
 have obs:cost k m 1 t g h=16*bare k k k k m t g h-bare z z z z m t g h:=by
   have E:=split k 1;norm_num at E
   unfold anchor at E;rw [base,double] at E;rw [show (vbox z z z z:ℝ)=_ from doubled_volume k] at E
   linarith only [E]
 have E:=ClockPressureReadout.target_meter posf A (trap k)
 rw [obs] at E;exact E
#print axioms density_trap
#print axioms target_from_observations
end LQG.Continuum.HanCubeReadout
