import LQG.Geometry.VolumeRayleighForm
/-! Upper bound on every four-equal-face signed-volume Rayleigh readout.
The finite-spin correction is uniform in the state. The sharp leading
coefficient comes from x(1−x²), with a unique classical extremum at
x²=1/3. The bounds use rational inequalities only. -/
namespace LQG.Geometry.VolumeClassicalEnvelope
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.VolumeRayleighForm
open LQG.Geometry.FourFaceVolumeTrace
set_option maxHeartbeats 1300000
def cell (n k:Nat) := (k:Rat)*((A n)^2-(k:Rat)^2)
theorem nn_sq (x:Rat) : 0≤x^2 := by
 by_cases h:0≤x
 · have s:=OrderedRing.mul_nonneg h h;grind
 · have hn:0≤ -x:=by grind
   have s:=OrderedRing.mul_nonneg hn hn;grind

theorem sqmon {x y:Rat} (x0:0≤x) (h:x≤y) : 0≤y^2-x^2 := by
 have h1:0≤y-x:=by grind
 have h2:0≤y+x:=by grind
 have e:=OrderedRing.mul_nonneg h1 h2;grind

theorem peak (n k:Nat) (hk:k≤n+1) :
  0≤cell n k ∧ 27*(cell n k)^2≤4*(A n)^6 := by
 have a0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have s0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have le:(k:Rat)≤A n:=by have h:=Rat.natCast_le_natCast.mpr hk;simpa [A,Semiring.natCast_succ] using h
 have a1:=sqmon s0 le
 have s:=OrderedRing.mul_nonneg s0 a1
 have b:0≤4*(A n)^2-3*(k:Rat)^2 := by have q:=nn_sq (A n);grind
 have z:=OrderedRing.mul_nonneg (nn_sq ((A n)^2-3*(k:Rat)^2)) b
 unfold cell;constructor <;> grind

theorem cell_upper (n k:Nat) (h:k≤n+1) (g:Rat) (g0:0≤g) (hg:4*(A n)^6≤27*g^2) :
 cell n k≤g := by
 have p:=peak n k h
 apply Classical.byContradiction;intro hn
 have s:0<cell n k-g:=by grind
 have t:0<cell n k+g:=by grind
 have e:=OrderedRing.mul_pos s t;grind

theorem row_sum (n k:Nat) : 2*(W n k+W n (k+1))=
 wt k*(cell n k+cell n (k+1))+(A n)^2-3*(k:Rat)^2-3*(k:Rat)-1 := by
 simp only [wt,cell,W,Semiring.natCast_succ];grind

/-- For g=2a³/(3√3) (a=n+1), this says |<Q>| ≤ g/4 + a²/8.
Written for any rational upper approximation g to avoid assuming roots. -/
theorem all_states (n:Nat) (f:Nat→Rat) (g:Rat) (g0:0≤g) (hg:4*(A n)^6≤27*g^2) :
 -(g+(A n)^2/2)*norm n f≤quad n f f ∧ quad n f f≤(g+(A n)^2/2)*norm n f := by
 apply row_bound;intro k hk
 have a:=cell_upper n k (by omega) g g0 hg;have b:=cell_upper n (k+1) (by omega) g g0 hg
 have hn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have nn:0≤wt k:=by have z:=wtPos k;grind
 have d:=OrderedRing.mul_le_mul_of_nonneg_left (show cell n k+cell n (k+1)≤2*g by grind) nn
 have ns:0≤wt k-1 := by unfold wt;grind
 have extra:=OrderedRing.mul_nonneg (nn_sq (A n)) ns
 have s:=row_sum n k;have p:=nn_sq (k:Rat)
 have half:2*((A n)^2/2)=(A n)^2 := divide _ _ (by decide)
 grind
#print axioms all_states
end LQG.Geometry.VolumeClassicalEnvelope
