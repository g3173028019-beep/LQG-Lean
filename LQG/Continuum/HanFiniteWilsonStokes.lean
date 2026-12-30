import LQG.Continuum.HanPeakCenterCurvature
/-! Actual ordered nonabelian boundary Wilson holonomy of an arbitrary
fixed rectangular filling. Whenever each interior plaquette is central,
the entire boundary equals (-I) to the sum of its plaquette fluxes. This
is an exact group identity for shared links, not an independent-surface
ansatz. It also transports the local limit to nonlocal finite contours. -/
noncomputable section
open Finset Set
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar MatrixClass LQG.Kinematics.Graph
abbrev Grid:=(ℕ×ℕ→SU2)×(ℕ×ℕ→SU2)
def walk {G:Type*}[Group G](f:ℕ→G):ℕ→G
 | 0=>1
 | n+1=>walk f n*f n
def hw (X:Grid)(i j w:ℕ):SU2:=walk (fun a=>X.1 (i+a,j)) w
def vw (X:Grid)(i j h:ℕ):SU2:=walk (fun b=>X.2 (i,j+b)) h
def rectangle (X:Grid)(i j w h:ℕ):SU2:=
 hw X i j w*vw X (i+w) j h*(hw X i (j+h) w)⁻¹*(vw X i j h)⁻¹
def cell (X:Grid)(i j:ℕ):SU2:=rectangle X i j 1 1
theorem hzero (X:Grid)(i j:ℕ):hw X i j 0=1:=rfl
theorem vzero (X:Grid)(i j:ℕ):vw X i j 0=1:=rfl
theorem hsucc (X:Grid)(i j w:ℕ):hw X i j (w+1)=hw X i j w*X.1 (i+w,j):=rfl
theorem vsucc (X:Grid)(i j h:ℕ):vw X i j (h+1)=vw X i j h*X.2 (i,j+h):=rfl
theorem hone (X:Grid)(i j:ℕ):hw X i j 1=X.1 (i,j):=by simp [hsucc,hzero]
theorem vone (X:Grid)(i j:ℕ):vw X i j 1=X.2 (i,j):=by simp [vsucc,vzero]
theorem right_cut (X:Grid)(i j w h:ℕ):
 rectangle X i j (w+1) h=hw X i j w*rectangle X (i+w) j 1 h*(hw X i j w)⁻¹*rectangle X i j w h:=by
  simp only [rectangle,hone,hsucc,hzero,←Nat.add_assoc];group
theorem top_cut (X:Grid)(i j w h:ℕ):
 rectangle X i j w (h+1)=rectangle X i j w h*(vw X i j h*rectangle X i (j+h) w 1*(vw X i j h)⁻¹):=by
  simp only [rectangle,vone,vsucc,vzero,←Nat.add_assoc];group
theorem flux_commutes (u:SU2)(r:ℕ):u*Lightlike.SU2.negOne^r*u⁻¹=Lightlike.SU2.negOne^r:=by
  have c:Commute u Lightlike.SU2.negOne:=mul_inv_eq_iff_eq_mul.mp (neg_central u)
  exact mul_inv_eq_iff_eq_mul.mpr (c.pow_right r).eq
theorem strip_stokes (X:Grid)(i j w:ℕ)(z:ℕ→ℕ)
 (H:∀a<w,cell X (i+a) j=Lightlike.SU2.negOne^(z a)):
 rectangle X i j w 1=Lightlike.SU2.negOne^(∑a∈range w,z a):=by
  induction w with
  | zero=>simp [rectangle,hzero]
  | succ w ih=>
    have A:=ih (fun a h=>H a (Nat.lt_succ_of_lt h))
    have B:=H w (Nat.lt_succ_self _)
    rw [right_cut,←cell,B,flux_commutes,A,←pow_add,Finset.sum_range_succ,add_comm (z w)]
theorem rectangular_stokes (X:Grid)(i j w h:ℕ)(z:ℕ→ℕ→ℕ)
 (H:∀a<w,∀b<h,cell X (i+a) (j+b)=Lightlike.SU2.negOne^(z a b)):
 rectangle X i j w h=Lightlike.SU2.negOne^(∑b∈range h,∑a∈range w,z a b):=by
  induction h with
  | zero=>simp [rectangle,vzero]
  | succ h ih=>
    have A:=ih (fun a aw b bh=>H a aw b (Nat.lt_succ_of_lt bh))
    have B:=strip_stokes X i (j+h) w (fun a=>z a h) (fun a aw=>H a aw h (Nat.lt_succ_self _))
    rw [top_cut,A,B,flux_commutes,←pow_add,Finset.sum_range_succ]
theorem rectangle_cont (i j w h:ℕ):Continuous (fun X:Grid=>rectangle X i j w h):=by
  have hc(i j w:ℕ):Continuous (fun X:Grid=>hw X i j w):=by
    induction w with
    | zero=>exact continuous_const
    | succ n ih=>exact ih.mul ((continuous_apply _).comp continuous_fst)
  have vc(i j h:ℕ):Continuous (fun X:Grid=>vw X i j h):=by
    induction h with
    | zero=>exact continuous_const
    | succ n ih=>exact ih.mul ((continuous_apply _).comp continuous_snd)
  exact (((hc ..).mul (vc ..)).mul (hc ..).inv).mul (vc ..).inv
#print axioms rectangular_stokes
#print axioms rectangle_cont
end LQG.Continuum.HanBulk
