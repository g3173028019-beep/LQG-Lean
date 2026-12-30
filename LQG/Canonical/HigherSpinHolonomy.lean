import LQG.Continuum.SpinFunctorAxis
/-! A finite-holonomy qualification to Alesci–Assanioussi–Lewandowski–Mäkinen,
arXiv:1504.02068v1, printed p.12 fn.2, following (III.60).
Scalar plus the three Lie generators do NOT span a finite rotation matrix
in a spin >= 1 representation. This does not invalidate their trace
projection or its leading small-loop limit. -/
namespace LQG.Canonical.HigherSpinHolonomy
noncomputable section
open Matrix Complex
open LQG.Kinematics.Graph.SpinDiff
open LQG.Continuum.BoostJet (longitudinal_generator)
open Lightlike.SU2 (spinMat spinMat_diagonal torus)
def linearPart (n:ℕ) (u x y z:ℂ):Small n:=
  u • (1:Small n)+x • J n .x + y • J n .y + z • J n .z
theorem xy_diagonal (n:ℕ) (k:Fin (n+1)):J n .x k k=0 ∧ J n .y k k=0:=by
  have hx:=congrFun (congrFun (J_cycle n .y .z .x (by simp)) k) k
  have hy:=congrFun (congrFun (J_cycle n .z .x .y (by simp)) k) k
  rw [longitudinal_generator] at hx hy
  simp [diagonal_mul,mul_diagonal,mul_comm] at hx hy
  exact ⟨hx,hy⟩
theorem diagonal_linear (n:ℕ) (u x y z:ℂ) (k:Fin (n+1)):
    linearPart n u x y z k k=u+z*((n:ℂ)/2-(k.val:ℂ)):=by
  obtain ⟨hx,hy⟩:=xy_diagonal n k
  simp [linearPart,hx,hy,longitudinal_generator]
def rotation (n:ℕ) (z:ℂ) (hz:z*star z=1):Small n:=spinMat n (torus z hz)
theorem rotation_diag (n:ℕ) (z:ℂ) (hz:z*star z=1) (k:Fin (n+1)):
    rotation n z hz k k=z^(n-k.val)*star z^k.val:=by
  simp [rotation,torus,spinMat_diagonal]
def zeroK (m:ℕ):Fin (m+2+1):=⟨0,by omega⟩
def oneK (m:ℕ):Fin (m+2+1):=⟨1,by omega⟩
def twoK (m:ℕ):Fin (m+2+1):=⟨2,by omega⟩
def second (m:ℕ) (A:LQG.Kinematics.Graph.SpinDiff.Small (m+2)):ℂ:=
  A (zeroK m) (zeroK m)-2*A (oneK m) (oneK m)+A (twoK m) (twoK m)
theorem no_linear_second (m:ℕ) (a b c d:ℂ):second m (linearPart (m+2) a b c d)=0:=by
  simp only [second,diagonal_linear,zeroK,oneK,twoK,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  ring
theorem torus_second (m:ℕ) (z:ℂ) (hz:z*star z=1):
    second m (rotation (m+2) z hz)=z^m*(z-star z)^2:=by
  simp only [second,rotation_diag,zeroK,oneK,twoK,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.add_succ_sub_one,pow_zero,pow_one,mul_one]
  simp only [pow_succ];ring
theorem noncentral_obstruction (m:ℕ) (z:ℂ) (hz:z*star z=1) (hn:z≠star z) (a b c d:ℂ):
    rotation (m+2) z hz≠linearPart (m+2) a b c d:=by
  intro h
  have h':=congrArg (second m) h
  rw [torus_second,no_linear_second] at h'
  have h0:z≠0:=by intro he;rw [he] at hz;norm_num at hz
  exact (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr hn))) h'
#print axioms xy_diagonal
#print axioms torus_second
#print axioms noncentral_obstruction
end
end LQG.Canonical.HigherSpinHolonomy
