import LQG.Continuum.HanChargedWedges
import LQG.Continuum.PolarPairLinkLaw
/-! Exact compact-link center charge of every term in the original finite
occupation expansion. The unbounded boost frames are kept and arbitrary.
Closedness is an electric doubled-spin parity condition, not the magnetic
near-center Bianchi estimate. -/
noncomputable section
open Matrix Finset MeasureTheory
namespace LQG.Continuum.HanPolar
open CubeStar BoostRadial HanFace LQG.Kinematics.Graph
variable {V:Type*}[AddCommGroup V]
def monoFace (δ:Axis→V)(g l:ℝ)(p:V×Plane){A:ℕ}(N:Occupation A)(X:Fld V)(U:Links V):ℂ:=
 ((weight l N:ℝ):ℂ)*(∏i:Fin A,(readSpin δ p.1 p.2 (i.val+1) g X U)^(N i).val)/((HanFace.face l A).eval 1:ℝ)
def faceFlow (δ:Axis→V)(q:V×Axis→Bool)(p:V×Plane){A:ℕ}(N:Occupation A):ℕ:=
 ∑i:Fin A,((i.val+1)*hits δ q p.1 p.2)*(N i).val
theorem charged_face (δ:Axis→V)(q:V×Axis→Bool)(g l:ℝ)(p:V×Plane){A:ℕ}(N:Occupation A)(X:Fld V)(U:Links V):
 monoFace δ g l p N X (tagged q U)=(-1:ℂ)^(faceFlow δ q p N)*monoFace δ g l p N X U:=by
  simp only [monoFace,charged_read,mul_pow,Finset.prod_mul_distrib,←pow_mul,Finset.prod_pow_eq_pow_sum,faceFlow]
  ring
theorem face_sum (δ:Axis→V)(g l:ℝ)(v:V)(d:Plane)(A:ℕ)(X:Fld V)(U:Links V):
 microFace δ A l g v d X U=∑N∈states A,monoFace δ g l (v,d) N X U:=by
  unfold monoFace microFace observe readSpin;rw [Finset.sum_div]
variable [Fintype V]
abbrev Occupied (V:Type*)(A:ℕ):=V×Plane→Occupation A
def monoLattice (δ:Axis→V)(g l:ℝ){A:ℕ}(N:Occupied V A)(X:Fld V)(U:Links V):ℂ:=
 ∏p:V×Plane,monoFace δ g l p (N p) X U
def fullFlow (δ:Axis→V)(q:V×Axis→Bool){A:ℕ}(N:Occupied V A):ℕ:=∑p:V×Plane,faceFlow δ q p (N p)
def singleEdge [DecidableEq V](e:V×Axis)(j:V×Axis):Bool:=decide (e=j)
def electricClosed [DecidableEq V](δ:Axis→V){A:ℕ}(N:Occupied V A):Prop:=∀e:V×Axis,Even (fullFlow δ (singleEdge e) N)
def assignments (V:Type*)[Fintype V](A:ℕ):Finset (Occupied V A):=by classical exact Fintype.piFinset (fun _:V×Plane=>states A)
theorem lattice_sum (δ:Axis→V)(g l:ℝ)(A:ℕ)(X:Fld V)(U:Links V):
 microModel δ A l g X U=∑N∈assignments V A,monoLattice δ g l N X U:=by
  classical
  unfold microModel
  rw [←Fintype.prod_prod_type (fun p:V×Plane=>microFace δ A l g p.1 p.2 X U)]
  simp_rw [face_sum];exact Finset.prod_univ_sum (fun _:V×Plane=>states A) (fun p N=>monoFace δ g l p N X U)
theorem charged_lattice (δ:Axis→V)(q:V×Axis→Bool)(g l:ℝ){A:ℕ}(N:Occupied V A)(X:Fld V)(U:Links V):
 monoLattice δ g l N X (tagged q U)=(-1:ℂ)^(fullFlow δ q N)*monoLattice δ g l N X U:=by
  unfold monoLattice fullFlow;simp only [charged_face,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
theorem odd_vanish (δ:Axis→V)(q:V×Axis→Bool)(g l:ℝ){A:ℕ}(N:Occupied V A)(X:Fld V)(h:Odd (fullFlow δ q N)):
 (∫U,monoLattice δ g l N X U ∂linkRotations V)=0:=by
  let M:=monoLattice δ g l N X
  let T:Links V≃ᵐLinks V:=MeasurableEquiv.mulLeft (fun e=>centerTag (q e))
  have H:MeasurePreserving T (linkRotations V) (linkRotations V):=link_left _
  have E(U:Links V):M (T U)= -M U:=by change monoLattice δ g l N X (tagged q U)=_;rw [charged_lattice,h.neg_one_pow,neg_one_mul]
  have Z:(∫U,M U ∂linkRotations V)= -(∫U,M U ∂linkRotations V):=by
    rw [←integral_neg];exact (H.integral_comp' M).symm.trans (integral_congr_ae (Filter.Eventually.of_forall E))
  change (∫U,M U ∂linkRotations V)=0;linear_combination Z/2
#print axioms lattice_sum
#print axioms odd_vanish
end LQG.Continuum.HanPolar
