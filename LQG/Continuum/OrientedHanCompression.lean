import LQG.Continuum.SimultaneousCorners
import LQG.SpinFoam.BoostOrientation
/-! Incoming/outgoing convention for Han Eq.(1). Our raw coherent readout
covaries contragrediently in the compact factors. With G inverted and the
readout phase label negated, Phi(u a(R) v)=D(u) diag(mu_gamma(R)) D(v)
has both the prescribed SU(2) law and the +iγJ weak-simplicity slope. -/
noncomputable section
open Complex Matrix Finset MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.HanPolar
open BoostRadial BoostJet LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.SpinFoam.LightlikePort
theorem reverse_label (g r:ℝ)(n k:ℕ):magneticTransfer (-g) r n k=conj (magneticTransfer g r n k):=by
  have eq(t:ℝ):magIntegrand (-g) r n k t=conj (magIntegrand g r n k t):=by
    simp only [magIntegrand,LQG.SpinFoam.Magnetic.weight,map_mul,map_div₀,map_pow,conj_ofReal,map_natCast,←exp_conj,conj_I]
    congr 3;push_cast;ring
  simp only [magneticTransfer,map_mul,map_add,map_natCast,map_one,←integral_conj]
  simp_rw [eq]
theorem D_inv (n:ℕ)(u:SU2):Spin.D n u⁻¹=(Spin.D n u)ᴴ:=by
  change (Lightlike.SU2.spinRep n u⁻¹).val=_
  rw [map_inv];rfl
theorem D_one (n:ℕ):Spin.D n 1=1:=by unfold Spin.D;rw [map_one];rfl
def phi (g:ℝ)(n:ℕ)(G:Frame):Matrix (MagIx n) (MagIx n) ℂ:=operator (-g) n G⁻¹
theorem phi_meas (g:ℝ)(n:ℕ)(i j:MagIx n):Measurable (fun G:Frame=>phi g n G i j):=
 (entry_meas (-g) n i j).comp measurable_inv
theorem oriented_kak (g r:ℝ)(n:ℕ)(G:Frame)(u v:SU2)
 (K:G=embed u*cartanFrame (2*r)*embed v):
 phi g n G=Spin.D n u*boostMatrix (rhoHan g n/n) r n*Spin.D n v:=by
  have h:G⁻¹=embed v⁻¹*cartanFrame (2*(-r))*embed u⁻¹:=by
    rw [K,_root_.mul_inv_rev,_root_.mul_inv_rev,←map_inv SL2C.ofSU2,←map_inv SL2C.ofSU2,cartan_inv,show -(2*r)=2*(-r) by ring,mul_assoc]
  unfold phi;rw [actual_dress (-g) n G⁻¹ v⁻¹ u⁻¹ (-r) h,dress,D_inv,Matrix.conjTranspose_conjTranspose,inv_inv]
  have neg:rhoHan (-g) n/n=-(rhoHan g n/n):=by unfold rhoHan;ring
  simp only [neg,opposite_boost,reverse_label,starRingEnd_self_apply]
  rfl
theorem phi_compact_bi (g:ℝ)(n:ℕ)(a b:SU2)(G:Frame):
 phi g n (embed a*G*embed b)=Spin.D n a*phi g n G*Spin.D n b:=by
  obtain ⟨u,v,r,K⟩:=exists_cartan G
  rw [cartan_bridge] at K
  let t:=r/2
  have k:G=embed u*cartanFrame (2*t)*embed v:=by simpa only [show 2*t=r by dsimp [t];ring] using K
  have q:embed a*G*embed b=embed (a*u)*cartanFrame (2*t)*embed (v*b):=by rw [k];simp only [map_mul,mul_assoc]
  rw [oriented_kak g t n _ _ _ q,oriented_kak g t n _ _ _ k,Dmul,Dmul];simp only [mul_assoc]
theorem phi_one (g:ℝ)(n:ℕ):phi g n 1=1:=by
  have K:(1:Frame)=embed (1:SU2)*cartanFrame (2*0)*embed 1:=by simp [cartan_zero]
  rw [oriented_kak g 0 n _ _ _ K,D_one,one_mul,mul_one]
  ext i j;by_cases e:i=j
  · subst j;simp [boostMatrix,magnetic_identity _ (Nat.lt_succ_iff.mp i.isLt)]
  · simp [boostMatrix,Matrix.diagonal_apply_ne _ e,e]
theorem phi_embed (g:ℝ)(n:ℕ)(u:SU2):phi g n (embed u)=Spin.D n u:=by
  simpa [D_one,phi_one] using phi_compact_bi g n u 1 1
#print axioms oriented_kak
#print axioms phi_compact_bi
#print axioms phi_embed
end LQG.Continuum.HanPolar
