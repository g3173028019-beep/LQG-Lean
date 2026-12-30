import LQG.Continuum.HanChargedWedges
/-! First physical cutoff A=3m+1,m=1. Nonempty faces consist of exactly one
spin-1/2 strand. Every periodic 4d link occurs six times, so even a completely
arbitrary link-by-link center flip (not a flat seam) leaves the *interacting*
complex microscopic density unchanged, with all boost variables present. -/
noncomputable section
open Finset Matrix
namespace LQG.Continuum.HanPolar
open CubeStar HanFace BoostRadial
def ground4:Occupation 4:=![1,0,0,0]
theorem four_states:states 4={ground4}:=by
  classical
  ext N
  have form:energy N=(N 0).val*3+(N 1).val*8+(N 2).val*15+(N 3).val*24:=by
    simp [energy,cas,Fin.sum_univ_succ];ring
  rw [Finset.mem_singleton];constructor
  · intro h;have E:0<energy N ∧ energy N≤4:=(Finset.mem_filter.mp h).2
    rw [form] at E
    have z1:(N 1).val=0:=by omega
    have z2:(N 2).val=0:=by omega
    have z3:(N 3).val=0:=by omega
    rw [z1,z2,z3] at E
    funext i;fin_cases i <;> apply Fin.ext
    · change (N 0).val=1;omega
    · change (N 1).val=0;omega
    · change (N 2).val=0;omega
    · change (N 3).val=0;omega
  · rintro rfl;norm_num [states,energy,ground4,cas,Fin.sum_univ_succ]
theorem observe4 {l:ℝ}(hl:0<l)(z:Fin 4→ℂ):observe 4 l z=z 0:=by
  have h:0<weight l ground4:=positive_weight hl _
  have hc:((weight l ground4:ℝ):ℂ)≠0:=by exact_mod_cast h.ne'
  simp only [observe,cutoff_partition,four_states,Finset.sum_singleton]
  have p:(∏i:Fin 4,(z i)^(ground4 i).val)=z 0:=by simp [ground4,Fin.prod_univ_succ]
  rw [p];field_simp
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem six_valences (δ:Axis→V)(q:V×Axis→Bool):
 (∑v:V,∑d:Plane,hits δ q v d)=6*(∑i:Axis,∑v:V,bitN (q (v,i))):=by
  let f(i:Axis):=∑v:V,bitN (q (v,i))
  have shift (i j:Axis):(∑v:V,bitN (q (v+δ j,i)))=f i:=
    Equiv.sum_comp (Equiv.addRight (δ j)) (fun v:V=>bitN (q (v,i)))
  have plane (d:Plane):(∑v:V,hits δ q v d)=2*f (firstAxis d)+2*f (secondAxis d):=by
    change (∑v:V,(bitN (q (v,firstAxis d))+bitN (q (v+δ (firstAxis d),secondAxis d))+bitN (q (v+δ (secondAxis d),firstAxis d))+bitN (q (v,secondAxis d))))=_
    simp only [Finset.sum_add_distrib,shift]
    change f (firstAxis d)+f (secondAxis d)+f (firstAxis d)+f (secondAxis d)=_;ring
  rw [Finset.sum_comm];simp_rw [plane]
  change (∑d:Fin 6,(2*f (firstAxis d)+2*f (secondAxis d)))=6*∑i:Fin 4,f i
  simp [Fin.sum_univ_succ,firstAxis,secondAxis];ring
theorem first_cap (δ:Axis→V){l:ℝ}(hl:0<l)(g:ℝ)(v:V)(d:Plane)(X:Fld V)(U:Links V):
 microFace δ 4 l g v d X U=readSpin δ v d 1 g X U:=by rw [microFace,observe4 hl];rfl
theorem accidental_link_center (δ:Axis→V)(q:V×Axis→Bool){l:ℝ}(hl:0<l)(g:ℝ)(X:Fld V)(U:Links V):
 microModel δ 4 l g X (tagged q U)=microModel δ 4 l g X U:=by
  unfold microModel;simp only [first_cap δ hl,charged_read,one_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [six_valences,pow_mul];norm_num
#print axioms four_states
#print axioms six_valences
#print axioms accidental_link_center
end LQG.Continuum.HanPolar
