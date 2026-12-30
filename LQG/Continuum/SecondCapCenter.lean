import LQG.Continuum.FirstCapCenter
import LQG.Continuum.HanElectricOccupation
import LQG.Continuum.CasimirSeven
import LQG.Continuum.OrientedFullFrameLaw
/-! Second physical cutoff A=7 has both one- and two-fundamental-strand
states. Its response to one central link flip in an honest even 2^4 lattice
is computable, in contrast with the first cutoff's linkwise symmetry. -/
noncomputable section
open Finset Matrix
namespace LQG.Continuum.HanPolar
open CubeStar BoostRadial HanFace CasimirSeven LQG.SpinFoam LQG.SpinFoam.Magnetic
theorem lone_weight (l:ℝ)(j:Fin 8):weight l (lone j)=(4*l)^j.val:=by
  unfold HanFace.weight;rw [Finset.prod_eq_single 0]
  · simp [lone];ring
  · intro i _ hi;simp [lone,hi]
  · simp
theorem lone_read (z:Fin 7→ℂ)(j:Fin 8):(∏i:Fin 7,(z i)^((lone j i).val))=(z 0)^j.val:=by
  rw [Finset.prod_eq_single 0]
  · simp [lone]
  · intro i _ hi;simp [lone,hi]
  · simp
theorem observe7 (l:ℝ)(z:Fin 7→ℂ):
 observe 7 l z=(((4*l:ℝ):ℂ)*z 0+((4*l:ℝ):ℂ)^2*(z 0)^2)/(((4*l:ℝ):ℂ)+((4*l:ℝ):ℂ)^2):=by
  have h:lone 1≠lone 2:=by intro e;have q:=congrFun e 0;norm_num [lone] at q
  simp only [observe,cutoff_partition,actual_states,Finset.sum_insert (show lone 1∉({lone 2}:Finset (Occupation 7)) by simpa using h),
    Finset.sum_singleton,lone_weight,lone_read]
  norm_num
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem trivial_read (δ:Axis→V)(v:V)(d:Plane)(n:ℕ)(g:ℝ):
 readSpin δ v d n g (1:Fld V) 1=1:=by
  simp [readSpin,ringWord,spinFactor,brot_unit,rel,phi_one,D_one,trace_one,MagIx]
  exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
def contrast (l:ℝ):ℝ:=(4*l-1)/(4*l+1)
theorem seven_center (δ:Axis→V)(q:V×Axis→Bool)(v:V)(d:Plane){l:ℝ}(hl:0<l)(g:ℝ):
 microFace δ 7 l g v d (1:Fld V) (tagged q 1)=if Odd (hits δ q v d) then (contrast l:ℂ) else 1:=by
  change observe 7 l (fun i=>readSpin δ v d (i.val+1) g 1 (tagged q 1))=_
  rw [observe7];simp only [Fin.val_zero,zero_add,charged_read,trivial_read,mul_one,one_mul]
  have hn:((4*l:ℝ):ℂ)≠0:=by exact_mod_cast (show (4:ℝ)*l≠0 by positivity)
  have hp:((4*l:ℝ):ℂ)+1≠0:=by exact_mod_cast (show (4:ℝ)*l+1≠0 by positivity)
  have hd:((4*l:ℝ):ℂ)+((4*l:ℝ):ℂ)^2≠0:=by exact_mod_cast (show (4:ℝ)*l+(4*l)^2≠0 by positivity)
  split_ifs with h
  · rw [h.neg_one_pow,contrast,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one]
    apply (div_eq_div_iff hd hp).mpr;ring
  · have even:=Nat.not_odd_iff_even.mp h
    rw [even.neg_one_pow];simp only [one_pow,mul_one,div_self hd]
def pulse: NBox 1×Axis→Bool:=fun e=>decide (e=(0,0))
theorem six_touched:
 ((Finset.univ:Finset (NBox 1×Plane)).filter (fun p=>Odd (hits (step 2) pulse p.1 p.2))).card=6:=by decide
theorem pulse_effect {l:ℝ}(hl:0<l)(g:ℝ):
 microModel (step 2) 7 l g (1:Fld (NBox 1)) (tagged pulse 1)=(contrast l:ℂ)^6:=by
  unfold microModel;rw [←Fintype.prod_prod_type (fun p:NBox 1×Plane=>microFace (step 2) 7 l g p.1 p.2 1 (tagged pulse 1))]
  simp_rw [seven_center (step 2) pulse _ _ hl]
  rw [←Finset.prod_filter,Finset.prod_const,six_touched]
#print axioms seven_center
#print axioms pulse_effect
end LQG.Continuum.HanPolar
