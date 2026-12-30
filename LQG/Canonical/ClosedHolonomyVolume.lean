import LQG.Canonical.HolonomyVolume

/-! Recontract the two open spinor indices of the preceding local
holonomy–volume commutator. On this bivalent seed the resulting matrix
is a scalar identity. In particular the orientation-antisymmetrized
SU(2) loop trace vanishes, even though the open commutator was nonzero. -/
namespace LQG.Canonical.ClosedEdge
noncomputable section
open Matrix LQG.Kinematics.Graph LQG.Canonical.FundGrasp LQG.Canonical.Transverse
open LQG.Geometry.ActualVolume LQG.Geometry.TetraGrasp LQG.Canonical.EdgeVolume
set_option backward.isDefEq.respectTransparency false
abbrev Str:=Lightlike.SU2.Str

def dual (k:Fin 2):Spinor:=if k=0 then (0,1) else (-1,0)
def commutator (κ:ℝ) (k:Fin 2) :=
  Vop κ halfSpin frame*ᵥaddEdge k singlet-addEdge k (Vop κ halfSpin star2*ᵥsinglet)

theorem all_indices (κ:ℝ) (k:Fin 2) : commutator κ k=(shape κ (Real.sqrt 3/4):ℂ) • addEdge k singlet :=by
  have h: addEdge k singlet=coefficients (pair 1 0) (dual k):=by
    funext s
    have cases2 (a:Fin 2):a=0∨a=1:=by fin_cases a <;> simp
    fin_cases k <;> rcases cases2 (s 2) with h|h <;> simp [addEdge,singlet,coefficients,pair,dual,eps,sp,h]
  simp only [commutator,pre_volume_zero]
  have hz:addEdge k 0=0:=by funext s;simp [addEdge]
  rw [hz,sub_zero,h];exact transverse_volume _ _

theorem read_scale (g h l:SU2) (a b c:Fin 2) (r:ℂ) (F:Str 3→ℂ):
    read3 g h l a b c (r • F)=r*read3 g h l a b c F:=by
  simp [read3,Fin.sum_univ_two];ring

def openMatrix (κ:ℝ) (g h l:SU2) (a b:Fin 2):Matrix (Fin 2) (Fin 2) ℂ:=
  fun c k =>read3 g h l a b c (commutator κ k)

theorem retracted (κ:ℝ) (g h l:SU2) (a b:Fin 2):
    (l⁻¹).val*openMatrix κ g h l a b=
    ((shape κ (Real.sqrt 3/4):ℂ)*read2 g h a b singlet) • 1 :=by
  have e:openMatrix κ g h l a b=((shape κ (Real.sqrt 3/4):ℂ)*read2 g h a b singlet) • l.val:=by
    ext c k
    change read3 g h l a b c (commutator κ k)=_
    rw [all_indices,read_scale,actual_holonomy]
    simp only [Matrix.smul_apply,smul_eq_mul];ring
  rw [e,Matrix.mul_smul]
  change _ • ((l⁻¹*l).val)=_
  simp

theorem fundamental_trace_inverse (α:SU2): (α⁻¹).val.trace=α.val.trace :=by
  have hd: α.val.det=1 :=(Matrix.mem_specialUnitaryGroup_iff.mp α.property).2
  have hi:(α⁻¹).val*α.val=1:=congrArg Subtype.val (inv_mul_cancel α)
  have adj:(α⁻¹).val=α.val.adjugate:=by
    calc
      _=(α⁻¹).val*(α.val*α.val.adjugate):=by rw [Matrix.mul_adjugate,hd,one_smul,Matrix.mul_one]
      _=_:=by rw [←mul_assoc,hi,one_mul]
  rw [adj,Matrix.adjugate_fin_two];simp [Matrix.trace,Fin.sum_univ_two,add_comm]

theorem oriented_trace_cancels (κ:ℝ) (g h l α:SU2) (a b:Fin 2):
    ((α.val-(α⁻¹).val)*((l⁻¹).val*openMatrix κ g h l a b)).trace=0 :=by
  rw [retracted,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_sub,fundamental_trace_inverse,sub_self,smul_zero]

#print axioms retracted
#print axioms oriented_trace_cancels
end
end LQG.Canonical.ClosedEdge
