import LQG.Canonical.TrivalentGauss

/-! The nonclassical -J₁·J₂ term in the squared spin-area bivector is
essential for a quantitative test of fundamental holonomy insertion. -/
namespace LQG.Canonical.SpinCross
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ALGauss LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Canonical.ThreeGauss
variable {I:Type} [Fintype I] [DecidableEq I]
set_option backward.isDefEq.respectTransparency false

def crossOp (A B:Axis→Mat I) : Axis→Mat I
 | .x=> A .y*B .z-A .z*B .y
 | .y=> A .z*B .x-A .x*B .z
 | .z=> A .x*B .y-A .y*B .x

theorem cross_squared (A B:Axis→Mat I) (exc:∀a b,A a*B b=B b*A a)
    (ha:∀a b,br (A a) (A b)=rot a b A) (hb:∀a b,br (B a) (B b)=rot a b B) :
    cas (crossOp A B)+dot A B*dot A B=cas A*cas B-dot A B :=by
  have group (a b c d:Axis): (A a*B b)*(A c*B d)=(A a*A c)*(B b*B d):=by
    calc _=A a*(B b*A c)*B d:=by noncomm_ring
         _=A a*(A c*B b)*B d:=by rw [exc c b]
         _=_:=by noncomm_ring
  let D (a:Axis):=A a*B a
  let U (a:Axis):=A a*A a
  let W (a:Axis):=B a*B a
  let X:=crossOp A B
  have piece (a b c:Axis) (h1:X c=A a*B b-A b*B a) (h2:rot a b A=Complex.I • A c)
      (h3:rot a b B=Complex.I • B c):
      X c*X c+(D a*D b+D b*D a)=U a*W b+U b*W a-D c :=by
    calc _=U a*W b+U b*W a+br (A a) (A b)*br (B a) (B b):=by
           dsimp only [D,U,W];rw [h1]
           simp only [sub_mul,mul_sub,group,br];noncomm_ring
         _=_:=by
           rw [ha,hb,h2,h3,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul];rfl
  have xy:=piece .x .y .z rfl rfl rfl
  have yz:=piece .y .z .x rfl rfl rfl
  have zx:=piece .z .x .y rfl rfl rfl
  have diag (a:Axis): D a*D a=U a*W a:=group _ _ _ _
  calc _=(X .z*X .z+(D .x*D .y+D .y*D .x))+(X .x*X .x+(D .y*D .z+D .z*D .y))+
           (X .y*X .y+(D .z*D .x+D .x*D .z))+(D .x*D .x+D .y*D .y+D .z*D .z):=by
           dsimp only [X,D,cas,dot];noncomm_ring
       _=_:=by rw [xy,yz,zx,diag,diag,diag];dsimp only [U,W,D,cas,dot];noncomm_ring

def pairValue (n:Fin 3→ℕ):ℂ:=(spinCoeff (n 2)-spinCoeff (n 0)-spinCoeff (n 1))/2

theorem dot_eigen (n:Fin 3→ℕ) (v:Z n) (hg:gauss (geomLegs n) v):
    dot (geomLegs n 0) (geomLegs n 1)*ᵥv=pairValue n • v:=by
  have a (c:Axis):((geomLegs n 0 c+geomLegs n 1 c)+geomLegs n 2 c)*ᵥv=0:=by
    simpa only [Fin.sum_univ_three,add_assoc] using hg c
  have h:=pair_on_gauss n v 0 1 2 (by decide) (by decide) a
  rw [pair_decompose _ _ (fun b=>legs_commute n 0 1 (by decide) b b),geom_leg_casimir,geom_leg_casimir] at h
  funext s
  have t:=congrFun h s
  simp only [add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at t ⊢
  dsimp only [pairValue];linear_combination t/2

def crossCoeff (n:Fin 3→ℕ):ℂ:=spinCoeff (n 0)*spinCoeff (n 1)-(pairValue n)^2-pairValue n

theorem flux_cross_casimir (n:Fin 3→ℕ) (v:Z n) (hg:gauss (geomLegs n) v):
    cas (crossOp (geomLegs n 0) (geomLegs n 1))*ᵥv=crossCoeff n • v:=by
  have h:=cross_squared (geomLegs n 0) (geomLegs n 1) (legs_commute n 0 1 (by decide))
    (geom_leg_lie n 0) (geom_leg_lie n 1)
  have he:=congrArg (fun X:Mat (SpinBasis n)=>X*ᵥv) h
  simp only [add_mulVec,sub_mulVec,←mulVec_mulVec,dot_eigen n v hg,mulVec_smul,geom_leg_casimir,smul_mulVec,one_mulVec,smul_smul] at he
  funext s;have z:=congrFun he s
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at z ⊢
  unfold crossCoeff;linear_combination z

#print axioms cross_squared
#print axioms flux_cross_casimir
end
end LQG.Canonical.SpinCross
