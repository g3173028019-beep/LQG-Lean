import LQG.SpinFoam.MelonFoldTraceDifferential

/-! Real phase rank at a simple six-trace character fold. Complex traces
have rank five, but the six real eigenphase variations d arg r + γ d log|r|
can still be arbitrary. The complex normal C_e is the fold trace normal
times r_e−r_e⁻¹. Two noncollinear normal coefficients suffice, independently
of γ and of the other four prescribed phase velocities. This reflects
actual six-spin frequencies; no extra independent Lorentz matrices. -/
namespace LQG.SpinFoam.ClosedTransport.FoldReal
open Lean.Grind

private abbrev C (K : Type) := K×K
variable {K:Type} [Field K]

def addC (z w:C K) : C K := (z.1+w.1,z.2+w.2)
def timesC (z w:C K) : C K := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def scaleC (k:K) (z:C K) : C K := (k*z.1,k*z.2)
def signedArea (z w:C K) : K := z.1*w.2-z.2*w.1
def phase (γ:K) (v:C K) : K := γ*v.1+v.2
def logLift (γ μ x:K) : C K := (x,μ-γ*x)

theorem prescribed_phase (γ μ x:K) : phase γ (logLift γ μ x)=μ := by
  unfold phase logLift;grind

/-- Adjusting the real log modulus at constant return phase multiplies
the complex normal by 1−iγ; it does not alter collinearity. -/
def fixedPhaseNormal (γ:K) (c:C K) : C K := timesC c (1,-γ)

theorem fixed_phase_determinant (γ:K) (c d:C K) :
    signedArea (fixedPhaseNormal γ c) (fixedPhaseNormal γ d)=(1+γ^2)*signedArea c d := by
  unfold signedArea fixedPhaseNormal timesC;grind

theorem phase_constraint_split (γ μ x:K) (c:C K) :
    timesC c (logLift γ μ x)=addC (timesC c (0,μ)) (scaleC x (fixedPhaseNormal γ c)) := by
  apply Prod.ext <;> simp only [addC,timesC,logLift,scaleC,fixedPhaseNormal] <;> grind

/-- Solve the physical complex normal equation with any two prescribed
phase values and the actual contribution b of the other four faces. -/
theorem lift_last_two_phases (γ μ ν:K) (c d b:C K) (hp:signedArea c d≠0)
    (hg:1+γ^2≠0) :
    ∃p q:C K, phase γ p=μ ∧ phase γ q=ν ∧
      addC b (addC (timesC c p) (timesC d q))=(0,0) := by
  let U:=fixedPhaseNormal γ c
  let V:=fixedPhaseNormal γ d
  let B:=addC b (addC (timesC c (0,μ)) (timesC d (0,ν)))
  let D:=signedArea U V
  have DN:D≠0 := by
    unfold D U V
    rw [fixed_phase_determinant];grind
  let x:=(-B.1*V.2+B.2*V.1)/D
  let y:=(-U.1*B.2+U.2*B.1)/D
  have row1:B.1+x*U.1+y*V.1=0 := by
    have H:=Field.mul_inv_cancel DN
    change signedArea U V*D⁻¹=1 at H
    unfold signedArea at H
    unfold x y
    simp only [Field.div_eq_mul_inv]
    grind only
  have row2:B.2+x*U.2+y*V.2=0 := by
    have H:=Field.mul_inv_cancel DN
    change signedArea U V*D⁻¹=1 at H
    unfold signedArea at H
    unfold x y
    simp only [Field.div_eq_mul_inv]
    grind only
  refine ⟨logLift γ μ x,logLift γ ν y,prescribed_phase ..,prescribed_phase ..,?_⟩
  rw [phase_constraint_split,phase_constraint_split]
  change B.1+x*U.1+y*V.1=0 at row1
  change B.2+x*U.2+y*V.2=0 at row2
  unfold B addC at row1 row2
  apply Prod.ext <;> simp only [addC,scaleC] <;> grind

/-- Converse: if the normal is a single complex direction times
real coefficients then admissible phase data obey a real linear
constraint. Stating this for any length covers the six actual nodes. -/
def listSumC : List (C K)→ C K
 | []=>(0,0)
 | z::zs=>addC z (listSumC zs)

def weightedVel (p:List (K×C K)) : C K :=
  listSumC (p.map fun (k,v)=>scaleC k v)

theorem normal_factor (n:C K) (p:List (K×C K)) :
    listSumC (p.map fun (k,v)=>timesC (scaleC k n) v)=timesC n (weightedVel p) := by
  induction p with
  | nil => apply Prod.ext <;> simp [listSumC,weightedVel,timesC] <;> grind
  | cons u p ih =>
    rcases u with ⟨k,v⟩
    change addC (timesC (scaleC k n) v) _=timesC n (addC (scaleC k v) (weightedVel p))
    rw [ih]
    apply Prod.ext <;> simp only [addC,timesC,scaleC] <;> grind

theorem normal_collinear_phase (γ:K) (n:C K) (p:List (K×C K))
    (hn:n.1^2+n.2^2≠0) (eq:listSumC (p.map fun (k,v)=>timesC (scaleC k n) v)=(0,0)) :
    phase γ (weightedVel p)=0 := by
  rw [normal_factor] at eq
  have A:=congrArg Prod.fst eq;have B:=congrArg Prod.snd eq
  simp only [timesC] at A B
  let v:=weightedVel p
  change n.1*v.1-n.2*v.2=0 at A
  change n.1*v.2+n.2*v.1=0 at B
  have X:(n.1^2+n.2^2)*v.1=0 := by
    calc _ = n.1*(n.1*v.1-n.2*v.2)+n.2*(n.1*v.2+n.2*v.1) := by grind only
         _ = _ := by rw [A,B];grind
  have Y:(n.1^2+n.2^2)*v.2=0 := by
    calc _ = n.1*(n.1*v.2+n.2*v.1)-n.2*(n.1*v.1-n.2*v.2) := by grind only
         _ = _ := by rw [A,B];grind
  change γ*v.1+v.2=0
  grind

theorem phase_of_weighted_sum (γ:K) (p:List (K×C K)) :
    phase γ (weightedVel p)=(p.map fun (k,v)=>k*phase γ v).sum := by
  induction p with
  | nil => simp [phase,weightedVel,listSumC];grind
  | cons u p ih =>
    rcases u with ⟨k,v⟩
    change phase γ (addC (scaleC k v) (weightedVel p))=k*phase γ v+_
    calc
      _ = k*phase γ v + phase γ (weightedVel p) := by unfold phase addC scaleC;grind
      _ = _ := congrArg (fun a:K=>k*phase γ v+a) ih

#print axioms lift_last_two_phases
#print axioms normal_collinear_phase
#print axioms phase_of_weighted_sum
end LQG.SpinFoam.ClosedTransport.FoldReal
