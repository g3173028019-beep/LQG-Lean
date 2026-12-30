import LQG.Kinematics.MatterHoppingSpectrum
import LQG.Kinematics.MatterNoncommutingLoopFrame
/-! Not just a parity label on matter occupation. Evaluate all three
genuine SU(2) Casimir derivatives from exact Weyl translates of the
open edge. For axis J=i σ_a use the pole-free Cayley parametrization
(16−t²+8t J)/(16+t²) through 1: its derivative at zero is J/2,
the usual half-spin generator. The second central difference divided
by t² is exactly −4/(16+t²) on the separated component and vanishes
on either doublon; no formal infinitesimal was assumed in the input. -/
namespace LQG.Kinematics.Matter.Fock
open TwoPetal ClosedCarrier ClosedCarrier.Laws
universe u
variable {K:Type u} [Lean.Grind.Field K] (s:Scalars K)
inductive Axis | x | y | z
def generator:Axis→U s
  | .x=>phaseFrame s*flipFrame s
  | .y=>flipFrame s
  | .z=>phaseFrame s
theorem xmat:(generator s .x).val=⟨0,s.i,s.i,0⟩:=by
  change ((phaseFrame s).val.prod (flipFrame s).val)=_;apply M.ext <;> dsimp [phaseFrame,flipFrame,eps,M.prod] <;> grind
theorem numerals:s.bar (4:K)=4 ∧ s.bar (8:K)=8 ∧ s.bar (16:K)=16:=by
  have z:s.bar (2:K)=2:=by rw [show (2:K)=1+1 from by grind,s.add,s.one]
  have f:s.bar (4:K)=4:=by rw [show (4:K)=2*2 from by grind,s.mul,z]
  have e:s.bar (8:K)=8:=by rw [show (8:K)=4*2 from by grind,s.mul,z,f]
  exact ⟨f,e,by rw [show (16:K)=8*2 from by grind,s.mul,z,e]⟩
def den (t:K):K:=16+t*t
def cPart (t:K):K:=(16-t*t)*(den t)⁻¹
def dPart (t:K):K:=(8*t)*(den t)⁻¹
theorem inv_real {x:K} (h:s.bar x=x) (ne:x≠0):s.bar x⁻¹=x⁻¹:=by
  have iv:=Lean.Grind.Field.mul_inv_cancel ne;have k:=congrArg s.bar iv;rw [s.mul,s.one,h] at k;grind
theorem den_real {t:K} (real:s.bar t=t):s.bar (den t)=den t:=by rw [den,s.add,s.mul,real,(numerals s).2.2]
theorem no_real_pole (p:Positive s) (four:(4:K)≠0) {t:K} (real:s.bar t=t):den t≠0:=by
  intro z;unfold den at z;exact four (p 4 t (by rw [(numerals s).1,real];grind)).1
def circle (i:Axis) (c d:K) (cr:s.bar c=c) (dr:s.bar d=d) (unit:c*c+d*d=1):U s:=
  ⟨pencil (generator s i).val c d,by
    have ii:=s.isq;cases i <;> constructor
    · rw [xmat];dsimp [pencil,scalar,M.scale,M.eye,M.add,M.det];grind
    · rw [xmat];apply M.ext <;> dsimp [pencil,scalar,M.scale,M.eye,M.add,dagger,M.adj] <;>
        simp only [s.add,s.mul,s.bar_i,s.zero,s.one,s.neg,cr,dr] <;> grind
    · dsimp [generator,pencil,scalar,M.scale,flipFrame,eps,M.eye,M.add,M.det];grind
    · apply M.ext <;> dsimp [generator,pencil,scalar,M.scale,flipFrame,eps,M.eye,M.add,dagger,M.adj] <;>
        simp only [s.add,s.mul,s.zero,s.one,s.neg,cr,dr] <;> grind
    · dsimp [generator,pencil,scalar,M.scale,phaseFrame,M.eye,M.add,M.det];grind
    · apply M.ext <;> dsimp [generator,pencil,scalar,M.scale,phaseFrame,M.eye,M.add,dagger,M.adj] <;>
        simp only [s.add,s.mul,s.zero,s.one,s.neg,s.bar_i,cr,dr] <;> grind⟩
def curve (i:Axis) (t:K) (real:s.bar t=t) (ok:den t≠0):U s:=
  circle s i (cPart t) (dPart t)
    (by have f:s.bar (16-t*t)=16-t*t:=by
          rw [show (16:K)-t*t=16+(-(t*t)) from by grind,s.add,s.neg,s.mul,real,(numerals s).2.2]
        rw [cPart,s.mul,f,inv_real s (den_real s real) ok])
    (by rw [dPart,s.mul,s.mul,(numerals s).2.1,real,inv_real s (den_real s real) ok])
    (by have inverse:=Lean.Grind.Field.mul_inv_cancel ok;dsimp [cPart,dPart,den] at *;grind)
theorem plusminus (t:K):den (-t)=den t ∧ cPart (-t)=cPart t ∧ dPart (-t)= -dPart t:=by
  have w:den (-t)=den t:=by dsimp [den];grind
  refine ⟨w,?_,?_⟩ <;> dsimp only [cPart,dPart] <;> rw [w] <;> grind
def negReal {t:K} (h:s.bar t=t):s.bar (-t)= -t:=by rw [s.neg,h]
def negOk {t:K} (h:den t≠0):den (-t)≠0:=by rw [(plusminus t).1];exact h
def delta (p q r:Sector K):Sector K:=
  ⟨p.left+q.left-2*r.left,(p.mixed.add q.mixed).sub (M.scale 2 r.mixed),p.right+q.right-2*r.right⟩
def rescale (k:K) (p:Sector K):Sector K:=⟨k*p.left,M.scale k p.mixed,k*p.right⟩
def occupied (p:Coeff K):Coeff K:=⟨0,p.separated,0⟩
theorem field_jet (i:Axis) (t:K) (re:s.bar t=t) (ok:den t≠0) (p:Coeff K) (a:U s):
    rescale (den t) (delta (field s p (curve s i t re ok*a))
      (field s p (curve s i (-t) (negReal s re) (negOk ok)*a)) (field s p a))=
      rescale (-4*t*t) (field s (occupied p) a):=by
  have inv:=Lean.Grind.Field.mul_inv_cancel ok
  have c:den t*(cPart t-1)= -2*t*t:=by dsimp [cPart,den] at inv ⊢;grind
  have p1: (curve s i t re ok*a).val=(pencil (generator s i).val (cPart t) (dPart t)).prod a.val:=rfl
  have p2:(curve s i (-t) (negReal s re) (negOk ok)*a).val=(pencil (generator s i).val (cPart t) (-dPart t)).prod a.val:=by
    change (pencil _ (cPart (-t)) (dPart (-t))).prod a.val=_;rw [(plusminus t).2.1,(plusminus t).2.2]
  apply Sector.ext
  · dsimp [rescale,delta,field,occupied];grind
  · dsimp only [rescale,delta,field,occupied,packet,line];rw [p1,p2]
    apply M.ext <;> dsimp [pencil,scalar,M.scale,M.add,M.sub,M.prod,M.eye,eps] <;> grind
  · dsimp [rescale,delta,field,occupied];grind
/-- Exact error of the scalar Casimir coefficient at a finite real
Cayley step, all three directions included (no division at t=0). -/
theorem laplace_coefficient (t:K) (ok:den t≠0):
    4*(12*(den t)⁻¹)-3= -3*t*t*(den t)⁻¹:=by
  have e:=Lean.Grind.Field.mul_inv_cancel ok;dsimp [den] at *;grind
#print axioms no_real_pole
#print axioms field_jet
#print axioms laplace_coefficient
end LQG.Kinematics.Matter.Fock
