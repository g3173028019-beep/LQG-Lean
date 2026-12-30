import LQG.Canonical.IteratedHolonomyFlux
import LQG.Canonical.ActualChildGauss
/-! At a six-flag node the regulated flux on one of the four OLD
flags commutes with closing the pre-existing loop. The following
second insertion is consequently computed on the same final
holonomies in both orders, without discarding its two new flags. -/
namespace LQG.Canonical.ChildOpen.Untouched
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.HalfSpinActual (B)
open LQG.Geometry.ALFinite LQG.Geometry.WedgeFlux
open LQG.Kinematics.Graph (SU2)
def sixOld(p:B)(u:Pair):Index 6:=![p 0,p 1,p 2,p 3,u.1,u.2]
def takeOld (u:Pair) (v:Index 6→ℂ) (p:B):ℂ:=v (sixOld p u)
theorem atOld (p:B) (u:Pair) (i:Fin 4):sixOld p u (Fin.castAdd 2 i)=p i:=by fin_cases i <;>rfl
theorem update (p:B) (u:Pair) (i:Fin 4) (t:Fin 2):
    Function.update (sixOld p u) (Fin.castAdd 2 i) t=sixOld (Function.update p i t) u:=by
  funext k;fin_cases i <;>fin_cases k <;>simp [sixOld,Function.update_apply]
theorem old_J (u:Pair) (v:Index 6→ℂ) (i:Fin 4) (a:Axis):
    takeOld u (leg (Fin.castAdd 2 i) a*ᵥv)=leg i a*ᵥtakeOld u v:=by
  funext q;simp only [takeOld,actual_J,atOld,update]
theorem old_hands (u:Pair) (v:Index 6→ℂ) (i j:Fin 4) (k:Fin 3):
    takeOld u (Iterate.hands (Fin.castAdd 2 i) (Fin.castAdd 2 j) k*ᵥv)=SpecialLoop.hands i j k*ᵥtakeOld u v:=by
  have sub(x y:Index 6→ℂ):takeOld u (x-y)=takeOld u x-takeOld u y:=rfl
  unfold Iterate.hands SpecialLoop.hands;cases SpecialLoop.ax k <;>
    simp only [crossOp,sub_mulVec,sub,←mulVec_mulVec,old_J]
theorem local_grow (u:Pair) (v:Index 6→ℂ) (i j:Fin 4) (g:SU2):
    takeOld u (Iterate.grow (Fin.castAdd 2 i) (Fin.castAdd 2 j) v g)=SpecialLoop.grow i j (takeOld u v) g:=by
  funext p;simp only [takeOld,Iterate.grow,SpecialLoop.grow,SpecialLoop.synth]
  apply sum_congr rfl;intro k _;rw [show (Iterate.hands (Fin.castAdd 2 i) (Fin.castAdd 2 j) k*ᵥv) (sixOld p u)=
    (SpecialLoop.hands i j k*ᵥtakeOld u v) p from congrFun (old_hands u v i j k) p]
def close (v:Index 6→ℂ) (g:SU2):B→ℂ:=
  ∑k:Fin 2,∑a:Fin 2,∑b:Fin 2,(g.val k a*eps k b) •takeOld (a,b) v
theorem close_first (w:B→ℂ) (g:SU2):close (lift w) g=SpecialLoop.grow 0 1 w g:=by
  funext t
  let q:Pair:=(t 2,t 3);let p:Pair:=(t 0,t 1)
  have e:bits p q=t:=by funext k;fin_cases k <;>rfl
  rw [←e,from_grow]
  simp only [close,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,closed]
  apply sum_congr rfl;intro k _;apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _
  change g.val k a*eps k b*R (slice w q) (p,(a,b))=g.val k a*R (slice w q) (p,(a,b))*eps k b
  ring
theorem close_old_action (i j:Fin 4) (v:Index 6→ℂ) (h g:SU2):
    close (Iterate.grow (Fin.castAdd 2 i) (Fin.castAdd 2 j) v h) g=SpecialLoop.grow i j (close v g) h:=by
  have shape (w:B→ℂ):SpecialLoop.grow i j w h=SpecialLoop.loopOp i j h*ᵥw:=funext (fun p=>(SpecialLoop.acts _ _ _ _ _).symm)
  simp only [close,local_grow,shape,Matrix.mulVec_sum,mulVec_smul]
theorem after_first (i j:Fin 4) (w:B→ℂ) (g h:SU2):
    close (Iterate.grow (Fin.castAdd 2 i) (Fin.castAdd 2 j) (lift w) h) g=
    SpecialLoop.grow i j (SpecialLoop.grow 0 1 w g) h:=by rw [close_old_action,close_first]
#print axioms old_J
#print axioms close_old_action
#print axioms after_first
end
end LQG.Canonical.ChildOpen.Untouched
