import LQG.Kinematics.ProperMeridianWilsonProjection
/-! Higher-spin four-link observables retain information lost by the
fundamental projected Wilson trace. Endpoint exchange moves the basepoint
of BOTH loops; in general the mixed trace at the second pole is not the
one at the first. We compute the whole signed-stabilizer orbit for every
scalar function of the product holonomy trace, before specializing to
characters and moments. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
def changePole (e:Bool) (A:Bank R):Bank R:=fun i=>oriented e (A i)
def basedMix (A:Bank R) (e:Bool):R:=connectedState (changePole e A)
theorem sameProduct (A:Bank R) (e:Bool):productState (changePole e A)=productState A:=by
  have v:=product_stable (make false false false e) A
  have f:pull (make false false false e) A=changePole e A:=by
    funext i;obtain ⟨a,b⟩:=i;cases a <;> cases b <;> rfl
  rwa [f] at v

private theorem loops_move (A:Bank R) (s x y e c:Bool):
    loop (pull (make s x y e) A) c=
      oriented (if c then y else x) (loop (changePole e A) (c.xor s)):=by
  have flip (p q:Spin R):q*p⁻¹=(p*q⁻¹)⁻¹:=by rw [inv_mul,inv_inv]
  cases c <;> cases s <;> cases x <;> cases y <;> first | rfl | exact flip _ _

private theorem traces_four (p q:Spin R) (x y:Bool):
    (oriented x p*oriented y q).val.tr=
      if x.xor y then p.val.tr*q.val.tr-(p*q).val.tr else (p*q).val.tr:=by
  have a:=skein p q
  have b:=skein q p
  have c:(p*q).val.tr=(q*p).val.tr:=Q.tr_cyclic ..
  have d:(p*q⁻¹).val.tr=(q⁻¹*p).val.tr:=Q.tr_cyclic ..
  have i:=reverse_trace (q*p)
  rw [inv_mul] at i
  cases x <;> cases y <;> dsimp [oriented] <;> grind

def other (P z:R) (b:Bool):R:=if b then P-z else z
theorem moved_trace (A:Bank R) (s x y e:Bool):connectedState (pull (make s x y e) A)=
    other (productState A) (basedMix A e) (x.xor y):=by
  dsimp only [connectedState];rw [loops_move,loops_move]
  simp only [ite_true]
  rw [traces_four]
  have v:=sameProduct A e
  dsimp only [productState,character] at v
  have c:(loop (changePole e A) true*loop (changePole e A) false).val.tr=
         (loop (changePole e A) false*loop (changePole e A) true).val.tr:=Q.tr_cyclic ..
  cases s <;> cases b:x.xor y <;> dsimp [other,basedMix,connectedState,productState,character] <;> grind

def orbitFour (f:R→R) (A:Bank R):R:=
  f (basedMix A false)+f (productState A-basedMix A false)+
  f (basedMix A true)+f (productState A-basedMix A true)
theorem proper_four (f:R→R) (A:Bank R):
    properSum (fun C=>f (connectedState C)) A=2*orbitFour f A:=by
  dsimp only [properSum,sumBool,proper];simp only [moved_trace]
  dsimp [orbitFour,other];grind
theorem all_four (f:R→R) (A:Bank R):
    residual (fun C=>f (connectedState C)) A=4*orbitFour f A:=by
  dsimp only [residual,sumBool];simp only [moved_trace]
  dsimp [orbitFour,other];grind

#print axioms moved_trace
#print axioms proper_four
#print axioms all_four
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
