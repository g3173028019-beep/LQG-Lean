import LQG.Canonical.SpecialLoopInsertionMatrix
import LQG.Canonical.HalfArrayExchange
/-! Open the actual fundamental loop on the chosen wedge. The new flags
are both taken outgoing by the SU(2) symplectic tensor. Haar
orthogonality of fundamental coefficients supplies a factor 1/2;
therefore no square roots enter the open array itself. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Kinematics.Graph LQG.Geometry.HalfSpinActual
open LQG.Canonical.SpecialLoop LQG.Geometry.FiniteLegLift
abbrev Pair:=Fin 2×Fin 2
abbrev Four:=Pair×Pair
def eps (i j:Fin 2):ℂ:=if i=0 then (if j=1 then 1 else 0) else (if j=0 then -1 else 0)
def R (w:Pair→ℂ) (z:Four):ℂ:=
  (eps z.1.2 z.2.2*w (z.2.1,z.1.1)-eps z.1.1 z.2.2*w (z.1.2,z.2.1))/2
def closed (g:SU2) (v:Four→ℂ) (p:Pair):ℂ:=
  ∑k:Fin 2,∑a:Fin 2,∑b:Fin 2,g.val k a*v (p,(a,b))*eps k b
def traceInsert (g:SU2) (w:Pair→ℂ) (p:Pair):ℂ:=
  (∑a:Fin 2,(g.val p.2 a*w (a,p.1)-g.val p.1 a*w (p.2,a)))/2
theorem R_symmetric (w:Pair→ℂ) (p:Pair) (a b:Fin 2):R w (p,(a,b))=R w (p,(b,a)):=by
  rcases p with ⟨r,s⟩;fin_cases r <;>fin_cases s <;>fin_cases a <;>fin_cases b <;>norm_num [R,eps]
theorem contract (g:SU2) (w:Pair→ℂ) (p:Pair):closed g (R w) p=traceInsert g w p:=by
  rcases p with ⟨r,s⟩;fin_cases r <;>fin_cases s <;>
    simp [closed,traceInsert,R,eps,Fin.sum_univ_two] <;>ring
def bits (p q:Pair):B:=![p.1,p.2,q.1,q.2]
def slice (w:B→ℂ) (q:Pair) (p:Pair):ℂ:=w (bits p q)
theorem swap_bits (r s t u:Fin 2):
    (bits (r,s) (t,u)) ∘ Equiv.swap (0:Fin 4) 1=bits (s,r) (t,u):=by
  funext k;fin_cases k <;>rfl
theorem update_bits (r s t u a:Fin 2):
    Function.update (bits (r,s) (t,u)) (0:Fin 4) a=bits (a,s) (t,u):=by
  funext k;fin_cases k <;>simp [Function.update,bits]
theorem placed (g:SU2) (w:B→ℂ) (r s t u:Fin 2):
    (hol 0 g*ᵥw) (bits (r,s) (t,u))=∑a:Fin 2,g.val r a*w (bits (a,s) (t,u)):=by
  unfold hol;rw [action];simp only [update_bits];rfl
theorem grasp (w:B→ℂ) (r s t u:Fin 2):
    (LQG.Canonical.WedgeDynamics.D 0 1*ᵥw) (bits (r,s) (t,u))=
      (1/2:ℂ)*w (bits (s,r) (t,u))-(1/4:ℂ)*w (bits (r,s) (t,u)):=by
  change (HalfArray.dip 0 1*ᵥw) _=_
  rw [HalfArray.exchange 0 1 (by decide)];simp only [HalfArray.swap,swap_bits]
theorem from_grow (g:SU2) (w:B→ℂ) (p q:Pair):
    grow 0 1 w g (bits p q)=closed g (R (slice w q)) p:=by
  rcases p with ⟨r,s⟩;rcases q with ⟨t,u⟩
  rw [←acts,intrinsic 0 1 (by decide),contract]
  simp only [LQG.Geometry.ALGauss.br,sub_mulVec,Pi.sub_apply,←mulVec_mulVec,grasp,placed]
  simp only [Fin.sum_univ_two,traceInsert,slice,grasp];ring
#print axioms R_symmetric
#print axioms contract
#print axioms from_grow
end
end LQG.Canonical.ChildOpen
