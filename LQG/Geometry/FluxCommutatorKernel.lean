import LQG.Geometry.CollectiveMagneticPolynomial
/-! Derive all sitewise SU(2) brackets, including the same-slot
commutator, directly on arbitrary entangled magnetic waves. No assumption
of classical commuting face fluxes is made. -/
namespace LQG.Geometry.FluxCommutatorKernel
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations LQG.Geometry.LabeledPauliEdges
open LQG.Geometry.NamedMagneticPauli
variable {R A:Type} [CommRing R] [DecidableEq A]

def cross (i:R) (a:A) : Axis→Axis→Wf A R→Wf A R
  | .x,.y,f=>one i a .z f | .y,.z,f=>one i a .x f | .z,.x,f=>one i a .y f
  | .y,.x,f=>fun s=> -(one i a .z f s) | .z,.y,f=>fun s=> -(one i a .x f s)
  | .x,.z,f=>fun s=> -(one i a .y f s) | _,_,_=>fun _=>0
def next : Axis→Bool→Bool | .x,b | .y,b=> !b | .z,b=>b
def phase (i:R) : Axis→Bool→R
  | .x,_=>1 | .y,false=> -i | .y,true=>i | .z,false=>1 | .z,true=> -1

theorem explicit_one (i:R) (p:A) (k:Axis) (f:Wf A R) (s:Config A) :
    one i p k f s=phase i k (s p)*f (put s p (next k (s p))) := by
  cases k <;> cases e:s p <;> simp [one,pauli,phase,next,e] <;> grind
theorem put_same (s:Config A) (p:A) (a b:Bool) : put (put s p a) p b=put s p b := by
  funext j;unfold put;by_cases e:j=p <;> simp [e]
theorem put_distinct (s:Config A) {p q:A} (hp:p≠q) (a b:Bool) :
    put (put s p a) q b=put (put s q b) p a := by
  funext j;unfold put;by_cases e:j=p <;> by_cases d:j=q <;> simp_all

theorem disjoint_slots (i:R) {p q:A} (hp:p≠q) (k l:Axis) (f:Wf A R) (s:Config A) :
    one i p k (one i q l f) s=one i q l (one i p k f) s := by
  have e1:∀b,put s p b q=s q:=by intro b;simp [put,Ne.symm hp]
  have e2:∀b,put s q b p=s p:=by intro b;simp [put,hp]
  simp only [explicit_one,e1,e2,put_distinct s hp];grind

theorem same_slot (i:R) (hi:i*i= -1) (p:A) (k l:Axis) (f:Wf A R) (s:Config A) :
    one i p k (one i p l f) s-one i p l (one i p k f) s=2*i*cross i p k l f s := by
  have ep:∀b,put s p b p=b:=by intro b;simp [put]
  have eq:put s p (s p)=s:=by funext j;unfold put;split <;> grind
  cases k <;> cases l <;> cases h:s p <;>
    simp [cross,explicit_one,ep,put_same,phase,next,h] <;> grind

theorem bracket (i:R) (hi:i*i= -1) (p q:A) (k l:Axis) (f:Wf A R) (s:Config A) :
    one i p k (one i q l f) s-one i q l (one i p k f) s=
      if p=q then 2*i*cross i p k l f s else 0 := by
  by_cases h:p=q
  · subst q;simp only [ite_true];exact same_slot i hi p k l f s
  · rw [disjoint_slots i h];simp [h];grind

#print axioms bracket
end LQG.Geometry.FluxCommutatorKernel
