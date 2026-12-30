import LQG.Geometry.CasimirBendingClock
/-! A closed physical operator precession equation that does not divide
by cut j. It therefore applies also to singular classical cuts whose
resultant vanishes. The -i term is fixed by magnetic ordering. -/
namespace LQG.Geometry.MagneticBendingPrecession
open Std Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations (Axis)
open LQG.Geometry.CutVectorSelection (cyc prev)
open LQG.Geometry.CutCasimirTransport LQG.Geometry.MagneticCutTransitions
open LQG.Geometry.LabeledPauliEdges (Config Wf)
variable {A S R:Type} [CommRing R]
def leftCross (J:Trio S R) (v:Axis→Wave S R) (a:Axis):Wave S R:=
 sub (J (cyc a) (v (prev a))) (J (prev a) (v (cyc a)))

theorem ordered (i h:R) (ii:i*i= -1) (hh:2*h=1) (j v:Trio S R)
 (jl:∀a,lin (j a)) (vl:∀a,lin (v a)) (cov:Cov i j v) (a:Axis) (f:Wave S R):
 sm (i*h) (sub (cas j (v a f)) (v a (cas j f)))=
 sub (leftCross j (fun b=>v b f) a) (sm i (v a f)) := by
 have c:=cas_vector i ii j v jl vl cov a f
 have p:=cov (cyc a) (prev a) f;have q:=cov (prev a) (cyc a) f
 funext s;have e:=congrFun c s;have ep:=congrFun p s;have eq:=congrFun q s
 cases a <;> simp only [cyc,prev,alt,leftCross,add,sm,sub,bend] at * <;> grind

variable [DecidableEq A]
theorem genuine (i h:R) (ii:i*i= -1) (hh:2*h=1) (u v:List A) (v0:v.Nodup)
 (inc:∀a,a∈u→a∈v) (a:Axis) (ψ:Wf A R):
 sm (i*h) (sub (cas (J i h v) (J i h u a ψ)) (J i h u a (cas (J i h v) ψ)))=
 sub (leftCross (J i h v) (fun b=>J i h u b ψ) a) (sm i (J i h u a ψ)) :=
 ordered i h ii hh _ _ (Jlin i h v) (Jlin i h u) (genuine_vector i h ii hh u v v0 inc) a ψ
#print axioms genuine
end LQG.Geometry.MagneticBendingPrecession
