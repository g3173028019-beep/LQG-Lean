import LQG.Kinematics.KSActualQuaternionPorts
/-! Any finite polynomial cylinder is a linear combination of
coordinate monomials. On its tensor coefficient bank the generator is
the Leibniz sum over occurrences, even when the same link reappears.
The cross terms from different slots cancel in the nested bracket. -/
namespace LQG.Kinematics.KS
open Lean.Grind
open LQG.Kinematics.AnalyticMesh.FaceElimination.Grid.Classic (Slot coord)
open LQG.Kinematics.PetalOrientation (Q)
variable {R P:Type}[CommRing R]
def Index {P:Type}:List P→Type | []=>Unit | _::xs=>Slot×Index xs
def T (K:P→Mono R):(xs:List P)→(Index xs→R)→Index xs→R
 | [],_,_=>0
 | p::ps,f,(c,t)=>(K p).coeff c*f ((K p).ix c,t)+T K ps (fun u=>f (c,u)) t
def readTensor (q:P→Q R):(xs:List P)→Index xs→R
 | [],_=>1 | p::ps,(c,t)=>coord (q p) c*readTensor q ps t
theorem T_add (K:P→Mono R)(ps:List P)(f g:Index ps→R)(z:Index ps):
 T K ps (fun i=>f i+g i) z=T K ps f z+T K ps g z:=by
 induction ps with
 | nil=>simp [T] <;> grind
 | cons o xs ih=>rcases z with ⟨c,t⟩;dsimp only [T];rw [ih (fun i=>f (c,i)) (fun i=>g (c,i))];grind
theorem T_scale (K:P→Mono R)(ps:List P)(a:R)(f:Index ps→R)(z:Index ps):
 T K ps (fun i=>a*f i) z=a*T K ps f z:=by
 induction ps with
 | nil=>simp [T] <;> grind
 | cons p ps ih=>rcases z with ⟨c,t⟩;dsimp only [T];rw [ih (fun i=>f (c,i))];grind
private theorem compose (K L:P→Mono R)(p:P)(xs:List P)(f:Index (p::xs)→R)(c:Slot)(t:Index xs):
 T K (p::xs) (T L (p::xs) f) (c,t)=
 use (K p) (use (L p) (fun d=>f (d,t))) c+
 (K p).coeff c*T L xs (fun y=>f ((K p).ix c,y)) t+
 (L p).coeff c*T K xs (fun y=>f ((L p).ix c,y)) t+
 T K xs (T L xs (fun y=>f (c,y))) t:=by
 dsimp only [T,use]
 rw [T_add K xs (fun u=>(L p).coeff c*f ((L p).ix c,u)) (T L xs (fun u=>f (c,u))),T_scale];grind
theorem all_bracket (K L N:P→Mono R)
 (eq:∀p f c,use (K p) (use (L p) f) c-use (L p) (use (K p) f) c=use (N p) f c)
 (ps:List P)(f:Index ps→R)(z:Index ps):
 T K ps (T L ps f) z-T L ps (T K ps f) z=T N ps f z:=by
 induction ps with
 | nil=>simp [T] <;> grind
 | cons p xs ih=>
   rcases z with ⟨c,t⟩
   rw [compose K L,compose L K];change _=(N p).coeff c*f ((N p).ix c,t)+T N xs (fun u=>f (c,u)) t
   have head:=eq p (fun d=>f (d,t)) c
   change _-_=(N p).coeff c*f ((N p).ix c,t) at head
   have tail:=ih (fun y=>f (c,y)) t;grind
theorem times_T (K:P→Mono R)(ps:List P)(a:R)(f:Index ps→R)(z:Index ps):
 T (fun p=>times a (K p)) ps f z=a*T K ps f z:=by
 induction ps with
 | nil=>simp [T] <;> grind
 | cons p xs ih=>rcases z with ⟨c,t⟩;dsimp only [T];rw [ih (fun u=>f (c,u)) t];dsimp only [times];grind
def rawFlux (g:P→Ports)(ps:List P)(i:Axis)(f:Index ps→R):Index ps→R:=T (fun p=>edge i (g p)) ps f
def comm {W:Type}(K L:(W→R)→W→R)(f:W→R):W→R:=fun z=>K (L f) z-L (K f) z
theorem secondary (g:P→Ports)(ps:List P)(i:Axis)(f:Index ps→R):
 comm (rawFlux g ps i) (rawFlux g ps (next i)) f=T (fun p=>edge2 i (g p)) ps f:=by
 funext z;apply all_bracket;intro p a s;exact bracket i (sign (g p).1) (-sign (g p).2) a s
theorem triple (g:P→Ports)(ps:List P)(i:Axis)(f:Index ps→R)(z:Index ps):
 comm (rawFlux g ps (next i)) (comm (rawFlux g ps i) (rawFlux g ps (next i))) f z=4*rawFlux g ps i f z:=by
 change rawFlux g ps (next i) (comm _ _ f) z-comm _ _ (rawFlux g ps (next i) f) z=_
 rw [secondary,secondary]
 calc _=T (fun p=>times 4 (edge i (g p))) ps f z:=all_bracket _ _ _ (fun p a s=>signed_double i (g p) a s) ps f z
      _=_:=times_T _ ps 4 f z
#print axioms all_bracket
#print axioms triple
end LQG.Kinematics.KS
