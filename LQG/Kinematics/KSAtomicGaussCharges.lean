import LQG.Kinematics.KSResidualChargedNetwork
/-! The infinitesimal finite charged-network character is exactly
the sum of its actual aggregated vertex weights, not one independent
charge per endpoint occurrence. Works with repeated holonomies and
matter insertions at the very same vertex. -/
namespace LQG.Kinematics.KS.OneRank.Charged
open Lean.Grind
variable {R P E:Type}[CommRing R][DecidableEq P]
def sites (e:Endpoints E P):List (Factor P E)→List P
 | []=>[] | .line v _ _::ks=>e.source v::e.target v::sites e ks | .matter p _ _::ks=>p::sites e ks
theorem signed_add (i:Bool)(u v:R):signed i (u+v)=signed i u+signed i v:=by cases i <;> dsimp [signed] <;> grind
theorem total_add (e:Endpoints E P)(rho tau:P→R)(ks:List (Factor P E)):
 total e (fun v=>rho v+tau v) ks=total e rho ks+total e tau ks:=by
 induction ks with
 | nil=>dsimp [total];grind
 | cons u xs ih=>dsimp only [total];rw [ih];cases u <;> simp only [rate,signed_add];all_goals grind
theorem total_on (e:Endpoints E P)(rho tau:P→R)(ks:List (Factor P E))(h:∀v∈sites e ks,rho v=tau v):
 total e rho ks=total e tau ks:=by
 induction ks with
 | nil=>rfl
 | cons q qs ih=>
  cases q with
  | line v a b=>
   have A:=h (e.source v) (by simp [sites]);have B:=h (e.target v) (by simp [sites])
   dsimp only [total,rate];rw [A,B,ih (fun x hx=>h x (by simp [sites,hx]))]
  | matter v d c=>
   have A:=h v (by simp [sites]);dsimp only [total,rate];rw [A,ih (fun x hx=>h x (by simp [sites,hx]))]
theorem empty_rate (e:Endpoints E P)(ks:List (Factor P E)):total e (fun _=>(0:R)) ks=0:=by
 have H:=total_add e (fun _=>(0:R)) (fun _=>(0:R)) ks
 have eq:(fun _:P=>(0:R)+0)=(fun _=>0):=by funext x;grind
 rw [eq] at H;grind
def project (S:List P)(a:P→R)(x:P):R:=if x∈S then a x else 0
def pairing (e:Endpoints E P)(ks:List (Factor P E))(a:P→R):List P→R
 | []=>0 | p::ps=>a p*total e (point p (1:R)) ks+pairing e ks a ps
theorem exact_points (e:Endpoints E P)(ks:List (Factor P E))(a:P→R)(S:List P)(disjoint:S.Nodup):
 total e (project S a) ks=pairing e ks a S:=by
 induction S with
 | nil=>change total e _ ks=0;rw [show project [] a=(fun _=>0) by funext x;simp [project]];exact empty_rate e ks
 | cons p ps ih=>
  have h:=List.nodup_cons.mp disjoint
  have dec:project (p::ps) a=(fun x=>point p (a p) x+project ps a x):=by
   funext x;by_cases q:x=p
   · subst x;simp [project,point,h.1] <;> grind
   · by_cases v:x∈ps <;> simp [project,point,q,v] <;> grind
  rw [dec,total_add,single_site,ih h.2];rfl
theorem read_charge (e:Endpoints E P)(ks:List (Factor P E))(a:P→R)(S:List P)(nodup:S.Nodup)
 (cover:∀v∈sites e ks,v∈S):total e a ks=pairing e ks a S:=by
 rw [←exact_points _ _ _ _ nodup];apply total_on;intro v hv;simp [project,cover v hv]
#print axioms read_charge
end LQG.Kinematics.KS.OneRank.Charged
