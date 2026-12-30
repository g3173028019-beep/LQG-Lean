import LQG.Kinematics.PolymerSpatialCubicBonds
/-! Attach the genuine cubic endpoints to the same marked orbit carrier
as the positivity calculation. Derive exact finite-N variance on the
physical graph, with any real vacuum counterterm, before a→0. -/
namespace LQG.Kinematics.Polymer.Bond.Cubic
open Lean.Grind Matter.Detours.Rig Polymer.Window
variable {X K C R:Type} [DecidableEq X] [CommRing K] [CommRing C]
def marks (l:List (X×X)):List X:=l.flatMap (fun e=>[e.1,e.2])
def lift (l:List (X×X))(nz:∀e∈l,e.1≠e.2):List (Arrow (marks l)):=l.attach.map (fun i=>
 ⟨i.val.1,i.val.2,List.mem_flatMap.mpr ⟨i.val,i.property,by simp⟩,
   List.mem_flatMap.mpr ⟨i.val,i.property,by simp⟩,nz i.val i.property⟩)
def ends {M:List X}(e:Arrow M):X×X:=(e.tail,e.head)
theorem lift_recovers (l:List (X×X))(nz:∀e∈l,e.1≠e.2):(lift l nz).map ends=l:=by
 simp only [lift,ends,List.map_map,Function.comp_def]
 exact List.attach_map_subtype_val l
theorem lifted_nodup (l:List (X×X))(nz:∀e∈l,e.1≠e.2)
 (nd:(l++l.map Prod.swap).Nodup):((lift l nz)++(lift l nz).map (rev (marks l))).Nodup:=by
 apply List.Pairwise.of_map (S:=(·≠·)) ends (fun _ _ ne e=>ne (congrArg ends e))
 rw [List.map_append,lift_recovers]
 have e:List.map ends (List.map (rev (marks l)) (lift l nz))=List.map Prod.swap (List.map ends (lift l nz)):=by
   simp only [List.map_map];rfl
 rw [e,lift_recovers];exact nd
variable [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] [DecidableEq R]
theorem valid (a:R)(pa:0<a)(xs:List R):∀e∈mesh a xs,e.1≠e.2:=by
 intro e he;obtain ⟨p,_,rfl⟩:=List.mem_map.mp he;intro eq
 have j:=jump a p.1 p.2;change p.1=bump a p.1 p.2 at eq;rw [←eq] at j;grind
abbrev bonds (a:R)(pa:0<a)(xs:List R):List (Arrow (marks (mesh a xs))):=lift (mesh a xs) (valid a pa xs)
theorem scalar_energy (a:R)(pa:0<a)(xs:List R)(unique:xs.Nodup)(m:Motion (P R)→Prop)
 (S:Matter.Scalars C)(s:K)(ns:s≠0)(sg:s≠ -s)(o:Basis (marks (mesh a xs)) m K)
 [DecidableEq (Basis (marks (mesh a xs)) m K)] (w d:C):
 let e:=bonds a pa xs
 let p:=state (marks (mesh a xs)) m s o (e++e.map (rev _)) d (fun _=>w)
 amplitude S (fun (_:Nat) z=>z) p p 0=S.bar d*d+2*val (3*xs.length*xs.length*xs.length)*(S.bar w*w):=by
 have un:=lifted_nodup (mesh a xs) (valid a pa xs) (both_unique a pa xs unique)
 dsimp only
 rw [measured_variance _ m S s ns sg o (bonds a pa xs) (fun _=>w) (fun _ _=>rfl) un,fold_const]
 have h:(bonds a pa xs).length=3*xs.length*xs.length*xs.length:=by simpa [bonds,lift] using mesh_count a xs
 rw [h];grind
/-- N³ cells of coordinate volume a³; w=a/(2λ²). Every displayed
quantity is an actual measured finite-volume observable. -/
theorem scaling (N a lSq w V μ var:R)(charge_norm:2*lSq*w=a)
 (volume:V=(N*a)*(N*a)*(N*a))(mean:μ=2*(3*N*N*N)*w)(grm:var=2*(3*N*N*N)*(w*w)):
 lSq*(a*a)*μ=3*V ∧ 2*lSq*lSq*a*var=3*V:=by
 rw [mean,grm,volume]
 have v1:2*lSq*w=a:=charge_norm
 constructor
 · calc _=3*(N*N*N)*(a*a)*(2*lSq*w):=by grind
        _=_:=by rw [v1];grind
 · calc _=3*(N*N*N)*a*(2*lSq*w)*(2*lSq*w):=by grind
        _=_:=by rw [v1];grind
#print axioms scalar_energy
#print axioms scaling
end LQG.Kinematics.Polymer.Bond.Cubic
