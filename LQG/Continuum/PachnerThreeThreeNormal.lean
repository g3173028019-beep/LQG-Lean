import LQG.Continuum.PachnerCubeIntegerCertificate
/-! A 3→3 Lorentzian circuit with both internal triangles timelike and
with 15 boundary edges, no bulk edge. Evaluate the signed area derivative
in the Hessian independently for every ordered edge from the six vertex
positions. For the published rank-one length-Regge Hessian, the
quadratic correction is (5/144)(sum of same-triangle variations minus
sum of opposite-triangle variations)^2. Forty-dimensional or general
quantum-gravity conclusions are not inferred from this one circuit. -/
namespace LQG.Continuum.ReggeCube.ThreeThree
open LQG.Continuum.ReggeCube
def point:Nat→Vec
 | 0=>⟨3,0,0,0⟩
 | 1=>⟨-1,2,0,0⟩
 | 2=>⟨-2,-2,0,0⟩
 | 3=>⟨4,0,2,0⟩
 | 4=>⟨-2,0,-1,1⟩
 | _=>⟨-2,0,-1,-1⟩
def evec (i j:Nat):Vec:=sub (point i) (point j)
def s (i j:Nat):Int:=inner (evec i j) (evec i j)
def minor (i:Nat):Int:=
 let e:=fun j=>evec (skip i j) (skip i 0)
 det4 (e 1) (e 2) (e 3) (e 4)
def sg (i:Nat):Int:=if i<3 then 1 else -1
def E:List (Nat×Nat):=[(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def ep (e:Fin 15):Nat×Nat:=E[e.val]'(by change e.val<15;omega)
def sigma (e:Fin 15):Int:=sg (ep e).1*sg (ep e).2
def v (k:Nat):Rat:=(minor k).natAbs/24
def D (e:Fin 15):Rat:=
 let ij:=ep e
 ((List.range 6).map (fun k=>((sg k*(s ij.1 k+s ij.2 k-s ij.1 ij.2):Int):Rat)*v k)).sum/8

theorem minors :((List.range 6).map minor)=[36,-36,36,36,-36,36]:=by decide +kernel
theorem volumes (i:Fin 6):v i.val=3/2:=by revert i;decide +kernel
theorem volume_derivative (e:Fin 15):D e=15/4:=by revert e;decide +kernel

def HH (e f:Fin 15):Rat:=
 let ij:=ep e; let kl:=ep f
 D e/48*(sigma e*sigma f:Int)*(v ij.1*v ij.2*v kl.1*v kl.2)/((List.range 6).map v).prod
theorem all_boundary_entries (e f:Fin 15):HH e f=5/144*(sigma e*sigma f:Int):=by
 revert e f;decide +kernel
theorem transverse_single_edge:HH 12 12=5/144 ∧ HH 12 12≠0:=by decide +kernel
def normal (u:Fin 15→Rat):Rat:=
 (((List.finRange 15).map (fun e=>(sigma e:Rat)*u e))).sum
def applyH (u:Fin 15→Rat)(e:Fin 15):Rat:=
 ((List.finRange 15).map (fun f=>HH e f*u f)).sum

private theorem pull_sum {X:Type}(L:List X)(g:X→Rat)(c:Rat):
 (L.map fun i=>c*g i).sum=c*(L.map g).sum:=by
 induction L with
 | nil=>simp
 | cons i L ih=>simp only [List.map_cons,List.sum_cons,ih];grind

theorem one_normal (u:Fin 15→Rat)(e:Fin 15):
 applyH u e=(5/144*(sigma e:Rat))*normal u:=by
 unfold applyH normal
 rw [←pull_sum]
 congr 1;apply List.map_congr_left;intro f _
 rw [all_boundary_entries,Rat.intCast_mul];grind
theorem kernel_plane (u:Fin 15→Rat):(∀e,applyH u e=0)↔normal u=0:=by
 constructor
 · intro h;have k:=h 0;rw [one_normal] at k;have a:sigma 0=1:=by decide
   rw [a] at k;grind
 · intro n e;rw [one_normal,n];grind
#print axioms volume_derivative
#print axioms kernel_plane
end LQG.Continuum.ReggeCube.ThreeThree
