import LQG.Canonical.VarCubicProbeSet
/-! The actual four oriented unit rays are precisely the maxima of
the measured cubic on the unit sphere; the opposite rays are minima.
This reconstructs an arbitrarily rotated regular star as a set,
without pretending to distinguish a permutation of identical probes. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem am_min (A B C:R)(cp:0≤C)(ca:C≤A)(cb:C≤B):
    27*A*B*C≤(A+B+C)^3 ∧ (27*A*B*C=(A+B+C)^3→A=C ∧ B=C):=by
  let x:=A-C;let y:=B-C
  have xp:0≤x:=by dsimp [x];grind
  have yp:0≤y:=by dsimp [y];grind
  have nh:=OrderedRing.mul_nonneg xp yp
  have sq:0≤(x-y)^2:=OrderedRing.sq_nonneg
  have w:=OrderedRing.mul_nonneg cp (show 0≤x^2-x*y+y^2 by grind)
  have m:0≤(x+y)^3:=by
    have p:=OrderedRing.mul_nonneg (show 0≤x+y by grind) (show 0≤(x+y)^2 from OrderedRing.sq_nonneg);grind
  have ex:(A+B+C)^3-27*A*B*C=9*C*(x^2-x*y+y^2)+(x+y)^3:=by dsimp [x,y];grind
  refine ⟨by grind,?_⟩;intro equal
  have sum:x+y=0:=by
    apply Classical.byContradiction;intro b
    have o:0<x+y:=by grind
    have p:=OrderedRing.mul_pos (OrderedRing.mul_pos o o) o;grind
  dsimp [x,y] at xp yp sum;grind
private theorem am (A B C:R)(ap:0≤A)(bp:0≤B)(cp:0≤C):
    27*A*B*C≤(A+B+C)^3 ∧ (27*A*B*C=(A+B+C)^3→A=B ∧ B=C):=by
  by_cases ca:C≤A
  · by_cases cb:C≤B
    · have p:=am_min A B C cp ca cb;grind
    · have p:=am_min A C B bp (by grind) (by grind);grind
  · by_cases ab:A≤B
    · have p:=am_min B C A ap ab (by grind);grind
    · have p:=am_min A C B bp (by grind) (by grind);grind
private theorem signRoot (x k:R)(sq:x^2=k^2):x=k ∨ x= -k:=by
    by_cases eq:x=k
    · exact Or.inl eq
    · have nz:x-k≠0:=by grind
      have m:(x+k)*(x-k)=0:=by grind
      have scaled:=congrArg (fun y:R=>y*(x-k)⁻¹) m
      have id:=congrArg (fun y:R=>(x+k)*y) (Field.mul_inv_cancel nz);exact Or.inr (by grind)

theorem maxima (k:R)(kp:0<k)(kn:3*k^2=1)(v:V R)(unit:dot v v=1):
    9*moment (tetra k) v≤8 ∧ (9*moment (tetra k) v=8 ↔ ∃i,v=tetra k i):=by
  cases v with | mk x y z=>
   let g:=9*moment (tetra k) (⟨x,y,z⟩:V R)
   have form:g=216*k^3*x*y*z:=by unfold g;rw [tetra_cubic];grind
   have k6:=congrArg (fun h:R=>h^3) kn
   have k3:=OrderedRing.mul_pos (OrderedRing.mul_pos kp kp) kp
   have aa:=am (x^2) (y^2) (z^2) OrderedRing.sq_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
   have total:x^2+y^2+z^2=1:=by unfold dot at unit;grind
   rw [total] at aa
   have q:=congrArg (fun h:R=>h^2) form
   have ke:=congrArg (fun h:R=>h*(1728*x^2*y^2*z^2)) k6
   have g2:g^2=1728*x^2*y^2*z^2:=by grind
   have mm:=aa.1
   have bound:1728*x^2*y^2*z^2≤64:=by grind
   have gu:g^2≤64:=by rw [g2];exact bound
   change g≤8 ∧ (g=8 ↔ _)
   refine ⟨?_,?_,?_⟩
   · apply Classical.byContradiction;intro n
     have p:=OrderedRing.mul_pos (show 0<g-8 by grind) (show 0<g+8 by grind);grind
   · intro pos
     have equal:27*x^2*y^2*z^2=(1:R)^3:=by grind
     have eqs:=aa.2 equal
     have a:=signRoot x k (by grind);have b:=signRoot y k (by grind);have c:=signRoot z k (by grind)
     rcases a with u|u <;> rcases b with v|v <;> rcases c with w|w
     all_goals first
       | exact ⟨.a,by dsimp only [tetra,starA,mul,V.mk.injEq];grind⟩
       | exact ⟨.b,by dsimp only [tetra,starA,mul,V.mk.injEq];grind⟩
       | exact ⟨.c,by dsimp only [tetra,starA,mul,V.mk.injEq];grind⟩
       | exact ⟨.d,by dsimp only [tetra,starA,mul,V.mk.injEq];grind⟩
   · rintro ⟨i,h⟩
     have hx:=congrArg V.x h;have hy:=congrArg V.y h;have hz:=congrArg V.z h
     cases i <;>dsimp [tetra,starA,mul] at hx hy hz <;>grind
#print axioms maxima
end LQG.Canonical.VarReadout.Third
