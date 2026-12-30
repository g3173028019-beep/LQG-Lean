import LQG.Canonical.VarALProductCutoffs
/-! Third *ordered* Euclidean matrix element:
      [H(M=xy),H(N=1)] H(L=1),  f=1+z.
At each fixed outer regulator the inner commutator is (4.72)
(or i times the independently defined (5.71)), not a further assumed
Hamiltonian on the full dual domain. The parent and first propagation
sites have zero lapse jet; only the displaced sites contribute. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Reg Cofactor ALSource
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def symbol (a b:V R):R:=(a.x*b.y+a.y*b.x)*b.z
def cubic (a:V R):R:=a.x*a.y*a.z
/-- M(x)=x₁x₂, df=dz; use the actual displaced location εa and
the actual oriented unit child tangent b. -/
theorem quadratic_jet (e:R)(a b:V R):
      ((e*a.x)*b.y+(e*a.y)*b.x)*b.z=e*symbol a b:=by unfold symbol;grind
theorem original_zero (b:V R):symbol zeroV b=0:=by unfold symbol zeroV;grind
theorem diagonal (a:V R):symbol a a=2*cubic a:=by unfold symbol cubic;grind

def bounded(a:V R):Prop:=box a.x 1 ∧ box a.y 1 ∧ box a.z 1
def close (b a:V R)(E:R):Prop:=box (b.x-a.x) E ∧ box (b.y-a.y) E ∧ box (b.z-a.z) E
theorem symbol_error(a b:V R)(E:R)(av:bounded a)(bv:bounded b)(diff:close b a E):
   box (symbol a b-2*cubic a) (4*E):=by
  have x:=mulBox (mulBox av.1 diff.2.1) bv.2.2
  have y:=mulBox (mulBox av.2.1 diff.1) bv.2.2
  have z:=mulBox (mulBox av.1 av.2.1) diff.2.2
  have s:=addBox (addBox x y) (addBox z z)
  unfold symbol cubic box at *;grind
private theorem diff4 (x:Ray→R)(a E:R)(q:∀i,box (x i-a) E):box (four x-4*a) (4*E):=by
  have h:=q .a;have j:=q .b;have k:=q .c;have l:=q .d;unfold four box at *;grind

/-- X is 16 times the third matrix element in cH³λ³ units.
All four inner child tangents and all six parent kink orders are
evaluated before the outer cutoff is taken. The leading interaction
uses a CUBIC moment of the oriented rays, not the quadratic symbol. -/
theorem finite_outer (e X:R)(a:Ray→V R)(b:Ray→Ray→V R)(W:Ray→Fin 6→R)
  (ep:0<e)(ec:4*e≤1)(A:∀i,bounded (a i))(B:∀i j,bounded (b i j))
  (diff:∀i j,close (b i j) (a i) (4*e^2))(weights:∀i k,Reading e (W i k))
  (actual:X=four (fun i=>wm (W i)*four (fun j=>symbol (a i) (b i j)))):
  box (X-8*four (fun i=>cubic (a i))) (928*e^2):=by
  have sm:=OrderedRing.mul_nonneg (show 0≤1-4*e by grind) (show 0≤1+4*e by grind)
  have row(i):box (wm (W i)*four (fun j=>symbol (a i) (b i j))-8*cubic (a i)) (232*e^2):=by
    have q:=diff4 (fun j=>symbol (a i) (b i j)) _ _ (fun j=>symbol_error _ _ _ (A i) (B i j) (diff i j))
    have w:=observed_mean e (W i) ep ec (weights i);change box (wm (W i)-1) (13*e^2) at w
    have cap:box (wm (W i)) 2:=by unfold box at *;grind
    have c:=mulBox (mulBox (A i).1 (A i).2.1) (A i).2.2
    have cb:box (8*cubic (a i)) 8:=by unfold box cubic at *;grind
    have v:=addBox (mulBox cap q) (mulBox w cb);unfold box at *;grind
  have u:=row .a;have v:=row .b;have w:=row .c;have z:=row .d;unfold four box at *;grind

/-- Every pairwise commutator on the two opposite tetrahedra has the
same local rank-two symbol, even with freely chosen smearings. Yet
the third test changes sign with nonzero modulus 2/(3sqrt(3)). -/
def reverse(v:V R):V R:=mul (-1) v
theorem pair_blind (F:Ray→V R)(omega df:V R):
  four (fun i=>dot omega (reverse (F i))*dot df (reverse (F i)))=
      four (fun i=>dot omega (F i)*dot df (F i)):=by
  unfold four reverse;simp only [dot_scale];grind
theorem tetra_chiral (k:R)(kp:0<k)(norm:3*k^2=1):
  four (fun i=>cubic ((initial k).rays i))=4*k^3 ∧
  four (fun i=>cubic (reverse ((initial k).rays i)))= -4*k^3 ∧
  0<2*k^3 ∧ 27*(2*k^3)^2=4:=by
  have a:=OrderedRing.mul_pos (OrderedRing.mul_pos kp kp) kp
  have q:=congrArg (fun z:R=>z^3) norm
  dsimp [four,initial,reverse,cubic,starA,mul];grind
#print axioms finite_outer
#print axioms pair_blind
#print axioms tetra_chiral
end LQG.Canonical.VarReadout.Third
