import LQG.Canonical.VarMetricReadout
/-! Six continuum amplitudes for the Euclidean, density-4/3 commutator.
Both embedded stars are graph-realizable proper rotations of the same
coloured regular reference K5, with the same marked intertwiner.
Here the covectors refer to one *fixed* background coordinate frame;
the external metric of the habitat bra is the unknown. No inverse of
the dynamical densitized triad is inferred. -/
namespace LQG.Canonical.VarReadout
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]

/-- Exact reconstruction without a floating fit or an eigenbasis. -/
theorem invert_six_lengths (m:Sym R) :
   let z:Ray→R:=fun i=>q m (starA i)
   let tr:=m.xx+m.yy+m.zz
   4*tr=z .a+z .b+z .c+z .d ∧
   8*m.xy=z .a-z .b-z .c+z .d ∧
   8*m.xz=z .a-z .b+z .c-z .d ∧
   8*m.yz=z .a+z .b-z .c-z .d ∧
   24*m.xx=q m (starB .b)-tr+10*m.xy+10*m.xz-2*m.yz ∧
   24*m.yy=q m (starB .c)-tr+10*m.xy-2*m.xz+10*m.yz:=by
  dsimp [q,starA,starB];grind

private theorem sep (x y:R)(xp:x≠0)(yp:y≠0)(e:x⁻¹=y⁻¹):x=y:=by
   have a:=Field.mul_inv_cancel xp
   have b:=Field.mul_inv_cancel yp
   have l:=congrArg (fun t:R=>t*y) a
   have r:=congrArg (fun t:R=>t*x) b
   rw [e] at l;grind

def positiveMetric (m:Sym R):Prop:=∀ v:V R,v≠zeroV→0<q m v
private theorem strictA(i:Ray):starA (R:=R) i ≠ zeroV:=by
  intro bad;have x:=congrArg V.x bad
  cases i <;>dsimp [starA,zeroV] at x <;> grind
private theorem strictB(i:Ray):starB (R:=R) i ≠ zeroV:=by
  intro bad;have x:=congrArg V.x bad
  cases i <;>dsimp [starB,zeroV] at x <;> grind

theorem same_six_amplitudes (m k:Sym R)(pm:positiveMetric m)(pk:positiveMetric k)
    (a:∀i,response m starA (probeA i).1 (probeA i).2 =
            response k starA (probeA i).1 (probeA i).2)
    (b:∀j,response m starB (probeB j).1 (probeB j).2 =
            response k starB (probeB j).1 (probeB j).2):m=k:=by
  have hA(i):q m (starA i)=q k (starA i):=by
    apply sep _ _ (Preorder.ne_of_gt (pm _ (strictA i))) (Preorder.ne_of_gt (pk _ (strictA i)))
    have h:=a i;rw [first_probe,first_probe] at h;grind
  have hB(j:Bool):q m (starB (if j then .b else .c))=q k (starB (if j then .b else .c)):=by
    apply sep _ _ (Preorder.ne_of_gt (pm _ (strictB _))) (Preorder.ne_of_gt (pk _ (strictB _)))
    have h:=b j;rw [other_probe,other_probe] at h;grind
  have a1:=hA .a;have a2:=hA .b;have a3:=hA .c;have a4:=hA .d
  have b1:=hB true;have b2:=hB false
  cases m;cases k
  simp only [Sym.mk.injEq]
  dsimp only [q,starA,starB] at a1 a2 a3 a4 b1 b2
  grind

/-- A single K5 star can miss genuine anisotropy even with
determinant fixed: these two constant positive-definite metrics both
have determinant one and all amplitudes (not just the probes) agree. -/
def m1 :Sym Rat:=⟨1,2,1/2,0,0,0⟩
def m2 :Sym Rat:=⟨2,1,1/2,0,0,0⟩
theorem one_star_insufficient :
    det m1=1 ∧ det m2=1 ∧ m1≠m2 ∧
    (∀ i,q m1 (starA i)=q m2 (starA i)):=by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro i;cases i <;> decide +kernel
theorem all_one_star_responses(ω df:V Rat):response m1 starA ω df=response m2 starA ω df:=by
  dsimp only [response,four,component]
  simp only [one_star_insufficient.2.2.2]

#print axioms invert_six_lengths
#print axioms same_six_amplitudes
#print axioms one_star_insufficient
end LQG.Canonical.VarReadout
