import LQG.Canonical.VarThirdTetrahedron
/-! Recover the EXACT outer kink ratio in the third insertion from
the three pairwise distances in the metric normal chart. It is not
a freely tunable counterterm. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Cofactor Reg Kink
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem genuine_radius (S:Roots R):∃r:R,1<r ∧ 2*r<3 ∧ 3*r^2+2*r=9:=by
  let a:=S.f 28
  have an:0≤a:=S.nonneg 28 (by grind);have asq:a^2=28:=S.sq 28 (by grind)
  let r:=(a-1)*(3:R)⁻¹
  have inv:=Field.mul_inv_cancel (show (3:R)≠0 by grind)
  have x:=congrArg (fun z:R=>z*(a-1)) inv
  have rn:3*r+1=a:=by unfold r;grind
  have q:=congrArg (fun z:R=>z^2) rn
  have lo:4<a:=by
     apply Classical.byContradiction;intro bad
     have b:=OrderedRing.mul_nonneg (show 0≤4-a by grind) (show 0≤4+a by grind);grind
  have hi:2*a<11:=by
     apply Classical.byContradiction;intro bad
     have b:=OrderedRing.mul_nonneg (show 0≤2*a-11 by grind) (show 0≤2*a+11 by grind);grind
  exact ⟨r,by grind,by grind,by grind⟩
theorem pair (k:R)(n:3*k^2=1)(i j:Ray):
  dot (tetra k i) (tetra k i)=1 ∧ (i≠j→3*dot (tetra k i) (tetra k j)= -1):=by
  cases i <;>cases j <;>simp only [dot,tetra,mul,starA,reduceCtorEq,not_true_eq_false,false_implies,not_false_eq_true,true_implies] <;>grind
theorem sorted (r c z:R)(rp:1<r)(rs:2*r<3)(eq:3*r^2+2*r=9)(cp:3*c= -1)
   (zp:0≤z)(cut:4*z≤1):
   far 1 z c<far r z c ∧ far r z c<chord r c ∧ chord r c=4 ∧
        3*far 1 z c=3+2*z+3*z^2:=by
  have rc:=congrArg (fun x:R=>x*r) cp
  have cc:=congrArg (fun x:R=>x*z) cp
  have zc:=congrArg (fun x:R=>x*(r*z)) cp
  have e:=OrderedRing.mul_pos (show 0<r-1 by grind) (show 0<3*r+3+2*z by grind)
  have s:=OrderedRing.mul_pos (show 0<3-2*r by grind) (show 0<3+2*r by grind)
  have t:=OrderedRing.mul_nonneg (show 0≤1-4*z by grind) (show 0≤1+4*z by grind)
  have u:=OrderedRing.mul_nonneg (show 0≤3-2*r by grind) zp
  unfold far chord;grind

/-- Positions after dividing all three kink coordinates by ε²:
r e_i, e_j, z e_k, z=ε⁶. W is the actually sorted min/max ratio.
Any of the six permutations of the three labels works. -/
theorem physical_weight(k r z W L H:R)(n:3*k^2=1)(rp:1<r)(rs:2*r<3)(eq:3*r^2+2*r=9)
   (zp:0≤z)(cut:4*z≤1)(i j q:Ray)(ij:i≠j)(iq:i≠q)(jq:j≠q)
   (l:isLo (distSq (mul r (tetra k i)) (tetra k j))
             (distSq (mul r (tetra k i)) (mul z (tetra k q)))
             (distSq (tetra k j) (mul z (tetra k q))) L)
   (h:isHi (distSq (mul r (tetra k i)) (tetra k j))
             (distSq (mul r (tetra k i)) (mul z (tetra k q)))
             (distSq (tetra k j) (mul z (tetra k q))) H)(ratio:H*W=L):
    12*W=3+2*z+3*z^2:=by
  have ip:=pair k n i j;have jp:=pair k n j q;have qp:=pair k n q i
  let c:=dot (tetra k i) (tetra k j)
  have cp:3*c= -1:=ip.2 ij
  have a:=actual_chord (tetra k i) (tetra k j) r ip.1 jp.1
  have b:=actual_distance (tetra k i) (tetra k q) r z ip.1 qp.1
  have y:=actual_distance (tetra k j) (tetra k q) 1 z jp.1 qp.1
  have one:mul 1 (tetra k j)=(tetra k j):=by cases tetra k j;simp only [mul,V.mk.injEq];grind
  rw [one] at y
  have eqb:dot (tetra k i) (tetra k q)=c:=by have s:=(pair k n i q).2 iq;grind
  have eqy:dot (tetra k j) (tetra k q)=c:=by have s:=jp.2 jq;grind
  rw [eqb] at b;rw [eqy] at y
  change distSq (mul r (tetra k i)) (tetra k j)=chord r c at a
  rw [a,b,y] at l h
  have data:=sorted r c z rp rs eq cp zp cut
  unfold isLo at l;unfold isHi at h;grind
#print axioms genuine_radius
#print axioms physical_weight
end LQG.Canonical.VarReadout.Third
