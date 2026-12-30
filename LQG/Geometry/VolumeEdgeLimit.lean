import LQG.Geometry.VolumeSharpEdge
/-! Rational epsilon/cutoff version of the sharp four-equal-face
semiclassical volume edge. For each requested accuracy, every state
stays below the edge and a genuine finite normalized Rayleigh trial
reaches it from below. There is no use of a continuum ansatz. -/
namespace LQG.Geometry.VolumeEdgeLimit
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.VolumeClassicalEnvelope
open LQG.Geometry.VolumeRayleighForm LQG.Geometry.VolumeSharpEdge
set_option maxHeartbeats 1800000

theorem coarse (n d:Nat) (h:(d+1)^2≤n+1) (room:3*(d+2)≤n+1) :
 (∀f:Nat→Rat,0<norm n f→
    ((d:Rat)+1)*(27*(ray n f)^2-4*(A n)^6)≤34*(A n)^6) ∧
 (∃f:Nat→Rat,0<norm n f ∧
    ((d:Rat)+1)*(4*(A n)^6-27*(ray n f)^2)≤226*(A n)^6) := by
 let a:=A n;let t:=(d:Rat)+1
 have d0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=d)
 have n0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have h1:1≤a:=by dsimp [a,A];grind
 have t1:1≤t:=by dsimp [t];grind
 have t0:0≤t:=by grind
 have a0:0≤a:=by grind
 have aBound:t^2≤a := by
   have hh:=Rat.natCast_le_natCast.mpr h
   simp only [Semiring.natCast_pow,Semiring.natCast_succ] at hh
   exact hh
 have incr:0≤t*(t-1):=OrderedRing.mul_nonneg t0 (by grind)
 have tA:t≤a := by grind
 have ttA:0≤a-(d:Rat)*t:=by dsimp [t] at *;grind
 have aa:=nn_sq a
 have ai:=OrderedRing.mul_nonneg a0 (show 0≤a-1 by grind)
 have tA2:0≤a^2-t:=by grind
 have a4:0≤a^4:=by have q:=nn_sq (a^2);grind
 have a5:0≤a^5:=by have q:=OrderedRing.mul_nonneg a4 a0;grind
 have s1:=OrderedRing.mul_nonneg (show 0≤a-t by grind) a5
 have s2:=OrderedRing.mul_nonneg tA2 a4
 have s3:=OrderedRing.mul_nonneg ttA a5
 constructor
 · intro f hn
   have hu:=OrderedRing.mul_le_mul_of_nonneg_left (upper_square n f hn) t0
   have dv:4*(27*a^4/4)=27*a^4:=LQG.Geometry.FourFaceVolumeTrace.divide _ _ (by decide)
   have dde:t*(27*a^4/4)≤7*a^6 := by
     have rr:=OrderedRing.mul_nonneg a4 aa
     have tt:=congrArg (fun x:Rat=>t*x) dv
     grind
   change t*(27*(ray n f)^2-4*a^6)≤34*a^6
   change t*(27*(ray n f)^2)≤t*(4*a^6+27*a^5+27*a^4/4) at hu;grind
 · obtain ⟨f,hf,lo⟩:=lower_square n d room
   change t*(4*a^6-27*(ray n f)^2)≤t*4*a^2*(3*a+1)^2+54*a^3*(a^3+2*a^2*(d:Rat)*t) at lo
   have x:0≤4*a-(3*a+1):=by grind
   have y:0≤4*a+(3*a+1):=by grind
   have xy:=OrderedRing.mul_nonneg x y
   have tnn:=OrderedRing.mul_nonneg t0 aa
   have mult:=OrderedRing.mul_nonneg tnn (show 0≤16*a^2-(3*a+1)^2 by grind)
   refine ⟨f,hf,?_⟩;change t*(4*a^6-27*(ray n f)^2)≤226*a^6;grind

/-- Since ray=4<Q>, this is extremal Q²/(n+1)^6→1/108. For each
positive integer m, error at most 1/m in 27·ray²/(n+1)^6, for all
n+1≥(226m+4)². Both inequalities refer to the same n. -/
theorem sharp_limit (m n:Nat) (hm:0<m) (N:(226*m+4)^2≤n+1) :
 (∀f:Nat→Rat,0<norm n f→(m:Rat)*(27*(ray n f)^2-4*(A n)^6)≤(A n)^6) ∧
 (∃f:Nat→Rat,0<norm n f ∧ (m:Rat)*(4*(A n)^6-27*(ray n f)^2)≤(A n)^6) := by
 let d:=226*m+3
 have hn:(d+1)^2≤n+1:=N
 have hs:3*(d+2)≤n+1 := by
   have tt:4≤d+1:=by dsimp [d];omega
   have hmul:=Nat.mul_le_mul_right (d+1) tt
   have ex:(d+1)^2=(d+1)*(d+1):=by simp [Nat.pow_succ]
   rw [ex] at hn;omega
 obtain ⟨ub,⟨f,hf,lb⟩⟩:=coarse n d hn hs
 have dm:((d:Rat)+1)=226*(m:Rat)+4 := by dsimp [d];simp only [Semiring.natCast_add,Semiring.natCast_mul];grind
 have a6:0≤(A n)^6 := by have h:=nn_sq ((A n)^3);grind
 have m0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=m)
 have transB (x:Rat) (h:(226*(m:Rat)+4)*x≤226*(A n)^6) : (m:Rat)*x≤(A n)^6 := by
    by_cases pos:0≤x
    · grind
    · have hz:=OrderedRing.mul_nonneg m0 (show 0≤ -x by grind);grind
 constructor
 · intro g hg;apply transB;have hh:=ub g hg;rw [dm] at hh;grind
 · refine ⟨f,hf,transB _ ?_⟩;rw [dm] at lb;exact lb
#print axioms sharp_limit
end LQG.Geometry.VolumeEdgeLimit
