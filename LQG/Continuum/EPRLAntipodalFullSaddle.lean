import Init.Grind

namespace LQG.Continuum.EPRLAntipodalFullSaddle

/-! Scalar algebra and incidence in the central-cross-polytope EPRL star.
The analytic companion proves a full, not only a normal, complex critical
point by parity of all four true flat-position moduli. -/
abbrev V := Int × Int × Int × Int
def origin : V := (0,0,0,0)
def roots : List V :=
 [(0,256,0,0),(0,0,256,0),(0,0,0,256),(1,-32,-64,-128)]
def scale (s:Int) (a:V) : V := (s*a.1,s*a.2.1,s*a.2.2.1,s*a.2.2.2)
def sub (a b:V) : V := (a.1-b.1,a.2.1-b.2.1,a.2.2.1-b.2.2.1,a.2.2.2-b.2.2.2)
def dot (a b:V) : Int :=
 -a.1*b.1+a.2.1*b.2.1+a.2.2.1*b.2.2.1+a.2.2.2*b.2.2.2
def g3 (p a b c:V) : Int :=
 let u:=sub a p;let v:=sub b p;let w:=sub c p
 let i:=dot u u;let j:=dot v v;let k:=dot w w
 let f:=dot u v;let g:=dot u w;let h:=dot v w
 i*j*k+2*f*g*h-i*h*h-j*g*g-k*f*f
def point (n i:Nat) : V := scale (if n.testBit i then 1 else -1) (roots.getD i origin)
def pos (n : Nat) : Bool :=
 let a:=point n 0;let b:=point n 1;let c:=point n 2;let d:=point n 3
 decide (1021*(256:Int)^4 ≤ g3 a b c d ∧
 1023*(256:Int)^4 ≤ g3 origin b c d ∧ 1023*(256:Int)^4 ≤ g3 origin a c d ∧
 1023*(256:Int)^4 ≤ g3 origin a b d ∧ 1023*(256:Int)^4 ≤ g3 origin a b c)
theorem allSpacelike : (List.range 16).all pos=true := by decide +kernel

theorem exactMidpointPair (a b : Rat) (e:2*a-2*b= -2*a+2*b)
    (f:2*a+2*b= -2*a-2*b) : a=0 ∧ b=0 := by grind

theorem flatStress (q₁ q₂ q₃ q₄ k:Rat) :
 ((q₁+q₂+k)+(q₃+q₄))-((q₁+q₃)+(q₂+q₄))=k := by grind

theorem inconsistentMark (q₁ q₂ q₃ q₄ k:Rat) (h:k≠0) :
 (q₁+q₂+k)+(q₃+q₄)≠(q₁+q₃)+(q₂+q₄) := by grind

theorem realRateIdentity (a b c : Rat) (imEq:b+c=0) : a-c-2*b=a+c := by grind

theorem evenOddCounts :
 16*(24+20)+32*(8-3)+24=888 ∧ 888/2=444 ∧ 444-4=440 := by decide +kernel

end LQG.Continuum.EPRLAntipodalFullSaddle
