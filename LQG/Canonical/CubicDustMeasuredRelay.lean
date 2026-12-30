import Std

/-! Clebsch–Gordan routing and geometric support for a sequence of
actual HLL face emissions. Only the finite certificates live here;
the physical fourth-root and measured-history argument are analytic. -/
namespace LQG.Canonical.CubicDustMeasuredRelay

abbrev Mvec := Int × Int
private def plus (v w : Mvec) : Mvec := (v.1+w.1,v.2+w.2)
private def smul (z : Int) (v : Mvec) : Mvec := (z*v.1,z*v.2)
/-- In either of the two-dimensional M=±1/2 blocks,
2 L·S=[[-1,2],[1,0]] after scaling its second basis state by √2.
The physical Euclidean weight of that coordinate is then 2. -/
def spinCross (v : Mvec) : Mvec := (-v.1+2*v.2,v.1)
def lowThree (v : Mvec) : Mvec := plus v (smul (-1) (spinCross v))
def weight (v w : Mvec) : Int := v.1*w.1+2*v.2*w.2
theorem trueCGProjector (v w : Mvec) :
    lowThree (lowThree v)=smul 3 (lowThree v) ∧
    weight (lowThree v) w=weight v (lowThree w) ∧
    spinCross (lowThree v)=smul (-2) (lowThree v) := by
  cases v;cases w
  simp [lowThree,spinCross,plus,smul,weight]
  grind
theorem magneticBlocks :
    lowThree (1,0)=(2,-1) ∧ lowThree (0,1)=(-2,1) := by decide
/-- Two low magnetic states out of six. For a shared physical edge
there are two independent magnetic END indices; diagonal restriction
contributes the factor 6/2 from normalized Haar matrix coefficients. -/
theorem fusedWeight :
    ((6:Rat)/2)*(2*2)/(6*6)=1/3 ∧ ((6:Rat)/4)*(4*4)/(6*6)=2/3 := by
  decide +kernel

abbrev YZ := Int × Int
def launch (j : Nat) : YZ := (-(j:Int),-(j:Int))
def face (j : Nat) : List YZ :=
  let a:=-(j:Int)
  [(a,a),(a-1,a),(a-1,a-1),(a,a-1)]
theorem nextLaunch (j : Nat) : launch (j+1) ∈ face j := by
  simp [launch,face];omega
/-- No earlier active center can contribute the one-face parity of a
later emission via its own C or C†. -/
theorem previousNotCorner (i j : Nat) (h : i<j) : launch i ∉ face j := by
  simp [launch,face];omega

/-- If the true matrix element is bounded below by g, a finite
two-domain-vector energy remainder gives a nonzero hop. Bounds here
refer to successive *selectively measured* states, not a ballistic cone. -/
theorem positiveStep (g t m err : Rat) (hg : 0<g) (ht : 0<t)
    (hb : t*m≤g) (he : err≤t*(t*m)/2) : 0<t*g-err := by
  have h1 : 0<t*g := Rat.mul_pos ht hg
  have h2 : t*(t*m)≤t*g := Rat.mul_le_mul_of_nonneg_left hb (by grind)
  grind
end LQG.Canonical.CubicDustMeasuredRelay
