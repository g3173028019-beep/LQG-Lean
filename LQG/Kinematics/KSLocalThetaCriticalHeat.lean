import Std.Tactic

/-! Critical joint shrinkage/heat-width asymptotic of the actual
unmarked theta graph. The integer Gaussian moment expansion
certifies the oscillatory overlap polynomial for kappa=2. -/
namespace LQG.Kinematics.KS.LocalThetaCriticalHeat

structure Monomial where
  u : Nat
  v : Nat
  z : Nat
  c : Int

def mul (a b : Monomial) : Monomial :=
  ⟨a.u+b.u,a.v+b.v,a.z+b.z,a.c*b.c⟩
def pmul (a b : List Monomial) : List Monomial :=
  a.flatMap (fun x => b.map (mul x))

/-- Four times each of the three gauge-normal link momenta squared,
after completing the conditional two-dimensional Gaussian square. -/
def p1 : List Monomial := [⟨0,0,2,65⟩,⟨2,0,0,4⟩,⟨1,0,1,-4⟩]
def p2 : List Monomial := [⟨0,0,2,20⟩,⟨0,2,0,4⟩,⟨0,1,1,16⟩]
def p0 : List Monomial :=
  [⟨0,0,2,17⟩,⟨2,0,0,4⟩,⟨0,2,0,4⟩,⟨1,0,1,4⟩,⟨0,1,1,-16⟩]
def p : List Monomial := pmul (pmul p0 p1) p2
def psq : List Monomial := pmul p p

/-- Gaussian moments, excluding the powers of 2 in the denominator. -/
def mom : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1)*mom n

def qcoeff (n : Nat) : Int :=
  psq.foldl (fun acc m => if m.z=2*n then
    acc+m.c*Int.ofNat (mom m.u*mom m.v*2^(6-(m.u+m.v)/2))
    else acc) 0

def q : List Int :=
  [4423680,79380480,713819136,-621308928,6216114944,-319872000,31258240000]
/- Common integer factor 4^6*2^6 in the conditional moments. -/
set_option maxHeartbeats 1200000 in
theorem gaussian_coefficients : (List.range 7).map qcoeff=q := by
  decide +kernel

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def hermiteCoeff (n k : Nat) : Int :=
  if k≤n then
    (if k%2=0 then 1 else -1)*
      Int.ofNat ((fact (2*n)*2^(2*k))/(fact (n-k)*fact (2*k)))
  else 0

def tcoeff (k : Nat) : Int :=
  (List.range 7).foldl (fun acc n =>
    acc+(q.getD n 0)*Int.ofNat (51^(6-n))*hermiteCoeff n k) 0

def coeff : List Int :=
  [48182075532,-157112295948,140304261321,-57415128804,
    10833361164,-888792000,27040000]

theorem hermite_coefficients :
    (List.range 7).map tcoeff=coeff.map (fun x=>4734976*x) := by
  decide +kernel

def evalScaled (n d : Int) : Int :=
  (List.range 7).foldl (fun acc k=>
    acc+coeff.getD k 0*n^k*d^(6-k)) 0

/-- Two sign changes at exact rational endpoints, not inferred from
floating point root finding. -/
theorem critical_zero_brackets :
    evalScaled 4679 10000>0 ∧ evalScaled 4680 10000<0 ∧
    evalScaled 48859 10000<0 ∧ evalScaled 48860 10000>0 := by
  decide +kernel

end LQG.Kinematics.KS.LocalThetaCriticalHeat
