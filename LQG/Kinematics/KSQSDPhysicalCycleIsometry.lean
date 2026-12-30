import Std.Tactic

/-! Actual original-QSD normalized vector-cycle refinement: the
endpoint fundamental Haar spin algebra and exact Gram compression. -/
namespace LQG.Kinematics.KS.QSDPhysicalCycleIsometry
open Lean.Grind

def eps (i j k : Nat) : Int :=
  if (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
     (i=2 ∧ j=0 ∧ k=1) then 1
  else if (i=2 ∧ j=1 ∧ k=0) ∨ (i=1 ∧ j=0 ∧ k=2) ∨
     (i=0 ∧ j=2 ∧ k=1) then -1 else 0

-- Real quaternion matrices on the normalized four fundamental
-- Haar angular coordinates: left imaginary multiplication and
-- opposite right multiplication. Hermitian spin multiplies by i/2.
def L (b : Fin 3) (r c : Fin 4) : Int :=
  if r.val=0 then (if c.val=b.val+1 then -1 else 0)
  else if c.val=0 then (if r.val=b.val+1 then 1 else 0)
  else eps b.val (c.val-1) (r.val-1)

def Rg (b : Fin 3) (r c : Fin 4) : Int :=
  if r.val=0 then (if c.val=b.val+1 then 1 else 0)
  else if c.val=0 then (if r.val=b.val+1 then -1 else 0)
  else eps b.val (c.val-1) (r.val-1)

def prodEntry (A B : Fin 3 → Fin 4 → Fin 4 → Int)
    (b : Fin 3) (r c : Fin 4) : Int :=
  A b r 0*B b 0 c+A b r 1*B b 1 c+
  A b r 2*B b 2 c+A b r 3*B b 3 c

def axisSum (A B : Fin 3 → Fin 4 → Fin 4 → Int)
    (r c : Fin 4) : Int :=
  prodEntry A B 0 r c+prodEntry A B 1 r c+prodEntry A B 2 r c

/-- Each actual endpoint gives half of the conjugation spin-one
generator after projection onto the vector Haar triplet. -/
theorem half_triplet :
    ∀ b : Fin 3, ∀ r c : Fin 4, r.val≠0 → c.val≠0 →
      L b r c=Rg b r c := by decide

/-- True fundamental endpoint quadratic spin 3/4. -/
theorem fundamental_left :
    ∀ r c : Fin 4, axisSum L L r c=(if r=c then -3 else 0) := by decide
theorem fundamental_right :
    ∀ r c : Fin 4, axisSum Rg Rg r c=(if r=c then -3 else 0) := by decide

/-- On the vector Haar triplet the endpoint cross dot is +1/4
after the physical i²/4 normalization, not a fictitious spin sum. -/
theorem actual_cross_triplet :
    ∀ r c : Fin 4, r.val≠0 → c.val≠0 →
      axisSum L Rg r c=(if r=c then -1 else 0) := by decide

section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a
def squareSum (x y z : A) := x*x+y*y+z*z
def sand (x y z b : A) := x*b*x+y*b*y+z*b*z
def dcomm (x y z b : A) := br x (br x b)+br y (br y b)+br z (br z b)

/-- Exact unnormalized SU(2) Casimir-channel identity, even for
arbitrary noncommuting old operator b. -/
theorem double_commutator (x y z b : A) :
    dcomm x y z b=
       squareSum x y z*b+b*squareSum x y z-(sand x y z b+sand x y z b) := by
  simp only [dcomm,br,squareSum,sand,Semiring.left_distrib,
    Semiring.right_distrib,Semiring.mul_assoc]
  grind

theorem central_casimir_compression (x y z b q : A)
    (hq:squareSum x y z=q) (hc:b*q=q*b) :
    sand x y z b+sand x y z b=q*b+q*b-dcomm x y z b := by
  have h:=double_commutator x y z b
  rw [hq,hc] at h
  grind

/-- Actual spin-one angular vector acting on the inserted old
J-vector yields +J/s, before dividing by old Casimir s. -/
theorem conjugation_spin_numerator (x y z ii : A)
    (hxy:br x y=ii*z) (hi:ii*ii= -1) :
    -(ii*br x y)=z := by
  rw [hxy, ←Semiring.mul_assoc, hi]
  grind
end

section
variable {R : Type} [CommRing R]

-- All Gram correction entries below are multiplied by 4*s,
-- where s is the chosen old face Casimir j(j+1).
def diagI (s p : R) := -s*p
def diagOther (s p a : R) := p*(4*a+3*s)
def mixedI (s p0 p a joint : R) := (-4+2*p0)*a-2*s*p+s*joint
def mixedOther (s p q a b joint : R) := 2*q*a+2*p*b+s*joint

/-- Exact selected insertion-row Gauss check for arbitrary
normalized cycle occupation probabilities of actual endpoint pairs. -/
theorem inserted_row (s p0 p1 p2 p3 a b c u v w : R)
    (hg:a+b+c= -s) (hp:p0+p1+p2+p3=2) (hr:u+v+w=p0) :
    diagI s p0+
    mixedI s p0 p1 a u+mixedI s p0 p2 b v+mixedI s p0 p3 c w=0 := by
  have hsum:p1+p2+p3=2-p0 := by grind
  calc
    _= (-4+2*p0)*(a+b+c)-2*s*(p1+p2+p3)+s*(u+v+w)-s*p0 := by
      simp only [diagI,mixedI]
      grind only
    _=0 := by rw [hg,hsum,hr]; grind only

/-- Any other row: p is its endpoint incidence probability,
u,v,w the pair probabilities with the three other old germs. -/
theorem other_row (s p0 p q r a b c u v w : R)
    (hg:a+b+c= -s) (hp:p0+p+q+r=2) (hr:u+v+w=p) :
    diagOther s p a + mixedI s p0 p a u+
    mixedOther s p q a b v+mixedOther s p r a c w=0 := by
  calc
    _=2*p*(a+b+c)+(2*(p0+p+q+r)-4)*a+s*p+s*(u+v+w) := by
      simp only [diagOther,mixedI,mixedOther]
      grind only
    _=0 := by rw [hg,hp,hr]; grind only
end

end LQG.Kinematics.KS.QSDPhysicalCycleIsometry
