import Std

namespace LQG.Canonical.ImprovedDustShiftedVolumeLaw

abbrev Matrix3 := Fin 3 → Fin 3 → Int

def mm (A B : Matrix3) : Matrix3 := fun i j =>
  A i 0*B 0 j + A i 1*B 1 j + A i 2*B 2 j

def ad (A B : Matrix3) : Matrix3 := fun i j => mm A B i j - mm B A i j

/-- 2X in the weighted U_n=sqrt(q_n) ψ_n basis. Positive/negative
parity change only the true central diagonal, here p=+1 or −1. -/
def H (p : Int) : Matrix3 := fun i j =>
  let q : Int := 2*(i.val : Int)+1
  if i = j then 2*q-(if i.val=0 then p else 0)
  else if i.val+1=j.val ∨ j.val+1=i.val then -q else 0

def V : Matrix3 := fun i j =>
  if i=j then 2*(i.val : Int)+1 else 0

def second (p : Int) : Int := -(ad (H p) (ad (H p) V) 0 0)
def fourth (p : Int) : Int :=
  ad (H p) (ad (H p) (ad (H p) (ad (H p) V))) 0 0

/-- Exact second and fourth jets of the infinite-line first-site
volume; four nearest-neighbour hops from 0 back to 0 cannot pass 2.
With the displayed scaling the physical divisors are 2³, 2⁵. -/
theorem fullParityJets :
    second 1 = 12 ∧ second (-1) = 12 ∧
    fourth 1 = -84 ∧ fourth (-1) = 108 := by
  decide +kernel

/-- For arbitrary shifted-orientation cusp q=(1−s,s), the local
defect in the first-neighbour double commutator is nonzero. -/
theorem cuspSlope (s : Rat) :
    (s-(1-s))^2-1 = -4*s*(1-s) := by grind

/-- Away from the central bond the linear-q recurrence has no
diagonal source beyond 4Q, regardless of the cosmological term. -/
theorem bulkCell (q : Rat) :
    2*q*((q+1)*((q+1)-q)+(q-1)*((q-1)-q))=4*q := by grind

end LQG.Canonical.ImprovedDustShiftedVolumeLaw
