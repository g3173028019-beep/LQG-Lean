import Std
/-! Exact all-level combinatorics for reading any SU(2)_k fusion block
with one of its own genuine fundamental punctures. The two monodromy
eigenphase labels are disjoint. Every single-edge change shares a
prefix, and the extremal Racah column has exactly one summand, never
a root-of-unity zero. See horizon-braid-bulk-compensation.md. -/
namespace LQG.Phenomenology.HorizonBraidBulkCompensation
def upper (h:Nat):Nat:=h
def lower (k h:Nat):Nat:=2*k+2-h
def read (k e:Nat):Nat:=if e≤k then e else 2*k+2-e
theorem phase_read (k h j:Nat)(vk:h≤k)(vj:j≤k):
    read k (upper h)=h ∧ read k (lower k h)=h ∧
    upper j<lower k h:=by
  have hn:¬2*k+2-h≤k:=by omega
  simp [read,upper,lower,vk,hn] <;> omega
def tri (k a b c:Int):Prop:=
    0≤a ∧ a≤k ∧ 0≤b ∧ b≤k ∧ 0≤c ∧ c≤k ∧
    a≤b+c ∧ b≤a+c ∧ c≤a+b ∧ a+b+c≤2*k
def tight (l a b r z:Int):Prop:=z=a-b ∨ z=b-a ∨ z=l-r ∨ z=r-l
theorem opposite_extremal (k l a b r y:Int)(left:tri k l a y)
    (right:tri k y b r)(p:(l+a+y)%2=0)(s:(y+b+r)%2=0):
    ∃z,tri k a b z ∧ tri k l r z ∧ (a+b+z)%2=0 ∧
    (l+r+z)%2=0 ∧ tight l a b r z:=by
  unfold tri at left right
  by_cases h:a-b≥b-a ∧ a-b≥l-r ∧ a-b≥r-l
  · exact ⟨a-b,by dsimp [tri,tight];omega⟩
  by_cases j:b-a≥l-r ∧ b-a≥r-l
  · exact ⟨b-a,by dsimp [tri,tight];omega⟩
  by_cases v:l-r≥r-l
  · exact ⟨l-r,by dsimp [tri,tight];omega⟩
  · exact ⟨r-l,by dsimp [tri,tight];omega⟩
/-- Twice the quantum Racah summation index is used throughout. -/
def row (l a b r y z s:Int):Prop:=
    l+a+y≤s ∧ b+r+y≤s ∧ a+b+z≤s ∧ l+r+z≤s ∧
    s≤l+a+b+r ∧ s≤l+b+y+z ∧ s≤a+r+y+z
theorem extremal_one_term (k l a b r y z:Int)(a1:tri k l a y)
    (a2:tri k y b r)(a3:tri k a b z)(a4:tri k l r z)(sat:tight l a b r z):
    ∃s,row l a b r y z s ∧ s≤2*k ∧ ∀v,row l a b r y z v→v=s:=by
  unfold tri at a1 a2 a3 a4
  rcases sat with s|s|s|s
  · refine ⟨l+a+y,?_,?_,?_⟩
    · unfold row;omega
    · omega
    · intro v hv;unfold row at hv;omega
  · refine ⟨b+r+y,?_,?_,?_⟩
    · unfold row;omega
    · omega
    · intro v hv;unfold row at hv;omega
  · refine ⟨l+a+y,?_,?_,?_⟩
    · unfold row;omega
    · omega
    · intro v hv;unfold row at hv;omega
  · refine ⟨b+r+y,?_,?_,?_⟩
    · unfold row;omega
    · omega
    · intro v hv;unfold row at hv;omega
/-- Adjacent reachable parent branches can be joined by one Racah
recoupling, with the same earlier path, including either level wall. -/
theorem common_prefix (k a y lo hi x v:Int)(a0:0<a)(ak:a<k)
    (x0:lo≤x)(x1:x≤hi)(v0:lo≤v)(v1:v≤hi)
    (xa:tri k y a x)(va:tri k (y+2) a v)(pa:(lo-y-a)%2=0):
    ∃j,lo≤j ∧ j≤hi ∧ tri k y a j ∧ tri k (y+2) a j ∧ (j-y-a)%2=0:=by
  unfold tri at xa va
  by_cases s:lo≥a-y ∧ lo≥y+2-a
  · exact ⟨lo,by dsimp [tri];omega⟩
  by_cases t:a-y≥y+2-a
  · exact ⟨a-y,by dsimp [tri];omega⟩
  · exact ⟨y+2-a,by dsimp [tri];omega⟩
end LQG.Phenomenology.HorizonBraidBulkCompensation
#print axioms LQG.Phenomenology.HorizonBraidBulkCompensation.opposite_extremal
#print axioms LQG.Phenomenology.HorizonBraidBulkCompensation.extremal_one_term
#print axioms LQG.Phenomenology.HorizonBraidBulkCompensation.common_prefix
