import LQG.Phenomenology.HorizonMovingLevelBounds

/-! # Arbitrary real-area punctures with a fixed external rotating label
The external doubled angular momentum c=2J is not an area contribution.
Every allowed finite-level fusion output injects into a magnetic weight of
the inserted puncture. A real chemical tilt gives a pointwise upper bound
on *actual* finite-k paths; it is not an analytic continuation of γ or k.
Compare Ben Achour–Noui–Perez, arXiv:1607.02380v1 §III (one-colour case). -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset
open scoped BigOperators
noncomputable section

def magnetic(a m:ℕ):ℝ:=(a:ℝ)-2*m
def tiltCharacter(η:ℝ)(a:ℕ):ℝ:=∑m∈range (a+1),exp (η*magnetic a m)
def tiltPressure(k:ℕ)(u β η:ℝ):ℝ:=∑i∈range k,boltzmann u β (i+1)*tiltCharacter η (i+1)

theorem tilt_fusion (k a c:ℕ)(η:ℝ):
    ∑j∈range (width k a c+1),exp (-η*(output a c j:ℕ))≤exp (-η*c)*tiltCharacter η a:=by
  let b:=a-min a c
  let I:=range (width k a c+1)
  have hb:b+width k a c≤a:=by unfold b width;omega
  have id(j:ℕ):((output a c j):ℝ)=(c:ℝ)-magnetic a (b+j):=by
    have h:(output a c j)+a=c+2*(b+j):=by unfold output low b;omega
    have hr:=congrArg (fun z:ℕ=>(z:ℝ)) h;push_cast at hr;unfold magnetic;push_cast;linarith only [hr]
  have target:I.image (fun j=>b+j)⊆range (a+1):=by
    intro x hx;rcases mem_image.mp hx with ⟨j,hj,rfl⟩;have h:=mem_range.mp hj;apply mem_range.mpr;omega
  unfold tiltCharacter;rw [Finset.mul_sum]
  have eq:∑j∈I,exp (-η*(output a c j:ℕ))=∑m∈I.image (fun j=>b+j),exp (-η*c)*exp (η*magnetic a m):=by
    rw [sum_image (by intro x _ y _ h;exact Nat.add_left_cancel h : Set.InjOn (fun j:ℕ=>b+j) I)]
    apply sum_congr rfl;intro j _;rw [id,←exp_add];congr 1;ring
  exact eq.le.trans (sum_le_sum_of_subset_of_nonneg target (fun _ _ _=>(mul_pos (exp_pos _) (exp_pos _)).le))

theorem tilt_transfer (k c:ℕ)(u β η K A:ℝ)(hK:0≤K):
    edgeSum k c (fun a d=>K*exp (β*(A-colorArea u a))*exp (-η*d))≤
       tiltPressure k u β η*(K*exp (β*A)*exp (-η*c)):=by
  unfold edgeSum tiltPressure;rw [Finset.sum_mul]
  apply sum_le_sum;intro i hi
  let C:=K*exp (β*(A-colorArea u (i+1)))
  change ∑j∈range _,C*exp (-η*(output (i+1) c j:ℕ))≤_
  rw [←Finset.mul_sum]
  calc _≤C*(exp (-η*c)*tiltCharacter η (i+1)):=mul_le_mul_of_nonneg_left (tilt_fusion _ _ _ _) (mul_nonneg hK (exp_pos _).le)
       _=_:=by unfold C boltzmann;rw [show β*(A-colorArea u (i+1))=β*A+(-β*colorArea u (i+1)) by ring,exp_add];ring

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.tilt_transfer
