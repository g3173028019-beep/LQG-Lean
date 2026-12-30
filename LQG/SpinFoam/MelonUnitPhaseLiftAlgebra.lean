import LQG.SpinFoam.MelonPhaseLiftFiber
import LQG.SpinFoam.MelonLossAlgebra

/-! The algebraic eight-fold phase lift preserves unit modulus.
Work with a norm into an ordered field, requiring exactly the
multiplicativity/nonnegativity/division laws satisfied by the real
complex modulus. The same generic field core proof therefore
preserves the phase torus, not merely arbitrary nonzero field
elements. No continuous path/topological or physical realization
claim is made by this module. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind Std

variable {K R : Type} [Field K] [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure PhaseNorm (K R : Type) [Field K] [Field R] [LE R] where
  norm : K→R
  nonnegative : ∀z,0≤norm z
  zero_norm : norm 0=0
  one_norm : norm 1=1
  product : ∀z w,norm (z*w)=norm z*norm w
  quotient : ∀z w,norm (z/w)=norm z/norm w

def unitCycle (N : PhaseNorm K R) (t : CyclePhases K) : Prop :=
  N.norm t.t0=1 ∧ N.norm t.t1=1 ∧ N.norm t.t2=1 ∧ N.norm t.t3=1 ∧
  N.norm t.q0=1 ∧ N.norm t.q1=1 ∧ N.norm t.q2=1

def unitEdge (N : PhaseNorm K R) (z : EdgePhases K) : Prop :=
  N.norm z.a=1 ∧ N.norm z.b=1 ∧ N.norm z.c=1 ∧ N.norm z.d=1 ∧
    N.norm z.e=1 ∧ N.norm z.f=1

theorem norm_one_nonzero (N : PhaseNorm K R) (z : K) (h : N.norm z=1) : z≠0 := by
  intro H
  rw [H,N.zero_norm] at h
  exact Field.zero_ne_one h

theorem unit_targets_good (N : PhaseNorm K R) (t : CyclePhases K)
    (h : unitCycle N t) : goodCycle t := by
  obtain ⟨a,b,c,d,e,f,g⟩:=h
  exact ⟨norm_one_nonzero N _ a,norm_one_nonzero N _ b,norm_one_nonzero N _ c,
    norm_one_nonzero N _ d,norm_one_nonzero N _ e,norm_one_nonzero N _ f,norm_one_nonzero N _ g⟩

theorem unit_edges_good (N : PhaseNorm K R) (z : EdgePhases K)
    (h : unitEdge N z) : goodEdge z := by
  obtain ⟨a,b,c,d,e,f⟩:=h
  exact ⟨norm_one_nonzero N _ a,norm_one_nonzero N _ b,norm_one_nonzero N _ c,
    norm_one_nonzero N _ d,norm_one_nonzero N _ e,norm_one_nonzero N _ f⟩

theorem norm_square (N : PhaseNorm K R) (z : K) :
    N.norm (z^2)=(N.norm z)^2 := by
  have E:z^2=z*z := by grind
  rw [E,N.product]
  grind

theorem unit_square_positive (N : PhaseNorm K R) (z : K)
    (h : N.norm (z^2)=1) : N.norm z=1 := by
  rw [norm_square] at h
  have E:(N.norm z-1)*(N.norm z+1)=0 := by grind
  rcases Field.of_mul_eq_zero E with E|E
  · grind
  · have P:=N.nonnegative z
    have Q:=OrderedRing.zero_lt_one (R:=R)
    grind

theorem unit_norm_roots (N : PhaseNorm K R) (t : CyclePhases K) (h : unitCycle N t) :
    N.norm (rootA t)=1 ∧ N.norm (rootB t)=1 ∧ N.norm (rootC t)=1 := by
  obtain ⟨t0,t1,t2,t3,q0,q1,q2⟩:=h
  simp only [rootA,rootB,rootC,N.quotient,N.product,t0,t1,t2,t3,q0,q1,q2]
  grind

theorem unit_norm_lift (N : PhaseNorm K R) (t : CyclePhases K) (h : unitCycle N t)
    (a b c : K) (ha : a^2=rootA t) (hb : b^2=rootB t) (hc : c^2=rootC t) :
    unitEdge N (lift t a b c) := by
  obtain ⟨A,B,C⟩:=unit_norm_roots N t h
  have U := unit_square_positive N a (ha ▸ A)
  have V := unit_square_positive N b (hb ▸ B)
  have W := unit_square_positive N c (hc ▸ C)
  obtain ⟨t0,t1,t2,t3,q0,q1,q2⟩:=h
  simp only [unitEdge,lift,N.quotient,N.product,t0,t1,t2,t3,q0,q1,q2,U,V,W]
  grind

theorem unit_edges_from_unit_cycles (N : PhaseNorm K R) (z : EdgePhases K)
    (h : goodEdge z) (t : CyclePhases K) (H : cycles z=t)
    (ht : unitCycle N t) : unitEdge N z := by
  obtain ⟨A,B,C,L⟩:=every_phase_lift_generated z h t H
  rw [L]
  exact unit_norm_lift N t ht _ _ _ A B C

theorem unit_compatible_target_lift (N : PhaseNorm K R) (t : CyclePhases K)
    (hu : unitCycle N t) (hr : phaseRelation t)
    (roots : ∀x:K,∃r:K,r^2=x) (h2 : (2:K)≠0) :
    ∃z:EdgePhases K,unitEdge N z ∧ cycles z=t ∧
      (∀b:Bool×Bool×Bool,unitEdge N (signBitsAction z b) ∧ cycles (signBitsAction z b)=t) ∧
      (∀w:EdgePhases K,unitEdge N w→cycles w=t→∃b:Bool×Bool×Bool,w=signBitsAction z b) ∧
      (∀a b:Bool×Bool×Bool,signBitsAction z a=signBitsAction z b→a=b) := by
  obtain ⟨a,A⟩:=roots (rootA t)
  obtain ⟨b,B⟩:=roots (rootB t)
  obtain ⟨c,C⟩:=roots (rootC t)
  let z:=lift t a b c
  have U : unitEdge N z := unit_norm_lift N t hu a b c A B C
  have H : cycles z=t := lift_three_roots t (unit_targets_good N t hu) hr a b c A B C
  have G := unit_edges_good N z U
  obtain ⟨all,ex,inj⟩:=phase_fiber_eight_lifts z G h2
  refine ⟨z,U,H,?_,?_,inj⟩
  · intro bits
    have Z : cycles (signBitsAction z bits)=t := (all bits).trans H
    have z0 : goodEdge (signBitsAction z bits) := by
      obtain ⟨ga,gb,gc,gd,ge,gf⟩:=G
      have S1:=binary_sign_square (K:=K) bits.1
      have S2:=binary_sign_square (K:=K) bits.2.1
      have S3:=binary_sign_square (K:=K) bits.2.2
      simp only [goodEdge,signBitsAction,nodeSignAction]
      grind
    exact ⟨unit_edges_from_unit_cycles N _ z0 t Z hu,Z⟩
  · intro w W Q
    exact ex w (unit_edges_good N w W) (Q.trans H.symm)

#print axioms unit_norm_lift
#print axioms unit_edges_from_unit_cycles
#print axioms unit_compatible_target_lift
end LQG.SpinFoam.ClosedTransport
