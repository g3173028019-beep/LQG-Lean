import LQG.SpinFoam.MelonRepeatedRootPhaseAlgebra

/-! Exact seven-cycle phase-cover algebra over a field, independently
kernel checked without Mathlib. For genuine complex returns of
nonzero unit modulus, these are the actual multiplicative phase
coordinates. The triangle/square relation is sufficient for a
lift once three square roots are selected, and every lift differs
by a central node-sign operation. This is an algebraic covering
statement; no physical realization assumption on arbitrary phase
targets is made. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

structure EdgePhases (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

structure CyclePhases (K : Type) where
  t0 : K
  t1 : K
  t2 : K
  t3 : K
  q0 : K
  q1 : K
  q2 : K

def cycles (z : EdgePhases K) : CyclePhases K :=
  ⟨z.d*z.e*z.f,z.b*z.c*z.f,z.a*z.c*z.e,z.a*z.b*z.d,
   z.b*z.c*z.d*z.e,z.a*z.c*z.d*z.f,z.a*z.b*z.e*z.f⟩

def phaseRelation (t : CyclePhases K) : Prop :=
  t.t0*t.t1*t.t2*t.t3=t.q0*t.q1*t.q2

def goodCycle (t : CyclePhases K) : Prop :=
  t.t0≠0 ∧ t.t1≠0 ∧ t.t2≠0 ∧ t.t3≠0 ∧ t.q0≠0 ∧ t.q1≠0 ∧ t.q2≠0

def goodEdge (z : EdgePhases K) : Prop :=
  z.a≠0 ∧ z.b≠0 ∧ z.c≠0 ∧ z.d≠0 ∧ z.e≠0 ∧ z.f≠0

theorem edge_cycle_relation (z : EdgePhases K) : phaseRelation (cycles z) := by
  simp only [phaseRelation,cycles];grind

theorem phase_square_relations (z : EdgePhases K) :
    z.a^2*(cycles z).q0=(cycles z).t2*(cycles z).t3 ∧
    z.b^2*(cycles z).q1=(cycles z).t1*(cycles z).t3 ∧
    z.c^2*(cycles z).q2=(cycles z).t1*(cycles z).t2 ∧
    z.d^2*(cycles z).q2=(cycles z).t0*(cycles z).t3 ∧
    z.e^2*(cycles z).q1=(cycles z).t0*(cycles z).t2 ∧
    z.f^2*(cycles z).q0=(cycles z).t0*(cycles z).t1 := by
  simp only [cycles];grind

def rootA (t : CyclePhases K) : K := t.t2*t.t3/t.q0
def rootB (t : CyclePhases K) : K := t.t1*t.t3/t.q1
def rootC (t : CyclePhases K) : K := t.t1*t.t2/t.q2

def lift (t : CyclePhases K) (a b c : K) : EdgePhases K :=
  ⟨a,b,c,t.t3/(a*b),t.t2/(a*c),t.t1/(b*c)⟩

theorem rootA_nonzero (t : CyclePhases K) (h : goodCycle t) : rootA t≠0 := by
  obtain ⟨ht0,ht1,ht2,ht3,hq0,hq1,hq2⟩:=h
  unfold rootA
  grind

theorem rootB_nonzero (t : CyclePhases K) (h : goodCycle t) : rootB t≠0 := by
  obtain ⟨ht0,ht1,ht2,ht3,hq0,hq1,hq2⟩:=h
  unfold rootB
  grind

theorem rootC_nonzero (t : CyclePhases K) (h : goodCycle t) : rootC t≠0 := by
  obtain ⟨ht0,ht1,ht2,ht3,hq0,hq1,hq2⟩:=h
  unfold rootC
  grind

theorem phase_lift_is_nonzero (t : CyclePhases K) (h : goodCycle t) (a b c : K)
    (ha : a^2=rootA t) (hb : b^2=rootB t) (hc : c^2=rootC t) :
    goodEdge (lift t a b c) := by
  have A:=rootA_nonzero t h
  have B:=rootB_nonzero t h
  have C:=rootC_nonzero t h
  obtain ⟨ht0,ht1,ht2,ht3,hq0,hq1,hq2⟩:=h
  unfold goodEdge lift
  constructor
  · grind
  · constructor
    · grind
    · constructor
      · grind
      · constructor
        · grind
        · constructor <;> grind

theorem cycle_ext {u v:CyclePhases K}
    (h0 : u.t0=v.t0) (h1 : u.t1=v.t1) (h2 : u.t2=v.t2)
    (h3 : u.t3=v.t3) (q0 : u.q0=v.q0) (q1 : u.q1=v.q1) (q2 : u.q2=v.q2) : u=v := by
  cases u;cases v
  dsimp only at *
  simp only [h0,h1,h2,h3,q0,q1,q2]

theorem lift_pair_cancel (a b x : K) (ha : a≠0) (hb : b≠0) :
    a*b*(x/(a*b))=x := by grind

theorem lift_square_cancel (a b c x y : K) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    b*c*(x/(a*b))*(y/(a*c))=x*y/a^2 := by grind

theorem lift_square_from_root (a x y q : K) (ha : a≠0) (hq : q≠0)
    (H : a^2=x*y/q) : x*y/a^2=q := by grind

theorem lift_unique_missing_cycle (u v : CyclePhases K)
    (h1 : u.t1=v.t1) (h2 : u.t2=v.t2) (h3 : u.t3=v.t3)
    (q0 : u.q0=v.q0) (q1 : u.q1=v.q1) (q2 : u.q2=v.q2)
    (n1 : v.t1≠0) (n2 : v.t2≠0) (n3 : v.t3≠0)
    (hu : phaseRelation u) (hv : phaseRelation v) : u.t0=v.t0 := by
  unfold phaseRelation at hu hv
  rw [h1,h2,h3,q0,q1,q2] at hu
  clear h1 h2 h3 q0 q1 q2
  grind

theorem lift_three_roots (t : CyclePhases K) (h : goodCycle t)
    (hr : phaseRelation t) (a b c : K)
    (ha : a^2=rootA t) (hb : b^2=rootB t) (hc : c^2=rootC t) :
    cycles (lift t a b c)=t := by
  have A:=rootA_nonzero t h
  have B:=rootB_nonzero t h
  have C:=rootC_nonzero t h
  have az:a≠0 := by grind
  have bz:b≠0 := by grind
  have cz:c≠0 := by grind
  obtain ⟨ht0,ht1,ht2,ht3,hq0,hq1,hq2⟩:=h
  have H1 : (cycles (lift t a b c)).t1=t.t1 :=
    lift_pair_cancel b c t.t1 bz cz
  have H2 : (cycles (lift t a b c)).t2=t.t2 :=
    lift_pair_cancel a c t.t2 az cz
  have H3 : (cycles (lift t a b c)).t3=t.t3 :=
    lift_pair_cancel a b t.t3 az bz
  have J0 : (cycles (lift t a b c)).q0=t.q0 := by
    change b*c*(t.t3/(a*b))*(t.t2/(a*c))=_
    rw [lift_square_cancel a b c t.t3 t.t2 az bz cz]
    apply lift_square_from_root _ _ _ _ az hq0
    simpa only [rootA,CommSemiring.mul_comm] using ha
  have J1 : (cycles (lift t a b c)).q1=t.q1 := by
    change a*c*(t.t3/(a*b))*(t.t1/(b*c))=_
    rw [CommSemiring.mul_comm a b]
    rw [lift_square_cancel b a c t.t3 t.t1 bz az cz]
    apply lift_square_from_root _ _ _ _ bz hq1
    simpa only [rootB,CommSemiring.mul_comm] using hb
  have J2 : (cycles (lift t a b c)).q2=t.q2 := by
    change a*b*(t.t2/(a*c))*(t.t1/(b*c))=_
    rw [CommSemiring.mul_comm a c,CommSemiring.mul_comm b c]
    rw [lift_square_cancel c a b t.t2 t.t1 cz az bz]
    apply lift_square_from_root _ _ _ _ cz hq2
    simpa only [rootC,CommSemiring.mul_comm] using hc
  have H0:=lift_unique_missing_cycle (cycles (lift t a b c)) t H1 H2 H3 J0 J1 J2
    ht1 ht2 ht3 (edge_cycle_relation _) hr
  exact cycle_ext H0 H1 H2 H3 J0 J1 J2

theorem every_phase_lift_generated (z : EdgePhases K) (h : goodEdge z)
    (t : CyclePhases K) (H : cycles z=t) :
    z.a^2=rootA t ∧ z.b^2=rootB t ∧ z.c^2=rootC t ∧
      z=lift t z.a z.b z.c := by
  obtain ⟨az,bz,cz,dz,ez,fz⟩:=h
  rw [←H]
  obtain ⟨p,q,r,_,_,_⟩:=phase_square_relations z
  have hq0:(cycles z).q0≠0 := by simp only [cycles];grind
  have hq1:(cycles z).q1≠0 := by simp only [cycles];grind
  have hq2:(cycles z).q2≠0 := by simp only [cycles];grind
  refine ⟨?_,?_,?_,?_⟩
  · unfold rootA;grind
  · unfold rootB;grind
  · unfold rootC;grind
  · cases z with
    | mk a b c d e f =>
      simp only [cycles,lift] at *
      congr 1 <;> grind

def oneCycles : CyclePhases K := ⟨1,1,1,1,1,1,1⟩

def centralLift (a b c : K) : EdgePhases K := ⟨a,b,c,a*b,a*c,b*c⟩

theorem all_poles_central (z : EdgePhases K) (h : goodEdge z) :
    cycles z=oneCycles ↔ ∃a b c:K,a^2=1 ∧ b^2=1 ∧ c^2=1 ∧ z=centralLift a b c := by
  constructor
  · intro H
    obtain ⟨A,B,C,L⟩:=every_phase_lift_generated z h oneCycles H
    simp only [rootA,rootB,rootC,oneCycles] at A B C
    have A':z.a^2=1 := by grind
    have B':z.b^2=1 := by grind
    have C':z.c^2=1 := by grind
    refine ⟨z.a,z.b,z.c,A',B',C',?_⟩
    rw [L]
    unfold lift oneCycles centralLift
    congr 1 <;> grind
  · rintro ⟨a,b,c,ha,hb,hc,rfl⟩
    apply cycle_ext <;> simp only [cycles,centralLift,oneCycles] <;> grind

theorem square_roots_sign (a b : K) (h : a^2=b^2) :
    a=b ∨ a= -b := by
  have E:(a-b)*(a+b)=0 := by grind
  rcases Field.of_mul_eq_zero E with E|E
  · exact Or.inl (by grind)
  · exact Or.inr (by grind)

def nodeSignAction (a b c : K) (z : EdgePhases K) : EdgePhases K :=
  ⟨a*z.a,b*z.b,c*z.c,a*b*z.d,a*c*z.e,b*c*z.f⟩

theorem node_sign_preserves_cycles (a b c : K) (ha : a^2=1) (hb : b^2=1)
    (hc : c^2=1) (z : EdgePhases K) :
    cycles (nodeSignAction a b c z)=cycles z := by
  apply cycle_ext <;> simp only [cycles,nodeSignAction] <;> grind

#print axioms edge_cycle_relation
#print axioms phase_square_relations
#print axioms lift_three_roots
#print axioms every_phase_lift_generated
#print axioms all_poles_central
#print axioms node_sign_preserves_cycles
end LQG.SpinFoam.ClosedTransport
