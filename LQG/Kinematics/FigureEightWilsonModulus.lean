import LQG.Kinematics.ClosedCarrierUnitaryMatrices
/-! A genuine rank-two Gauss obstruction that two separate circle
holonomies miss. On the figure eight take a fixed half-turn on the
first petal and rotate the same half-turn about the k axis on the
second. Every individual petal has the same trace and even the same
conjugacy class, for every rational parameter. The Wilson trace of
their *ordered joint loop* recovers a real character-variety coordinate
on the exact rational points. -/
namespace LQG.Kinematics.ClosedCarrier.RationalSpin.FigureEight
def cosine (t : Rat) := (1-t*t)/(1+t*t)
def sine (t : Rat) := (2*t)/(1+t*t)
theorem denom_pos (t : Rat) : 0<1+t*t := by
  have h:=Lean.Grind.OrderedRing.sq_nonneg (a:=t);grind
theorem c_den (t : Rat) : cosine t*(1+t*t)=1-t*t := Rat.div_mul_cancel (Rat.ne_of_gt (denom_pos _))
theorem s_den (t : Rat) : sine t*(1+t*t)=2*t := Rat.div_mul_cancel (Rat.ne_of_gt (denom_pos _))
theorem norm_pair (t : Rat) : cosine t*cosine t+sine t*sine t=1 := by
  have p:=denom_pos t
  have h:=c_den t;have k:=s_den t;grind

def rotor (t : Rat) : U := ⟨⟨cosine t,0,0,sine t⟩,by dsimp [Q.norm];have h:=norm_pair t;grind⟩
def second (t : Rat) : U := rotor t*unitI*(rotor t)⁻¹
def mixed (t : Rat) : Rat := trace (unitI*second t)
theorem same_petal_class (t : Rat) : ∃k:U,second t=k*unitI*k⁻¹ := ⟨rotor t,rfl⟩
theorem traces_fixed (t : Rat) : trace unitI=0 ∧ trace (second t)=0 := by
  have h:trace unitI=0 := by dsimp [trace,unitI];grind
  exact ⟨h,(trace_conjugate _ _).trans h⟩
theorem actual_joint (t : Rat) : mixed t=4*sine t*sine t-2 := by
  have h:=norm_pair t
  change 2*(Q.product unitI.val (Q.product (Q.product (rotor t).val unitI.val) (rotor t).val.bar)).a=_
  dsimp [Q.product,Q.bar,unitI,rotor];grind
def Together (u v : Rat) : Prop := ∃k:U,unitI=k*unitI*k⁻¹ ∧ second v=k*second u*k⁻¹
theorem joint_invariant {u v : Rat} (h : Together u v) : mixed u=mixed v := by
  obtain ⟨k,h0,h1⟩:=h
  change trace (unitI*second u)=trace (unitI*second v)
  calc
    _ = trace (k*(unitI*second u)*k⁻¹) := (trace_conjugate k _).symm
    _ = trace ((k*unitI*k⁻¹)*(k*second u*k⁻¹)) := by simp only [Laws.assoc,inv_left]
    _ = _ := by rw [←h0,←h1]

theorem sine_fiber {u v : Rat} (eq : sine u=sine v) : u=v ∨ u*v=1 := by
  have h : 2*u*(1+v*v)=2*v*(1+u*u) := by
    calc _= (sine u*(1+u*u))*(1+v*v) := by rw [s_den]
         _= (sine v*(1+v*v))*(1+u*u) := by rw [eq];grind
         _=_ := by rw [s_den]
  have z:(u-v)*(1-u*v)=0 := by grind
  rcases Rat.mul_eq_zero.mp z with a|a <;> grind
theorem sine_neg (v : Rat) : sine (-v) = -sine v := by
  have h:=s_den v;have h':=s_den (-v);have p:=denom_pos v;grind
theorem joint_fiber {u v : Rat} (eq : mixed u=mixed v) :
    u=v ∨ u*v=1 ∨ u= -v ∨ u*v= -1 := by
  rw [actual_joint,actual_joint] at eq
  have z:(sine u-sine v)*(sine u+sine v)=0 := by grind
  rcases Rat.mul_eq_zero.mp z with a|a
  · have h:sine u=sine v := by grind
    rcases sine_fiber h with e|e;exact Or.inl e;exact Or.inr (Or.inl e)
  · have h:sine u=sine (-v) := by rw [sine_neg];grind
    rcases sine_fiber h with e|e;exact Or.inr (Or.inr (Or.inl e))
    exact Or.inr (Or.inr (Or.inr (by grind)))
/-- The parameter is injective on an unbounded rational half-line,
although no single-petal Wilson observable distinguishes any pair. -/
theorem distinguish {u v : Rat} (hu : 2≤u) (hv : 2≤v) :
    Together u v ↔ u=v := by
  constructor
  · intro h
    have pos:0≤(u-2)*(v-2) := Rat.mul_nonneg (by grind) (by grind)
    rcases joint_fiber (joint_invariant h) with e|e|e|e <;> grind
  · rintro rfl;exact ⟨1,by simp only [Laws.unitL,inv_unit,Laws.unitR],by simp only [Laws.unitL,inv_unit,Laws.unitR]⟩
#print axioms actual_joint
#print axioms joint_fiber
#print axioms distinguish
end LQG.Kinematics.ClosedCarrier.RationalSpin.FigureEight
