import LQG.Kinematics.KSFourSpinLittleGroups
/-! Full SU(2) invariance for four actual spin-1/2 probes.
Both necessary round-metric constraints are also sufficient: the
resulting vector is an explicit sum of two determinant tensors.
The kernel checks an arbitrary, nondiagonal, determinant-one matrix,
not just the quaternion generators or a few test rotations. -/
namespace LQG.Kinematics.KS.MagneticFour
def eps {R}[Lean.Grind.CommRing R]:Bool→Bool→R
 | false,true=>1 | true,false=> -1 | _,_=>0
def det2 {R}[Lean.Grind.CommRing R](u:Bool→Bool→R):R:=
 u false false*u true true-u false true*u true false
def liftEps {R}[Lean.Grind.CommRing R](u:Bool→Bool→R)(a b:Bool):R:=
 sumBits fun i=>sumBits fun j=>u a i*u b j*eps i j
theorem unit_determinant_tensor {R}[Lean.Grind.CommRing R](u:Bool→Bool→R)(h:det2 u=1)
 (a b:Bool):liftEps u a b=eps a b:=by
 unfold det2 at h
 cases a <;> cases b <;> simp [liftEps,sumBits,eps] <;> grind
def packet {R}[Lean.Grind.CommRing R](x y:R)(w:Word):R:=
 x*eps w.a w.c*eps w.b w.d+y*eps w.a w.b*eps w.c w.d
def rotated {R}[Lean.Grind.CommRing R](u:Bool→Bool→R)(F:Word→R)(w:Word):R:=
 sumWords fun s=>u w.a s.a*u w.b s.b*u w.c s.c*u w.d s.d*F s
theorem split_actual_fourfold_action {R}[Lean.Grind.CommRing R](u:Bool→Bool→R)(x y:R)(w:Word):
 rotated u (packet x y) w=
 x*liftEps u w.a w.c*liftEps u w.b w.d+y*liftEps u w.a w.b*liftEps u w.c w.d:=by
 simp [rotated,packet,sumWords,sumBits,liftEps,eps]
 grind
theorem singlets_fixed {R}[Lean.Grind.CommRing R](u:Bool→Bool→R)(h:det2 u=1)(x y:R):
 rotated u (packet x y)=packet x y:=by
 funext w
 rw [split_actual_fourfold_action]
 simp only [unit_determinant_tensor u h,packet]
def roundCoordinates {R}[Lean.Grind.CommRing R](x y:R):Bool→Bool→R
 | false,false=>0 | false,true=>x | true,false=>y | true,true=> -x-y
theorem explicit_four_magnetic_slots {R}[Lean.Grind.CommRing R](x y:R):
 synth (roundCoordinates x y)=packet x y:=by
 funext w
 obtain ⟨a,b,c,d⟩:=w
 cases a <;> cases b <;> cases c <;> cases d <;>
   simp [packet,synth,roundCoordinates,eps,odd,first,second,gaugeBit,Bool.xor] <;> grind
theorem all_round_packets {R}[Lean.Grind.CommRing R](q:Bool→Bool→R)
 (h:q false false=0 ∧ q false true+q true false+q true true=0):
 synth q=packet (q false true) (q true false):=by
 rw [← explicit_four_magnetic_slots]
 apply congrArg synth
 funext a b
 cases a <;> cases b <;> simp [roundCoordinates] <;> grind
theorem packet_independent {R}[Lean.Grind.CommRing R](x y u v:R)
 (h:packet x y=packet u v):x=u ∧ y=v:=by
 rw [← explicit_four_magnetic_slots,← explicit_four_magnetic_slots] at h
 have eq:=synth_injective _ _ h
 exact ⟨congrFun (congrFun eq false) true,congrFun (congrFun eq true) false⟩
#print axioms unit_determinant_tensor
#print axioms split_actual_fourfold_action
#print axioms singlets_fixed
#print axioms all_round_packets
end LQG.Kinematics.KS.MagneticFour
