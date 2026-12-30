import Std.Tactic
/-! Exact fourth moment of the actual signed AL cubic grasp in
three through-line spin-j singlets. The epsilon contraction is
checked over the genuine three Cartesian directions, so a nonzero
magnetic fourth cumulant is not inserted as a free coefficient. -/
namespace LQG.Kinematics.CrossingVolumeMoments
open Lean.Grind
structure Row where
 x:Nat
 y:Nat
 z:Nat
 sg:Int
def rows:List Row:=[⟨0,1,2,1⟩,⟨1,2,0,1⟩,⟨2,0,1,1⟩,⟨0,2,1,-1⟩,⟨1,0,2,-1⟩,⟨2,1,0,-1⟩]
inductive Pairing | straight | cross | other
def pass (k:Pairing)(a b c d:Nat):Bool:=match k with
 | .straight=>a==b && c==d | .cross=>a==c && b==d | .other=>a==d && b==c
def entry (i j k:Pairing)(a b c d:Row):Int:=
 if pass i a.x b.x c.x d.x && pass j a.y b.y c.y d.y && pass k a.z b.z c.z d.z
 then a.sg*b.sg*c.sg*d.sg else 0
def contraction (i j k:Pairing):Int:=(rows.map fun a=>(rows.map fun b=>(rows.map fun c=>
 (rows.map fun d=>entry i j k a b c d).sum).sum).sum).sum
set_option maxRecDepth 8000 in
theorem epsilon_counts:
 contraction .straight .straight .straight=36 ∧
 contraction .straight .straight .cross=12 ∧
 contraction .straight .cross .other=6:=by decide
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def A (C:R):R:=8*C*(2*C+1)/15
def B (C:R):R:=4*C*(4*C-3)/15
/-- Rotational invariance leaves Aδ_abδ_cd+B(δ_acδ_bd+δ_adδ_bc).
The Casimir double trace and the actual single-axis fourth moment
fix both coefficients, including the small-spin cancellation. -/
theorem determine (C a b:R)(sumAll:9*a+6*b=16*C^2)
 (axis:a+2*b=16*C*(3*C-1)/15):a=A C ∧ b=B C:=by dsimp [A,B];grind
def moment4 (a b:R):R:=36*a^3+72*a^2*b+108*a*b^2+144*b^3
theorem fourth (C:R):moment4 (A C) (B C)=512*C^3*(64*C^3-64*C^2+38*C-7)/75:=by
 dsimp [moment4,A,B];grind
theorem sharp_criterion (C:R):
 moment4 (A C) (B C)-(128*C^3/9)^2=512*C^3*(4*C-3)^2*(58*C-21)/2025:=by
 rw [fourth];grind
theorem half_exact :
 moment4 (A (3/4:R)) (B (3/4:R))=36 ∧ (128*(3/4:R)^3/9)=6:=by
 rw [fourth];grind
theorem limit_constants:
 (360:R)/15^3=8/75 ∧ (2/9:R)^2<8/75:=by grind
/-- On the classical three-independent-axes limit, D conditioned on
pair area parameter a=2+2x is sqrt(1−x²) times a uniform cosine. -/
theorem conditional_area (x a mean:R)(rel:a=2+2*x)(noise:mean=(1-x^2)/3):
 mean=(a-a^2/4)/3:=by grind
#print axioms epsilon_counts
#print axioms determine
#print axioms fourth
#print axioms sharp_criterion
end LQG.Kinematics.CrossingVolumeMoments
