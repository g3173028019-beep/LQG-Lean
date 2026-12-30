import LQG.Kinematics.FundamentalContactGram
import LQG.Kinematics.FourContactSignedProjection
/-! Exact reduction of the real span of the four measured mixed
Wilson words for each of the two explicit spin sectors. The kinematic
Gram matrix is strictly positive on all four coordinates. The finite
graph-stabilizer pairing has rank one, kernel exactly the zero-sum
packets, and is positive on the surviving component. All other SU(2)
labels and the pointwise infinite ambient stabilizer are excluded from
this finite-sector statement. -/
namespace LQG.Kinematics.PetalOrientation.MixedOrbit.Packets
open Lean.Grind Tetra
open LQG.Kinematics.Trefoil.Fiber (Mean)
open LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Sector | fundamental | vector deriving DecidableEq
abbrev Packet (R:Type u):=Mark→R
def sum (x:Packet R):R:=x .E+x .N+x .W+x .S
def pointPair (x y:Packet R):R:=sum fun i=>x i*y i
def diag (M:Mean R):Sector→R | .fundamental=>diagF M | .vector=>sameSite M
def off (M:Mean R):Sector→R | .fundamental=>offF M | .vector=>crossSite M
def metric (M:Mean R) (s:Sector) (i j:Mark):R:=if i=j then diag M s else off M s
def pair (M:Mean R) (s:Sector) (x y:Packet R):R:=sum fun i=>sum fun j=>x i*y j*metric M s i j
def project (x:Packet R):Packet R:=fun _=>fourMean x
def reduced (M:Mean R) (s:Sector) (x y:Packet R):R:=pair M s (project x) (project y)
theorem diag_one (M:Mean R) (s:Sector):diag M s=1:=by cases s;exact same_fund M;exact diagonal M
theorem profile (M:Mean R) (s:Sector):0<off M s ∧ off M s<1:=by
  cases s
  · have m:=diff_fund M;change 0<offF M ∧ offF M<1;constructor <;> grind
  · have m:=different M;change 0<crossSite M ∧ crossSite M<1;constructor <;> grind
theorem decomposed (M:Mean R) (s:Sector) (x y:Packet R):
    pair M s x y=(1-off M s)*pointPair x y+off M s*sum x*sum y:=by
  dsimp [pair,pointPair,sum,metric];rw [diag_one];grind
private theorem inverse_four:4*(4:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
theorem mass (x:Packet R):sum (project x)=sum x:=by
  have d:=inverse_four (R:=R);dsimp [sum,project,fourMean];grind
theorem idempotent (x:Packet R):project (project x)=project x:=by
  funext i;change sum (project x)*(4:R)⁻¹=sum x*(4:R)⁻¹;rw [mass]
theorem orthogonal (M:Mean R) (s:Sector) (x y:Packet R):
    pair M s (project x) y=reduced M s x y:=by
  unfold reduced;rw [decomposed,decomposed,mass,mass]
  dsimp [pointPair,sum,project,fourMean];have d:=inverse_four (R:=R);grind
theorem rank_one (M:Mean R) (s:Sector) (x y:Packet R):
    4*reduced M s x y=(1+3*off M s)*sum x*sum y:=by
  rw [←orthogonal,decomposed,mass];dsimp [pointPair,sum,project,fourMean]
  have q:=inverse_four (R:=R);grind
theorem null_iff (M:Mean R) (s:Sector) (x:Packet R):reduced M s x x=0 ↔ sum x=0:=by
  have e:=rank_one M s x x;have p:0<1+3*off M s:=by have z:=(profile M s).1;grind
  constructor
  · intro zero;apply Classical.byContradiction;intro no
    have i:=Field.mul_inv_cancel no;have t:=Field.mul_inv_cancel (a:=1+3*off M s) (by grind);grind
  · intro zero;rw [zero] at e;grind
theorem difference_loss (M:Mean R) (s:Sector) (x:Packet R):
    pair M s x x-reduced M s x x=(1-off M s)*pointPair (fun i=>x i-project x i) (fun i=>x i-project x i):=by
  have e:=rank_one M s x x;rw [decomposed];have p:=inverse_four (R:=R)
  dsimp [pointPair,sum,project,fourMean] at *;grind
theorem positive_kin (M:Mean R) (s:Sector) (x:Packet R) (nz:∃i,x i≠0):0<pair M s x x:=by
  have n (a:R):0≤a*a:=by have h:=OrderedRing.sq_nonneg (a:=a);grind
  have z (a:R) (d:a≠0):0<a*a:=by
    have p:=n a;have t:=Field.mul_inv_cancel d
    apply Classical.byContradiction;intro neg;have eq:a*a=0:=by grind
    have v:=congrArg (fun b=>b*a⁻¹) eq;grind
  obtain ⟨i,ne⟩:=nz
  have pp:0<pointPair x x:=by
    dsimp [pointPair,sum];cases i <;> grind [z _ ne,n (x .E),n (x .N),n (x .W),n (x .S)]
  obtain ⟨pos,less⟩:=profile M s
  have first:=OrderedRing.mul_pos (show 0<1-off M s by grind) pp
  have second:=OrderedRing.mul_nonneg (show 0≤off M s by grind) (n (sum x))
  rw [decomposed];grind
theorem norms (M:Mean R) (x:Packet R):
    16*reduced M .fundamental x x=7*sum x*sum x ∧
    3*reduced M .vector x x=sum x*sum x:=by
  have a:=rank_one M .fundamental x x;have b:=rank_one M .vector x x
  have c:=diff_fund M;have d:=different M;dsimp only [off] at a b;constructor <;> grind
#print axioms idempotent
#print axioms orthogonal
#print axioms positive_kin
#print axioms null_iff
#print axioms norms
end LQG.Kinematics.PetalOrientation.MixedOrbit.Packets
