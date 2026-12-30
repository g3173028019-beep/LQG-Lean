import LQG.Kinematics.TrefoilHaarFiberMoments
/-! Average products of the actual mixed Wilson readings, not products
of their marginal distributions. Different sites share the same two
loop conjugacy classes. Conditional on those classes, the relative
orientations at all marked sites can be sampled independently. Their
connected conditional fluctuations average down, but the random class
mean does not. Exact polynomial Haar calculation valid for every bank
size. The matrix/finite-graph Haar transport is isolated separately. -/
namespace LQG.Kinematics.PetalOrientation.MixedOrbit
open Lean.Grind Tetra
open LQG.Kinematics.Trefoil.Fiber (Mean)
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def tr2 (x:Spin R):R:=x.val.tr*x.val.tr
def basis (e:Sign):Spin R:=⟨signQ e,sign_unit _⟩
def diag (e:Sign):Spin R→R:=probe (basis e) (basis e)
theorem diag_identity (x:Spin R):
    2*tr2 x=2-diag .i x-diag .j x-diag .k x:=by
  have one:=x.property
  dsimp only [Q.norm,V.dot] at one
  dsimp [tr2,diag,probe,basis,signQ,Q.move,Q.prod,Q.bar,Q.tr,V.ex,V.ey,V.ez,V.dot,V.neg,V.scale,V.plus,V.cross]
  grind
private theorem htwo:2*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
private theorem three_zero (M:Mean R) (e:Sign) (pure:e≠.id):M.I (diag (R:=R) e)=0:=by
  have f:=M.expectation (2:R)⁻¹ htwo (basis (R:=R) e) (basis e)
  change 12*M.I (diag e)=_ at f
  cases e <;> dsimp [midpoint,basis,signQ] at f <;> grind
theorem poly_trace:Poly (tr2 (R:=R)):=by
  let S:=fun x:Spin R=>diag .i x+diag .j x+diag .k x
  have p:Poly S:=((Poly.observe _ _).add (Poly.observe _ _)).add (Poly.observe _ _)
  have eq:tr2=(fun x:Spin R=>1+(-(2:R)⁻¹)*S x):=by
    funext x;have a:=diag_identity x;have b:=htwo (R:=R);dsimp only [S];grind
  rw [eq];exact (Poly.constant 1).add ((Poly.constant _).mul p)
theorem fundamental_square (M:Mean R):M.I tr2=1:=by
  let S:=fun x:Spin R=>diag .i x+diag .j x+diag .k x
  have p:Poly S:=((Poly.observe _ _).add (Poly.observe _ _)).add (Poly.observe _ _)
  have q (e:Sign):Poly (diag (R:=R) e):=Poly.observe _ _
  have s:M.I S=0:=by
    unfold S
    rw [M.plus ((q .i).add (q .j)) (q .k),M.plus (q .i) (q .j)]
    change M.I (diag .i)+M.I (diag .j)+M.I (diag .k)=0
    rw [three_zero _ _ (by decide),three_zero _ _ (by decide),three_zero _ _ (by decide)];grind
  have eq:tr2=(fun x:Spin R=>1+(-(2:R)⁻¹)*S x):=by
    funext x;have a:=diag_identity x;have b:=htwo (R:=R);dsimp only [S];grind
  rw [eq,M.plus (Poly.constant 1) ((Poly.constant _).mul p),M.norm,M.scale _ p,s];grind

/-- n further independently based relative frames. Do not copy the
coarse loops n times. The terminal test is quadratic, hence each one-
variable functional is evaluated only on polynomial cylinders. -/
def addSites (M:Mean R) (k m:Spin R) : Nat→R→(R→R)→R
  | 0,z,f=>f z
  | n+1,z,f=>M.I (fun x=>addSites M k m n (z+probe k m x) f)
def variance (k m:Spin R):R:=(4-tr2 k)*(4-tr2 m)*(12:R)⁻¹
theorem shifted (M:Mean R) (k m:Spin R) (z b:R):
    M.I (fun x=>(z+probe k m x)*(z+probe k m x)+b)=
      (z+midpoint k m)*(z+midpoint k m)+variance k m+b:=by
  let d:=midpoint k m
  let p:=probe k m
  have toOrd:Poly p:=Poly.observe k m
  have cen:Poly (squared k m):=(toOrd.sub (Poly.constant _)).mul (toOrd.sub (Poly.constant _))
  have eq:(fun x=>(z+p x)*(z+p x)+b)=(fun x=>squared k m x+(2*z+2*d)*p x+(z*z+b-d*d)):=by
    funext x;unfold squared;dsimp only [p,d];grind
  change M.I (fun x=>(z+p x)*(z+p x)+b)=_
  rw [eq,M.plus (cen.add ((Poly.constant _).mul toOrd)) (Poly.constant _),M.plus cen ((Poly.constant _).mul toOrd),
    M.scale _ toOrd,M.norm]
  have mean:=M.expectation (2:R)⁻¹ htwo k m
  have spr:=M.conditional_spread (2:R)⁻¹ htwo k m
  have inv:=Field.mul_inv_cancel (a:=(12:R)) (by grind)
  unfold variance tr2;dsimp only [p,d];grind
def size:Nat→R | 0=>0 | n+1=>size n+1
theorem add_square (M:Mean R) (k m:Spin R) (n:Nat) (z:R):
    addSites M k m n z (fun s=>s*s)=(z+(size n:R)*midpoint k m)*(z+(size n:R)*midpoint k m)+(size n:R)*variance k m:=by
  induction n generalizing z with
  | zero=>change z*z=(z+0*midpoint k m)*(z+0*midpoint k m)+0*variance k m;grind
  | succ n ih=>
    let a:=(size n:R)*midpoint k m
    let b:=(size n:R)*variance k m
    have step:(fun x:Spin R=>addSites M k m n (z+probe k m x) (fun s=>s*s))=
        (fun x=>(z+a+probe k m x)*(z+a+probe k m x)+b):=by
      funext x;rw [ih];unfold a b;grind
    change M.I _=_;rw [step,shifted];simp only [size];dsimp [a,b];grind
#print axioms fundamental_square
#print axioms add_square
end LQG.Kinematics.PetalOrientation.MixedOrbit
