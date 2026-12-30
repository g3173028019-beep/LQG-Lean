import Lean

/-! Exact full 6-component material spatial Einstein symbol at a unit
wave covector in the first proper orthonormal direction. Unlike a TT
ansatz, the material trace and longitudinal modes are retained. -/
namespace LQG.Geometry.HLLActualMaterialNullSpinTwoSymbol

structure Sym where
  xx : Int
  yy : Int
  zz : Int
  xy : Int
  xz : Int
  yz : Int
  deriving DecidableEq

def scale (a : Int) (v : Sym) : Sym :=
  ⟨a*v.xx,a*v.yy,a*v.zz,a*v.xy,a*v.xz,a*v.yz⟩
def plus (u v : Sym) : Sym :=
  ⟨u.xx+v.xx,u.yy+v.yy,u.zz+v.zz,u.xy+v.xy,u.xz+v.xz,u.yz+v.yz⟩

def symbol (v : Sym) : Sym :=
  ⟨-(v.yy+v.zz),v.zz-v.yy,v.yy-v.zz,0,0,-2*v.yz⟩

def tt2 (v : Sym) : Sym := ⟨0,v.yy-v.zz,v.zz-v.yy,0,0,2*v.yz⟩

def tr (v : Sym) := v.xx+v.yy+v.zz
def eye (t : Int) : Sym := ⟨t,t,t,0,0,0⟩

/-- The full linear Ricci symbol, multiplied by 2/|ξ|², keeping both
longitudinal divergence terms and the trace Hessian, for ξ parallel x. -/
def ric2 (v : Sym) : Sym := ⟨v.xx-v.xx-v.xx+tr v, v.yy, v.zz,
  v.xy-v.xy,v.xz-v.xz,v.yz⟩

/-- Clear 4/|ξ|² in δG_ij=0 with unknown acceleration a=2ḧ/|ξ|².
This contains the temporal Einstein-trace reversal and the spatial one. -/
def spatialEinstein (v a : Sym) : Sym :=
  plus (plus a (eye (-(tr a)))) (plus (scale 2 (ric2 v)) (eye (-(tr (ric2 v)))))

theorem derivedFromAllSixEinsteinEquations (v a : Sym) :
    spatialEinstein v a=⟨0,0,0,0,0,0⟩ ↔ a=symbol v := by
  cases v; cases a; simp [spatialEinstein,plus,eye,scale,tr,ric2,symbol]; omega


/-- `symbol` is twice the signed principal time-acceleration divided by
|ξ|², including the +q_ij δR/2 term from all spatial Einstein equations. -/
theorem trueSpinTwo (v : Sym) : symbol v=scale (-2) v ↔
    v.xx=0 ∧ v.yy+v.zz=0 ∧ v.xy=0 ∧ v.xz=0 := by
  cases v; simp [symbol,scale]; omega

theorem symbolSquare (v : Sym) : symbol (symbol v)=scale 2 (tt2 v) := by
  cases v; simp [symbol,tt2,scale]; omega

theorem symbolPolynomial (v : Sym) : symbol (symbol (symbol v))=scale (-2) (symbol (symbol v)) := by
  cases v; simp [symbol,scale]; omega

/-- At the physical wave root the nilpotent material block is invertible
after separation, even though zero itself has a nontrivial Jordan block. -/
theorem complementaryInverse (v : Sym) (h : tt2 v=⟨0,0,0,0,0,0⟩) :
    let w := plus (scale 2 v) (scale (-1) (symbol v))
    plus (symbol w) (scale 2 w) = scale 4 v := by
  cases v; simp [tt2] at h; simp [symbol,plus,scale]; omega

/-- The nonradiative trace can feed an x-longitudinal metric component;
setting all zero-speed variables equal to zero at the outset would miss it. -/
theorem realMaterialJordan :
    symbol ⟨0,1,1,0,0,0⟩=⟨-2,0,0,0,0,0⟩ ∧ symbol ⟨-2,0,0,0,0,0⟩=⟨0,0,0,0,0,0⟩ := by decide

end LQG.Geometry.HLLActualMaterialNullSpinTwoSymbol
