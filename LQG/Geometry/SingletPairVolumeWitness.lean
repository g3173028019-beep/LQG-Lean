import LQG.Geometry.CubicHalfTangentResolution
/-! Append a physical half-spin singlet along two different old tetrahedral rays. Full magnetic measurement, not a graph inclusion with trivial labels. -/
namespace LQG.Geometry.SingletPairVolumeWitness
open LQG.Geometry.CubicHalfGauss LQG.Geometry.CubicHalfVolume
open LQG.Geometry.CubicHalfTangentResolution (V3 det3 sign tris)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
def ray : Nat → V3
 | 0|1 => (1,0,0)
 | 2|3 => (0,1,0)
 | 4 => (0,0,1)
 | _ => (-1,-1,-1)
def ws : List Int := [0,0,0,0,0,1,-1,1,-1,1,0,1,-1,1,-1,1,0,0,-1,-1]
theorem directions : tris.map (fun (i,j,k)=>sign (det3 (ray i) (ray j) (ray k)))=ws:=by decide
def old (v:Nat→Int) (p:Nat) : Int := alternating v 0 2 4 p - alternating v 0 2 5 p + alternating v 0 4 5 p - alternating v 2 4 5 p
def enlarged (v:Nat→Int) (p:Nat) : Int := ((tris.zip ws).map (fun ((i,j,k),w)=>w*alternating v i j k p)).sum
def src (a p:Nat):Int:=eps p 1 3 * (if a=0 then eps p 0 2*eps p 4 5 else eps p 0 4*eps p 2 5+eps p 0 5*eps p 2 4)
def finalCol (a p:Nat):Int:=if a=3 then 16*channel 4 p else if a=4 then -32*channel 3 p else 0
def oldCol (a p:Nat):Int:=if a=0 then 8*src 1 p else -24*src 0 p
theorem magnetic : (List.range 5).all (fun a=>(List.range 64).all (fun p=>enlarged (channel a) p==finalCol a p))=true ∧ (List.range 2).all (fun a=>(List.range 64).all (fun p=>old (src a) p==oldCol a p))=true := by decide
def inner (v w:Nat→Int):Int:=sumI (List.range 64) (fun p=>v p*w p)
def compress48 (a b:Nat):Int:=2*inner (src a) (channel 3)*inner (channel 3) (src b)+inner (src a) (channel 4)*inner (channel 4) (src b)
theorem induced : inner (src 0) (src 0)=8 ∧ inner (src 1) (src 1)=24 ∧ inner (src 0) (src 1)=0 ∧ compress48 0 0=288 ∧ compress48 1 1=576 ∧ compress48 0 1=0 ∧ 8*(3:Int)^4<3*4^4 := by decide
#print axioms magnetic
#print axioms induced
end LQG.Geometry.SingletPairVolumeWitness
