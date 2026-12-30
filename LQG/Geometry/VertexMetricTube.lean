import LQG.Geometry.SimplexMetricSpectrum
namespace LQG.Geometry.VertexMetricTube
open LQG.Geometry.SimplexMetricSpectrum
abbrev V := Int × Int × Int
abbrev W := V × V
def add (a b:V):V := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def sm (x:Int)(a:V):V := (x*a.1,x*a.2.1,x*a.2.2)
def dot (a b:V):Int := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def cr (a b:V):V := (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)
def nv : Nat → V | 1=>(1,1,1) | 2=>(1,-1,-1) | 3=>(-1,1,-1) | _=>(-1,-1,1)
def f (e:E):W := if e.1==0 then (sm 4 (nv e.2),default) else (add (nv e.1) (sm (-1) (nv e.2)), cr (nv e.1) (nv e.2))
def ip (a b:W):Int×Int := (dot a.1 b.1+5*dot a.2 b.2,dot a.1 b.2+dot a.2 b.1)
def dx : E → W | (0,1)=>((8,-4,-4),default) | (0,2)=>((8,4,4),default) | (0,3)=>((-8,-4,4),default) | (0,4)=>((-8,4,-4),default) | (1,2)=>((0,-5,-5),(0,1,-1)) | (1,3)=>((4,0,1),(2,0,1)) | (1,4)=>((4,1,0),(-2,-1,0)) | (2,3)=>((4,-1,0),(-2,1,0)) | (2,4)=>((4,0,-1),(2,0,-1)) | _=>((0,-5,5),(0,1,1))
def inc (v:Nat)(e:E):Int := if e.1==v then 1 else if e.2==v then -1 else 0
def divg (u:E→W)(v:Nat):W := edges.foldl (fun z e => (add z.1 (sm (inc v e) (u e).1),add z.2 (sm (inc v e) (u e).2))) default
def pair (v:Nat)(a b:E):Int×Int := let A:=ip (dx a) (f b); let B:=ip (f a) (dx b); let s:=inc v a*inc v b; (s*(A.1+B.1),s*(A.2+B.2))
def readv (v:Nat):List (Int×Int) := match edges.filter (fun e=>inc v e != 0) with | [a,b,c,d]=>[pair v a b,pair v a c,pair v a d] | _=>[]
theorem admissible : edges.all (fun e=>ip (f e) (f e)==(48,0) && ip (f e) (dx e)==(0,0))=true ∧ (List.range 5).all (fun v=>divg f v==(default:W) && divg dx v==(default:W))=true := by decide +kernel
theorem tangent : (List.range 5).flatMap readv=[(128,0),(-64,0),(-64,0),(56,0),(-28,12),(-28,-12),(56,0),(-28,-12),(-28,12),(-28,12),(-28,-12),(56,0),(-28,-12),(-28,12),(56,0)] := by decide +kernel
#print axioms tangent
end LQG.Geometry.VertexMetricTube
