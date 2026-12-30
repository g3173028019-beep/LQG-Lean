import LQG.Kinematics.CurvedTransport
/-! Unique geometric carrier coordinates without redundant flags. In
this atlas X-tracks are *all* global analytic x-graphs, including affine
ones; the remaining spatial straight lines are y-graphs in x=constant
planes or z-lines at fixed x,y. This description remains closed under
arbitrary analytic transverse shears, including when a curved line
becomes straight. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas
open PL Set
set_option backward.isDefEq.respectTransparency false
@[ext] structure XGraph where
  y:ℝ→ℝ
  z:ℝ→ℝ
  ya:AnalyticOnNhd ℝ y univ
  za:AnalyticOnNhd ℝ z univ
def XGraph.ofCurve (c:AnalyticCurve):XGraph:=⟨c.y,c.z,c.yAnalytic,c.zAnalytic⟩
def XGraph.Linear (c:XGraph):Prop:=∃m b k d:ℝ,c.y=evalFn (affine m b) ∧ c.z=evalFn (affine k d)
def XGraph.asCurve (c:XGraph) (h:¬c.Linear):AnalyticCurve:=⟨c.y,c.z,c.ya,c.za,h⟩
def XGraph.aff (m b k d:ℝ):XGraph:=⟨_,_,AnalyticOnNhd.eval_polynomial (affine m b),AnalyticOnNhd.eval_polynomial (affine k d)⟩
theorem XGraph.aff_linear (m b k d:ℝ):(XGraph.aff m b k d).Linear:=⟨m,b,k,d,rfl,rfl⟩
inductive Track
  | X (c:XGraph)
  | Y (x m b:ℝ)
  | Z (x y:ℝ)
def point:Track→ℝ→Point
  | .X c,t=>![t,c.y t,c.z t]
  | .Y x m b,t=>![x,t,m*t+b]
  | .Z x y,t=>![x,y,t]
def coord:Track→Point→ℝ
  | .X _,p=>p 0
  | .Y ..,p=>p 1
  | .Z ..,p=>p 2
@[simp] theorem coord_point (j:Track) (t:ℝ):coord j (point j t)=t:=by cases j <;> rfl
theorem point_inj (j:Track):Function.Injective (point j):=fun s t h=>by simpa only [coord_point] using congrArg (coord j) h
def support (j:Track):Set Point:=range (point j)
theorem support_injective:Function.Injective support:=by
  intro j k h
  have forward (t:ℝ):∃s,point k s=point j t:=h.le (mem_range_self t:point j t∈support j)
  have back (t:ℝ):∃s,point j s=point k t:=h.ge (mem_range_self t:point k t∈support k)
  have nox {c:XGraph} {K:Track} {x:ℝ} (a:∀t,point K t 0=x) (b:∀t,∃s,point K s=point (.X c) t):False:=by
    obtain ⟨s,e⟩:=b (x+1);have q:=congrFun e 0;change point K s 0=x+1 at q;rw [a] at q;linarith
  have noy {x m b a d:ℝ} (e:∀t,∃s,point (.Z a d) s=point (.Y x m b) t):False:=by
    obtain ⟨s,q⟩:=e (d+1);have f:=congrFun q 1;change d=d+1 at f;linarith
  cases j with
  | X c=>cases k with
    | X d=>
      have eq (t:ℝ):point (.X d) t=point (.X c) t:=by obtain ⟨s,e⟩:=forward t;have e':s=t:=congrFun e 0;exact e' ▸ e
      exact congrArg Track.X (XGraph.ext (funext (fun t=>(congrFun (eq t) 1).symm)) (funext (fun t=>(congrFun (eq t) 2).symm)))
    | Y x m d=>exact False.elim (nox (x:=x) (fun _=>rfl) forward)
    | Z x y=>exact False.elim (nox (x:=x) (fun _=>rfl) forward)
  | Y x m b=>cases k with
    | X c=>exact False.elim (nox (x:=x) (fun _=>rfl) back)
    | Z a d=>exact False.elim (noy forward)
    | Y a n d=>
      have eq (t:ℝ):point (.Y a n d) t=point (.Y x m b) t:=by obtain ⟨s,e⟩:=forward t;have e':s=t:=congrFun e 1;exact e' ▸ e
      have xeq:a=x:=congrFun (eq 0) 0;have beq:=congrFun (eq 0) 2;have meq:=congrFun (eq 1) 2
      change n*0+d=m*0+b at beq;change n*1+d=m*1+b at meq
      have deq:d=b:=by linarith
      have neq:n=m:=by linarith
      rw [xeq,deq,neq]
  | Z x y=>cases k with
    | X c=>exact False.elim (nox (x:=x) (fun _=>rfl) back)
    | Y a n d=>exact False.elim (noy back)
    | Z a b=>
      obtain ⟨s,e⟩:=forward 0;have xa:a=x:=congrFun e 0;have by':b=y:=congrFun e 1;rw [xa,by']
#print axioms support_injective
end LQG.Kinematics.Graph.Curved.Atlas
