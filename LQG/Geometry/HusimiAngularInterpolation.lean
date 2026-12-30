import LQG.Geometry.VolumeEigenChannel
/-! Exact on-circle tomography of a symmetric spin. The field can be C,
not merely R, so complex coherences are not silently omitted. -/
namespace LQG.Geometry.HusimiAngularInterpolation
open Lean.Grind Std
open LQG.Geometry.VolumeEigenChannel (cancelF)
variable {R:Type} [Field R]
def H : List R→R→R | [],_=>0 | p::t,x=>p+x*H t x
def Q : List R→R→List R
 | [],_=>[] | [p],_=>[]
 | _::q::t,a=>H (q::t) a::Q (q::t) a

theorem factor (ps:List R) (a x:R) : H ps x-H ps a=(x-a)*H (Q ps a) x := by
 induction ps with
 | nil=>simp [H,Q];grind
 | cons p t ih=>
   cases t with
   | nil=>simp [H,Q];grind
   | cons q t=>
     change p+x*H (q::t) x-(p+a*H (q::t) a)=
       (x-a)*(H (q::t) a+x*H (Q (q::t) a) x)
     calc _ = (x-a)*H (q::t) a+x*(H (q::t) x-H (q::t) a) := by grind
          _ = _ := by rw [ih];grind

theorem lengthQ (ps:List R) (a:R) : (Q ps a).length=ps.length-1 := by
 induction ps with
 | nil=>rfl
 | cons p t ih=>cases t with
                 | nil=>rfl
                 | cons q t=>simp only [Q,List.length_cons,ih];omega

theorem extract (ps:List R) (a:R) (hv:H ps a=0) (hq:∀c∈Q ps a,c=0) : ∀c∈ps,c=0 := by
 induction ps with
 | nil=>simp
 | cons p t ih=>
   cases t with
   | nil=>simp [H] at hv;intro c hc;rw [List.mem_singleton.mp hc];grind
   | cons q t=>
     have hx:=hq (H (q::t) a) (by simp [Q])
     have ht:=ih hx (fun c hc=>hq c (by rw [Q];exact .tail _ hc))
     change p+a*H (q::t) a=0 at hv;rw [hx] at hv
     intro c hc;rcases List.mem_cons.mp hc with rfl|h;grind;exact ht c h

theorem roots (xs:List R) (ps:List R) (nd:xs.Nodup) (l:ps.length≤xs.length)
    (h:∀x∈xs,H ps x=0) : ∀c∈ps,c=0 := by
 induction xs generalizing ps with
 | nil=>
   change ps.length≤0 at l
   have he:ps=[]:=List.length_eq_zero_iff.mp (by omega)
   simp [he]
 | cons a xs ih=>
   obtain ⟨ha,ht⟩:=List.nodup_cons.mp nd
   have hv:=h a (by simp)
   apply extract ps a hv
   apply ih (Q ps a) ht (by rw [lengthQ];simp at l;omega)
   intro x hx
   have hp:=h x (by simp [hx]);have e:=factor ps a x
   have ne:x-a≠0:=by
     intro eq
     have ex:x=a:=by grind
     exact ha (ex ▸ hx)
   apply cancelF _ _ _ ne;rw [←e,hp,hv];grind

theorem snoc (ps:List R) (c x:R) : H (ps++[c]) x=H ps x+c*x^ps.length := by
 induction ps with
 | nil=>simp [H];grind
 | cons p ps ih=>simp only [List.cons_append,H,List.length_cons,Semiring.pow_succ,ih];grind


def sigma (n:Nat) (f:Nat→R):R:=((List.range n).map f).sum
theorem append_one (L:List R) (z:R):(L++[z]).sum=L.sum+z := by
 induction L with
 | nil=>simp;grind
 | cons p t ih=>simp only [List.cons_append,List.sum_cons,ih];grind
theorem sigma_succ (n:Nat) (f:Nat→R):sigma (n+1) f=sigma n f+f n := by
 simp only [sigma,List.range_succ,List.map_append,List.map_cons,List.map_nil,append_one]
theorem sigma_scale (n:Nat) (a:R) (f:Nat→R):sigma n (fun j=>a*f j)=a*sigma n f := by
 induction n with
 | zero=>simp [sigma];grind
 | succ n ih=>rw [sigma_succ,sigma_succ,ih];grind
theorem sigma_eq (n:Nat) (f g:Nat→R) (h:∀i,i<n→f i=g i):sigma n f=sigma n g := by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [sigma_succ,sigma_succ,ih (fun i hi=>h i (by omega)),h n (by omega)]
theorem indexed (n:Nat) (f:Nat→R) (x:R):
 H ((List.range n).map f) x=sigma n (fun i=>f i*x^i) := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,snoc,ih,
   List.length_map,List.length_range,sigma_succ]
theorem nonzero_pow (x:R) (h:x≠0) (n:Nat):x^n≠0 := by
 induction n with
 | zero=>simp only [Semiring.pow_zero];exact Ne.symm Field.zero_ne_one
 | succ n ih=>rw [Semiring.pow_succ];intro g;apply h;apply cancelF _ _ (x^n) ih;grind

/-- A row of width 2h+1 in the circle-Newton basis: negative modes
Y^(h−j), then positive modes X^(j−h), including the constant. -/
def mode (h j:Nat) (x y:R):R:=if j≤h then y^(h-j) else x^(j-h)
def diagScale (h j:Nat) (t:R):R:=if j≤h then t^(h-j) else 1
def angular (h:Nat) (c:Nat→R) (x y:R):R:=sigma (2*h+1) (fun j=>c j*mode h j x y)
theorem clear_mode (h j:Nat) (x y t:R) (on:x*y=t):
 x^h*mode h j x y=diagScale h j t*x^j := by
 by_cases l:j≤h
 · simp only [mode,diagScale,ite_eq_left l]
   have e:x^h=x^(h-j)*x^j:=by rw [←Semiring.pow_add,show h-j+j=h by omega]
   rw [e,←on,CommSemiring.mul_pow];grind
 · simp only [mode,diagScale,ite_eq_right l,Semiring.one_mul,←Semiring.pow_add]
   rw [show h+(j-h)=j by omega]
theorem clear_row (h:Nat) (c:Nat→R) (x y t:R) (on:x*y=t):
 x^h*angular h c x y=H ((List.range (2*h+1)).map (fun j=>c j*diagScale h j t)) x := by
 unfold angular;rw [←sigma_scale,indexed]
 apply sigma_eq;intro j hj
 calc _=c j*(x^h*mode h j x y):=by grind
      _=_:=by rw [clear_mode h j x y t on];grind

/-- From 2h+1 distinct physical points on one nonzero-radius circle,
a zero angular row has ALL coefficients zero, not only even moments. -/
theorem ring_unique (h:Nat) (c:Nat→R) (t:R) (ht:t≠0)
 (pairs:List (R×R)) (nd:(pairs.map Prod.fst).Nodup) (size:2*h+1≤pairs.length)
 (on:∀p∈pairs,p.1*p.2=t) (van:∀p∈pairs,angular h c p.1 p.2=0):
 ∀j,j≤2*h→c j=0 := by
 let p:=(List.range (2*h+1)).map (fun j=>c j*diagScale h j t)
 have z:=roots (pairs.map Prod.fst) p nd (by simp [p];omega) (by
   intro x hx;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
   have e:=clear_row h c p.1 p.2 t (on p hp)
   rw [van p hp] at e;change _=0;grind)
 intro j hj
 have mem:c j*diagScale h j t∈p:=List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
 have eq:=z _ mem
 have s:diagScale h j t≠0:=by unfold diagScale;split;exact nonzero_pow t ht _;exact Ne.symm Field.zero_ne_one
 apply cancelF _ _ (diagScale h j t) s;grind
#print axioms ring_unique
end LQG.Geometry.HusimiAngularInterpolation
