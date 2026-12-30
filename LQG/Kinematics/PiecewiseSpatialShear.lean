import LQG.Kinematics.PinnedCarrierHilbert
import LQG.Kinematics.AnalyticFiberShears
/-! An actual ambient family sending some whole analytic carriers to
two analytic arcs, with a seam at x=0. The two pieces match in position
and first derivative. Positive transverse factors preserve orientation. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Seam
open PL Set
set_option backward.isDefEq.respectTransparency false
def amp (a x:ℝ):ℝ:=Real.exp (a*(max x 0)^2)
theorem pos (a x:ℝ):0<amp a x:=Real.exp_pos _
theorem a_zero (x:ℝ):amp 0 x=1:=by simp [amp]
theorem a_add (a b x:ℝ):amp (a+b) x=amp a x*amp b x:=by rw [amp,add_mul,Real.exp_add];rfl
theorem a_inv (a x:ℝ):amp (-a) x*amp a x=1:=by rw [←a_add,neg_add_cancel,a_zero]
theorem negative (a:ℝ) {x:ℝ} (hx:x≤0):amp a x=1:=by simp [amp,max_eq_right hx]
theorem positive (a:ℝ) {x:ℝ} (hx:0≤x):amp a x=Real.exp (a*x^2):=by rw [amp,max_eq_left hx]
def spatial (a:ℝ) (p:Point):Point:=![p 0,amp a (p 0)*p 1,p 2]
theorem spatial_add (a b:ℝ) (p:Point):spatial a (spatial b p)=spatial (a+b) p:=by
  funext i;fin_cases i <;> simp [spatial,a_add,mul_assoc]
theorem spatial_zero (p:Point):spatial 0 p=p:=by funext i;fin_cases i <;> simp [spatial,a_zero]
theorem spatial_cont (a:ℝ):Continuous (spatial a):=by
  apply continuous_pi;intro i;fin_cases i <;> simp [spatial,amp] <;> fun_prop
def homeo (a:ℝ):Point≃ₜPoint where
  toFun:=spatial a
  invFun:=spatial (-a)
  left_inv p:=by rw [spatial_add,neg_add_cancel,spatial_zero]
  right_inv p:=by rw [spatial_add,add_neg_cancel,spatial_zero]
  continuous_toFun:=spatial_cont a
  continuous_invFun:=spatial_cont (-a)
def xp (a:ℝ) (f:XGraph):XGraph where
  y t:=Real.exp (a*t^2)*f.y t
  z:=f.z
  ya:=by intro t ht;apply AnalyticAt.mul _ (f.ya t ht);fun_prop
  za:=f.za
theorem xp_zero (c:XGraph):xp 0 c=c:=by apply XGraph.ext <;> funext t <;> simp [xp]
theorem xp_add (a b:ℝ) (c:XGraph):xp a (xp b c)=xp (a+b) c:=by
  apply XGraph.ext <;> funext t <;> simp [xp,add_mul,Real.exp_add,mul_assoc]
def carrier (a:ℝ):Track→ℝ→Track
  | .X c,t=>if 0<t then .X (xp a c) else .X c
  | .Y x m b,_=>.Y x (amp (-a) x*m) b
  | .Z x y,_=>.Z x (amp a x*y)
def time (a:ℝ):Track→ℝ→ℝ
  | .X _,t=>t
  | .Y x _ _,t=>amp a x*t
  | .Z ..,t=>t
theorem real_image (a:ℝ) (c:Track) (t:ℝ):point (carrier a c t) (time a c t)=spatial a (point c t):=by
  cases c with
  | X c=>
    by_cases h:0<t
    · funext i;fin_cases i <;> simp [carrier,time,h,point,spatial,xp,positive a h.le]
    · funext i;fin_cases i <;> simp [carrier,time,h,point,spatial,negative a (le_of_not_gt h)]
  | Y x m b=>
    funext i;fin_cases i <;> simp [carrier,time,point,spatial]
    calc amp (-a) x * m * (amp a x*t)=(amp (-a) x*amp a x)*(m*t):=by ring
         _=_:=by rw [a_inv,one_mul]
  | Z x y=>funext i;fin_cases i <;> simp [carrier,time,point,spatial]
def raw (a:ℝ) (i:Inc):Inc:=(carrier a i.1 i.2,time a i.1 i.2)
theorem raw_zero (i:Inc):raw 0 i=i:=by
  rcases i with ⟨c,t⟩;cases c <;> simp [raw,carrier,time,xp_zero,a_zero]
theorem raw_add (a b:ℝ) (i:Inc):raw a (raw b i)=raw (a+b) i:=by
  rcases i with ⟨c,t⟩;cases c with
  | X c=>by_cases h:0<t <;> simp [raw,carrier,time,h,xp_add]
  | Y x m d=>simp [raw,carrier,time,a_add,neg_add_rev,mul_assoc];ring
  | Z x y=>simp [raw,carrier,time,a_add,mul_assoc]
theorem time_nonzero (a:ℝ) (c:Track) (t:Pin.Nonzero):time a c t≠0:=by
  cases c with | X _=>exact t.property | Y x _ _=>exact mul_ne_zero (pos a x).ne' t.property | Z _ _=>exact t.property
def shift (a:ℝ) (i:Pin.Flag):Pin.Flag:=(carrier a i.1 i.2,⟨time a i.1 i.2,time_nonzero a i.1 i.2⟩)
theorem shift_add (a b:ℝ) (i:Pin.Flag):shift a (shift b i)=shift (a+b) i:=by
  have h:=raw_add a b (i.1,i.2.val)
  exact Prod.ext (congrArg (fun u:Inc=>u.1) h) (Subtype.ext (congrArg (fun u:Inc=>u.2) h))
theorem shift_zero (i:Pin.Flag):shift 0 i=i:=by
  have h:=raw_zero (i.1,i.2.val);exact Prod.ext (congrArg (fun u:Inc=>u.1) h) (Subtype.ext (congrArg (fun u:Inc=>u.2) h))
def perm (a:ℝ):Pin.Flag≃Pin.Flag where
  toFun:=shift a
  invFun:=shift (-a)
  left_inv i:=by rw [shift_add,neg_add_cancel,shift_zero]
  right_inv i:=by rw [shift_add,add_neg_cancel,shift_zero]
#print axioms homeo
#print axioms real_image
#print axioms perm
end LQG.Kinematics.Graph.Curved.Atlas.Seam

