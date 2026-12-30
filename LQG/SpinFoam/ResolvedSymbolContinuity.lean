import LQG.SpinFoam.ResolvedAngularSymbol

/-! Continuity of the compactified CP¹ first symbol in both possibly
singular endpoint matrices, radial lengths and all five spinors. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix
noncomputable section
variable {E:Type*}[TopologicalSpace E]
@[fun_prop] theorem cHerm{a b:E→Spinor}(ha:Continuous a)(hb:Continuous b):Continuous (fun x=>herm (a x) (b x)):=by unfold herm;fun_prop
@[fun_prop] theorem cArea{a b:E→Spinor}(ha:Continuous a)(hb:Continuous b):Continuous (fun x=>areaDet (a x) (b x)):=by unfold areaDet;fun_prop
@[fun_prop] theorem cAnti{a:E→Spinor}(ha:Continuous a):Continuous (fun x=>antipode (a x)):=by unfold antipode;fun_prop
@[fun_prop] theorem cScale{a:E→Spinor}{s:E→ℂ}(hs:Continuous s)(ha:Continuous a):Continuous (fun x=>scale (s x) (a x)):=by unfold scale;fun_prop
@[fun_prop] theorem cSq{a:E→Spinor}(ha:Continuous a):Continuous (fun x=>sizeSq (a x)):=by unfold sizeSq;fun_prop
@[fun_prop] theorem cPull{m:E→Mat2}{a:E→Spinor}(hm:Continuous m)(ha:Continuous a):Continuous (fun x=>pull (m x) (a x)):=by unfold pull;fun_prop
@[fun_prop] theorem cAct{m:E→Mat2}{a:E→Spinor}(hm:Continuous m)(ha:Continuous a):Continuous (fun x=>act (m x) (a x)):=by unfold act;fun_prop
@[fun_prop] theorem cClear(n:ℕ)(p:ℝ){s t:E→ℝ}{v w l r h k:E→ℂ}(cs:Continuous s)(ct:Continuous t)(cv:Continuous v)(cw:Continuous w)(cl:Continuous l)(cr:Continuous r)(ch:Continuous h)(ck:Continuous k):
    Continuous (fun x=>cleared n p (s x) (t x) (v x) (w x) (l x) (r x) (h x) (k x)) :=by
  have S:=Complex.continuous_ofReal.comp cs
  have T:=Complex.continuous_ofReal.comp ct
  have Vv:=Complex.continuous_ofReal.comp (Complex.continuous_re.comp cv)
  have Ww:=Complex.continuous_ofReal.comp (Complex.continuous_re.comp cw)
  exact (continuous_const.mul ((((T.mul cl).mul ck).add ((S.mul ch).mul cr)).sub ((ch.mul ck).mul ((T.mul Vv).add (S.mul Ww))))).add
    ((((continuous_const.mul ch).mul ck).mul continuous_const).mul ((S.mul Ww).sub (T.mul Vv)))
@[fun_prop] theorem cSymbol(n:ℕ)(p:ℝ){s t:E→ℝ}{M N:E→Mat2}{a b ξ χ w:E→Spinor}(cs:Continuous s)(ct:Continuous t)(cm:Continuous M)(cn:Continuous N)(ca:Continuous a)(cb:Continuous b)(cx:Continuous ξ)(cy:Continuous χ)(cw:Continuous w):
    Continuous (fun v=>symbol n p (s v) (t v) (M v) (N v) (a v) (b v) (ξ v) (χ v) (w v)):=by
  exact cClear n p cs ct (cHerm ca (cPull cm cw)) (cHerm cb (cPull cn cw)) (cHerm (cPull cm cw) cx) (cHerm cy (cPull cn cw)) (cHerm ca cx) (cHerm cy cb)
#print axioms cSymbol
end
end LQG.SpinFoam.AngularTriangle.Projective
