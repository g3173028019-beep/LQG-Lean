import LQG.Kinematics.ALTrueTTBarberoCovariance
/-! Four actual planar area first variations suffice for both propagating
TT modes in every direction.  Their common traceless null tensor is
invertible, not a gravitational-wave polarization.  The time-window
Gram determinant is computed for the physical oscillator. -/
namespace LQG.Kinematics.TTAreaWindow
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]
@[ext] structure Traceless (R:Type) where
  a:R -- 11
  b:R -- 22 (33 is -a-b)
  d:R -- 12
  e:R -- 13
  f:R -- 23
def Traceless.apply (h:Traceless R)(v:V R):V R:=
  ⟨h.a*v.x+h.d*v.y+h.e*v.z,
   h.d*v.x+h.b*v.y+h.f*v.z,
   h.e*v.x+h.f*v.y-(h.a+h.b)*v.z⟩
def quad (h:Traceless R)(v:V R):R:=v.dot (h.apply v)
def p₁:V R:=⟨1,0,0⟩
def p₂:V R:=⟨0,1,0⟩
def p₃:V R:=⟨1,1,1⟩
def p₄:V R:=⟨1,2,-1⟩
theorem four_surface_forms (h:Traceless R):
  quad h p₁=h.a ∧ quad h p₂=h.b ∧
  quad h p₃=2*(h.d+h.e+h.f) ∧
  quad h p₄=3*h.b+2*(2*h.d-h.e-2*h.f):=by
  dsimp [quad,Traceless.apply,V.dot,p₁,p₂,p₃,p₄];grind
def dark (t:R):Traceless R:=⟨0,0,t,-4*t,3*t⟩
theorem cancel_unit (n q x:R)(hn:n*q=1)(h:n*x=0):x=0:=by
  calc x=(n*q)*x:=by rw [hn];grind
       _=q*(n*x):=by grind
       _=0:=by rw [h];grind
theorem null_shape (h:Traceless R)(inv:R)(hinv:2*inv=1)
  (h₁:quad h p₁=0)(h₂:quad h p₂=0)
  (h₃:quad h p₃=0)(h₄:quad h p₄=0):h=dark h.d:=by
  have ⟨_,_,_,_⟩:=four_surface_forms h
  have htwo:h.d+h.e+h.f=0:=cancel_unit 2 inv _ hinv (by grind)
  have htwob:2*h.d-h.e-2*h.f=0:=cancel_unit 2 inv _ hinv (by grind)
  apply Traceless.ext <;> dsimp [dark] <;> grind
def det (h:Traceless R):R:=
  -(h.a+h.b)*h.a*h.b+2*h.d*h.e*h.f-h.a*h.f^2-h.b*h.e^2+(h.a+h.b)*h.d^2
theorem dark_det (t:R):det (dark t)= -24*t^3:=by dsimp [det,dark];grind
/-- The adjugate of the only invisible traceless shape. -/
def adj (v:V R):V R :=
  ⟨-9*v.x-12*v.y+3*v.z,-12*v.x-16*v.y-4*v.z,3*v.x-4*v.y-v.z⟩
theorem dark_adjugate (k:V R)(t:R):
  adj ((dark t).apply k)=V.scale (-24*t) k:=by
  cases k;dsimp [adj,dark,Traceless.apply,V.scale];congr 1 <;> grind
theorem no_invisible_TT (h:Traceless R)(k:V R)(hunit:k.dot k=1)
  (inv:R)(hinv:24*inv=1)
  (h₁:quad h p₁=0)(h₂:quad h p₂=0)(h₃:quad h p₃=0)(h₄:quad h p₄=0)
  (trans:h.apply k=V.zero):h=dark 0:=by
  have h₂i:2*(12*inv)=1:=by grind
  have hd:=null_shape h _ h₂i h₁ h₂ h₃ h₄
  have ht:(dark h.d).apply k=V.zero:=by rw [←hd];exact trans
  have hv:=dark_adjugate k h.d
  rw [ht] at hv
  have hz:(adj (V.zero : V R)).dot k=0:=by dsimp [adj,V.dot,V.zero];grind
  rw [hv,V.dot_scale,hunit] at hz
  have hzero:h.d=0:=cancel_unit 24 inv _ hinv (by grind)
  exact hd.trans (congrArg dark hzero)
/-- One surface row at time 0, another at a nonresonant time.
X=√ωq and P=p/√ω are the actual normalized TT quadratures. -/
def shot (X P c s:R):R:=c*X+s*P
theorem two_time_inverse (X P c s r:R)(hs:s*r=1):
  r*(shot X P c s-c*X)=P:=by dsimp [shot];grind
/-- Difference of diagonal terms and twice the off-diagonal of the
continuous-time observation Gram, both scaled by ω. -/
theorem window_discriminant (c s:R)(circle:c^2+s^2=1):
  (s*c)^2+(s^2)^2=s^2:=by grind
theorem window_det (a b d T w c s:R)
  (trace:a+d=T)(dif:w*(a-d)=s*c)(off:2*w*b=s^2)(circle:c^2+s^2=1):
  4*w^2*(a*d-b^2)=(w*T)^2-s^2:=by
  have hdisc:(w*(a-d))^2+(2*w*b)^2=s^2:=by
    rw [dif,off];exact window_discriminant c s circle
  grind
#print axioms no_invisible_TT
#print axioms two_time_inverse
#print axioms window_det
end LQG.Kinematics.TTAreaWindow
