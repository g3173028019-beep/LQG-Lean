import Std
/-! The real-field algebraic core of the continuum obstruction.  Three
actual exchange derivatives suffice to force an explicit pure time
vector in a necessary spacelike daughter plane. No enumeration of
rational placements and no assumption of distinct barycentric roots. -/
namespace LQG.Continuum.StellarCausalStationarity
open Lean.Grind Std

variable {F : Type} [Field F]

private theorem nzCancel {x y : F} (hx : x≠0) (h : x*y=0) : y=0 := by
 have hi := Field.mul_inv_cancel hx
 calc y=(x*x⁻¹)*y := by rw [hi]; grind
      _=x⁻¹*(x*y) := by grind
      _=0 := by rw [h]; grind

/-- After fixing the other barycentric weights, the exact reduced
potential as a function of the exchange has numerator [w(a+b)+B ab]²
and denominator ab D, up to constant factors.  Along (a+t,b-t) the
linear coefficient of ab is b-a and that of D is s(b-a). -/
def firstNum (a b w B D s : F) : F :=
 let u:=a*b
 let H:=w*(a+b)+B*u
 (2*H*B*(b-a))*(u*D)-H^2*((b-a)*(D+s*u))

def poly (s v k x y : F) : F := s*x^2*y^2-v*x*y+k*(x+y)
def row (s v k x y : F) : F := (y-x)*poly s v k x y

theorem actual_first_coefficient (a b w B D s R : F)
 (hR : w*(a+b)+B*(a*b)=R*(a*b)) :
 firstNum a b w B D s =
 -(R*(a*b))*row (R*s) (R*D) (2*w*D) a b := by
 unfold firstNum
 dsimp only
 rw [hR]
 have hb : B*(a*b)=R*(a*b)-w*(a+b) := by grind
 calc _= (R*(a*b))*(b-a)*(2*(B*(a*b))*D-(R*(a*b))*(D+s*(a*b))) := by grind
      _=_ := by rw [hb]; unfold row poly; grind

theorem raw_to_row {a b w B D s R : F}
 (hR : w*(a+b)+B*(a*b)=R*(a*b)) (n : R*(a*b)≠0)
 (h : firstNum a b w B D s=0) : row (R*s) (R*D) (2*w*D) a b=0 := by
 rw [actual_first_coefficient _ _ _ _ _ _ _ hR] at h
 apply nzCancel n
 grind

private theorem second_row (s v k a b c : F) :
 poly s v k a b - poly s v k a c =
 (b-c)*(s*a^2*(b+c)-v*a+k) := by unfold poly; grind

theorem pair_collision (s v k a b c d : F) (hs : s≠0) (ha : a≠0)
 (rb : row s v k a b=0) (rc : row s v k a c=0) (rd : row s v k a d=0) :
 a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by
 by_cases hab : a=b
 · exact Or.inl hab
 by_cases hac : a=c
 · exact Or.inr (Or.inl hac)
 by_cases had : a=d
 · exact Or.inr (Or.inr (Or.inl had))
 by_cases hbc : b=c
 · exact Or.inr (Or.inr (Or.inr (Or.inl hbc)))
 by_cases hbd : b=d
 · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbd))))
 have pb := nzCancel (show b-a≠0 by intro h; apply hab; grind) rb
 have pc := nzCancel (show c-a≠0 by intro h; apply hac; grind) rc
 have pd := nzCancel (show d-a≠0 by intro h; apply had; grind) rd
 have s1 := second_row s v k a b c
 have s2 := second_row s v k a b d
 rw [pb,pc] at s1
 rw [pb,pd] at s2
 have t1 := nzCancel (show b-c≠0 by intro h; apply hbc; grind)
   (show (b-c)*(s*a^2*(b+c)-v*a+k)=0 by grind)
 have t2 := nzCancel (show b-d≠0 by intro h; apply hbd; grind)
   (show (b-d)*(s*a^2*(b+d)-v*a+k)=0 by grind)
 have t3:=nzCancel hs (show s*(a*(a*(c-d)))=0 by grind)
 have t4:=nzCancel ha (nzCancel ha t3)
 exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by grind)))))

inductive Base | a | b | c | d deriving DecidableEq
abbrev Vec (R : Type) := Fin 3 → R
def center (a b c d : F) (V : Base → Vec F) (i : Fin 3) : F :=
 a*V .a i+b*V .b i+c*V .c i+d*V .d i

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- Tested directly on the Lorentz metric. If the daughter tetrahedron
through the apex, bases u and v, and center P is spacelike, every
one of these three-plane vectors has nonnegative square. -/
def noTimelike (t z : F) (P u v : Vec F) : Prop :=
 ∀ i j : F, 0 ≤
 (P 0-i*u 0-j*v 0)^2 + (P 1-i*u 1-j*v 1)^2 +
 (P 2-i*u 2-j*v 2)^2 - ((z-1)*t+(i+j)*t)^2

theorem explicit_vertical {w a b z t : F} (hw : 0<w) (ht : 0<t)
 (hz : z+2*w+a+b=1) {P u v : Vec F}
 (sp : ∀ i, P i=(a-w)*u i+(b-w)*v i) : ¬noTimelike t z P u v := by
 intro h
 have angle := h (a-w) (b-w)
 have zeros (i : Fin 3) : P i-(a-w)*u i-(b-w)*v i=0 := by rw [sp]; grind
 have ht0 := congrArg (fun x:F => x*t) hz
 have time : (z-1)*t+((a-w)+(b-w))*t= -(4*w*t) := by grind
 rw [zeros 0,zeros 1,zeros 2,time] at angle
 have pw := OrderedRing.mul_pos hw ht
 have p4 : 0<4*w*t := by grind
 have sq := OrderedRing.mul_pos p4 p4
 grind

/-- Geometry-to-algebra no-go for every ordered field. The premise is
an actual nonnegative Lorentz-square condition for all six possible
daughter faces through the apex, not an assumption of distinct weights. -/
theorem no_causal_stationary (a b c d z time s v k : F)
 (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d) (ht:0<time) (hs:s≠0)
 (hz:z+a+b+c+d=1) (V:Base → Vec F)
 (bal:∀ i, V .a i+V .b i+V .c i+V .d i=0)
 (faces:∀ e f : Base, e≠f → noTimelike time z (center a b c d V) (V e) (V f))
 (rb:row s v k a b=0) (rc:row s v k a c=0) (rd:row s v k a d=0) : False := by
 have o:=pair_collision s v k a b c d hs (show a≠0 by grind) rb rc rd
 rcases o with he|he|he|he|he|he
 · apply (explicit_vertical (w:=a) (a:=c) (b:=d) (z:=z) (t:=time) ha ht (by grind)
     (P:=center a b c d V) (u:=V .c) (v:=V .d) ?_) (faces .c .d (by decide))
   intro e
   have ex := congrArg (fun x:F => a*x) (bal e)
   unfold center
   grind
 · apply (explicit_vertical (w:=a) (a:=b) (b:=d) (z:=z) (t:=time) ha ht (by grind)
     (P:=center a b c d V) (u:=V .b) (v:=V .d) ?_) (faces .b .d (by decide))
   intro e
   have ex := congrArg (fun x:F => a*x) (bal e)
   unfold center
   grind
 · apply (explicit_vertical (w:=a) (a:=b) (b:=c) (z:=z) (t:=time) ha ht (by grind)
     (P:=center a b c d V) (u:=V .b) (v:=V .c) ?_) (faces .b .c (by decide))
   intro e
   have ex := congrArg (fun x:F => a*x) (bal e)
   unfold center
   grind
 · apply (explicit_vertical (w:=b) (a:=a) (b:=d) (z:=z) (t:=time) hb ht (by grind)
     (P:=center a b c d V) (u:=V .a) (v:=V .d) ?_) (faces .a .d (by decide))
   intro e
   have ex := congrArg (fun x:F => b*x) (bal e)
   unfold center
   grind
 · apply (explicit_vertical (w:=b) (a:=a) (b:=c) (z:=z) (t:=time) hb ht (by grind)
     (P:=center a b c d V) (u:=V .a) (v:=V .c) ?_) (faces .a .c (by decide))
   intro e
   have ex := congrArg (fun x:F => b*x) (bal e)
   unfold center
   grind
 · apply (explicit_vertical (w:=c) (a:=a) (b:=b) (z:=z) (t:=time) hc ht (by grind)
     (P:=center a b c d V) (u:=V .a) (v:=V .b) ?_) (faces .a .b (by decide))
   intro e
   have ex := congrArg (fun x:F => c*x) (bal e)
   unfold center
   grind

/-- Unnormalized exchange derivatives of the rationally reconstructed
potential suffice. R>0 etc are given here in exactly the nonvanishing
forms used by cancellation, without requesting an inverse sign lemma. -/
theorem no_causal_raw_Euler (a b c d z time D sigma R w B₁ B₂ B₃ : F)
 (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d) (ht:0<time) (hs:R*sigma≠0)
 (hz:z+a+b+c+d=1) (V:Base → Vec F)
 (bal:∀ i, V .a i+V .b i+V .c i+V .d i=0)
 (faces:∀ e f : Base, e≠f → noTimelike time z (center a b c d V) (V e) (V f))
 (rel₁:w*(a+b)+B₁*(a*b)=R*(a*b)) (n₁:R*(a*b)≠0)
 (rel₂:w*(a+c)+B₂*(a*c)=R*(a*c)) (n₂:R*(a*c)≠0)
 (rel₃:w*(a+d)+B₃*(a*d)=R*(a*d)) (n₃:R*(a*d)≠0)
 (r₁:firstNum a b w B₁ D sigma=0)
 (r₂:firstNum a c w B₂ D sigma=0)
 (r₃:firstNum a d w B₃ D sigma=0) : False :=
 no_causal_stationary a b c d z time (R*sigma) (R*D) (2*w*D)
  ha hb hc hd ht hs hz V bal faces (raw_to_row rel₁ n₁ r₁)
  (raw_to_row rel₂ n₂ r₂) (raw_to_row rel₃ n₃ r₃)

#print axioms actual_first_coefficient
#print axioms no_causal_raw_Euler
end LQG.Continuum.StellarCausalStationarity
