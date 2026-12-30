import LQG.Continuum.ClockSpectralCutoff
/-! A genuine half-step thermal measurement predicted by five integer
clock readings. Trial square roots a,b of two transfer levels need not
be actual eigenvalues; use s=a+b, p=ab. The observable positive
remainder is the squared residual of Q(x)=(x-a²)(x-b²). Exact on
two-level spectra and still a two-sided bound on arbitrary spectra. -/
namespace LQG.Continuum.ClockMidpoint
open Std Lean.Grind SpectralTail
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def cubic (s p x:R):R:=p^2*(p+s^2)+(3*p^2-p*s^2+s^4)*x+(3*p-2*s^2)*x^2+x^3
def residue (s p x:R):R:=x^2+(2*p-s^2)*x+p^2
def scale (s p:R):R:=2*p*s^3
private theorem upper_id (s p y:R):
 cubic s p (y^2)-scale s p*y=(y^2-s*y+p)^2*(p+s^2+2*s*y+y^2):=by
 unfold cubic scale;grind
private theorem lower_id (s p y:R):
 (p+s^2)*(residue s p (y^2))^2-p^2*(cubic s p (y^2)-scale s p*y)=
 y*(y^2-s*y+p)^2*(2*p*s^3+(p^2+3*p*s^2+s^4)*y+2*s*(p+s^2)*y^2+(p+s^2)*y^3):=by
 unfold cubic scale residue;grind
private theorem ppos {x:R}(h:0≤x)(n:Nat):0≤x^n:=by
 induction n with | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
                  | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih h
private theorem prod {a b:R}(h:0≤a)(g:0≤b):0≤a*b:=OrderedRing.mul_nonneg h g
private theorem add {a b:R}(h:0≤a)(g:0≤b):0≤a+b:=by grind
theorem two_node {s p y:R}(sp:0≤s)(pp:0≤p)(yp:0≤y):
 0≤cubic s p (y^2)-scale s p*y ∧
 p^2*(cubic s p (y^2)-scale s p*y)≤(p+s^2)*(residue s p (y^2))^2:=by
 have a:=add pp (ppos sp 2)
 have b:=ppos sp 4
 have sq:0≤(y^2-s*y+p)^2:=OrderedRing.sq_nonneg
 have two:0≤(2:R):=by have h:0≤(1:R):=OrderedRing.zero_le_one;grind
 have three:0≤(3:R):=by have h:0≤(1:R):=OrderedRing.zero_le_one;grind
 have posU:=prod sq (add (add a (prod (prod two sp) yp)) (ppos yp 2))
 have car:=add (add (ppos pp 2) (prod (prod three pp) (ppos sp 2))) b
 have posB:=prod (prod yp sq)
   (add (add (add (prod (prod two pp) (ppos sp 3)) (prod car yp))
      (prod (prod (prod two sp) a) (ppos yp 2))) (prod a (ppos yp 3)))
 constructor
 · rw [upper_id];exact posU
 · have E:=lower_id s p y
   grind

/-- M_j=sum_i w_i^(2j), H=sum_i w_i^3, all w_i≥0; H is the actual
3T/2 clock when M1 counts at T. R4 is fully determined by M1…M5. -/
def model (s p M1 M2 M3 M4:R):R:=
 p^2*(p+s^2)*M1+(3*p^2-p*s^2+s^4)*M2+(3*p-2*s^2)*M3+M4
def width (s p M1 M2 M3 M4 M5:R):R:=
 let u:=2*p-s^2;let v:=p^2
 v^2*M1+2*u*v*M2+(u^2+2*v)*M3+2*u*M4+M5
private theorem mono_eq (s p y:R):
 model s p (y^2) (y^4) (y^6) (y^8)=y^2*cubic s p (y^2) ∧
 width s p (y^2) (y^4) (y^6) (y^8) (y^10)=y^2*(residue s p (y^2))^2:=by
 unfold model width cubic residue;constructor <;> grind
theorem measured (L:List R)(sp pp:R)(ps:0≤sp)(qp:0≤pp)(positive:∀u∈L,0≤u):
 let T:=fun k=>totalPower k L
 let U:=model sp pp (T 2) (T 4) (T 6) (T 8)
 let W:=width sp pp (T 2) (T 4) (T 6) (T 8) (T 10)
 0≤U-scale sp pp*(T 3) ∧ pp^2*(U-scale sp pp*(T 3))≤(pp+sp^2)*W:=by
 induction L with
 | nil=>simp only [totalPower,model,width];constructor <;> grind
 | cons y L ih=>
  dsimp only at ih ⊢
  have h:=ih (fun u b=>positive u (by simp [b]))
  have u:=two_node ps qp (positive y (by simp))
  have ysq:0≤y^2:=OrderedRing.sq_nonneg
  have up:=prod ysq u.1
  have lo:=OrderedRing.mul_le_mul_of_nonneg_left u.2 ysq
  obtain ⟨A,B⟩:=mono_eq sp pp y
  simp only [totalPower] at *
  unfold model width cubic residue scale at *
  constructor <;> grind
#print axioms two_node
#print axioms measured
end LQG.Continuum.ClockMidpoint
