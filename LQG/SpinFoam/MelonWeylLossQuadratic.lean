import LQG.SpinFoam.MelonQuadraticLossDifferential
import LQG.SpinFoam.MelonWeylNormAlgebra

/-! Explicit real quadratic coefficient representation of the
physical normalized endpoint determinant losses, both regular and
Jordan-parabolic. In the regular adapted projective chart the two
complex mismatches are u-v and r0*u-r1*v. In a Jordan chart they are
a=u-v and (r+κv)*a+κ*v²; the frozen angular coordinates are then
(Re a,Im a,Re v²,Im v²). Squared magnitude adds the two real Gram
forms. The exact normalization converts 1-|return| to a quadratic
form with coefficients depending smoothly on positive size products
and |return| near saturation. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind Std
open LQG.SpinFoam.ClosedTransport.WeylNorm
variable {S : Type} [Field S] [LE S] [LT S] [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S]

def realVec4 (u v : C S) : Fin 4→S :=
  fun i=>if i=0 then u.1 else if i=1 then u.2 else if i=2 then v.1 else v.2

def uCoord (k l : C S) : Fin 4→S :=
  fun i=>if i=0 then k.1 else if i=1 then -k.2 else if i=2 then l.1 else -l.2

def vCoord (k l : C S) : Fin 4→S :=
  fun i=>if i=0 then k.2 else if i=1 then k.1 else if i=2 then l.2 else l.1

def oneComplex : C S := (1,0)
def minusOneComplex : C S := (-1,0)

def gramCoeff (k l : C S) (i j : Fin 4) : S :=
  uCoord k l i*uCoord k l j+vCoord k l i*vCoord k l j

theorem gram_linear_identity (a b x : Fin 4→S) :
    quadraticFour (fun i j=>a i*a j+b i*b j) x=
      (sumFour (fun i=>a i*x i))^2+(sumFour (fun i=>b i*x i))^2 := by
  simp only [quadraticFour,sumFour]
  grind

theorem linear_coord_real (k l u v : C S) :
    sumFour (fun i=>uCoord k l i*realVec4 u v i)=(cadd (cmul k u) (cmul l v)).1 := by
  simp [sumFour,uCoord,realVec4,cadd,cmul]
  grind

theorem linear_coord_imag (k l u v : C S) :
    sumFour (fun i=>vCoord k l i*realVec4 u v i)=(cadd (cmul k u) (cmul l v)).2 := by
  simp [sumFour,vCoord,realVec4,cadd,cmul]
  grind

theorem gram_magnitude (k l u v : C S) :
    quadraticFour (gramCoeff k l) (realVec4 u v)=magnitudeSq (cadd (cmul k u) (cmul l v)) := by
  unfold gramCoeff
  rw [gram_linear_identity,linear_coord_real,linear_coord_imag]
  rfl

theorem norm_real_vec4 (u v : C S) :
    fourNormSq (realVec4 u v)=magnitudeSq u+magnitudeSq v := by
  simp [fourNormSq,sumFour,realVec4,magnitudeSq]
  grind

theorem quadratic_combination (a b : Fin 4→Fin 4→S) (x : Fin 4→S) (p q : S) :
    quadraticFour (fun i j=>p*a i j+q*b i j) x=
      p*quadraticFour a x+q*quadraticFour b x := by
  simp only [quadraticFour,sumFour]
  grind

def cneg (z : C S) : C S := (-z.1,-z.2)

theorem front_linear_form (u v : C S) :
    cadd (cmul oneComplex u) (cmul minusOneComplex v)=csub u v := by
  apply Prod.ext <;> simp only [oneComplex,minusOneComplex,cadd,csub,cmul] <;> grind

theorem regular_back_linear_form (r s u v : C S) :
    cadd (cmul r u) (cmul (cneg s) v)=csub (cmul r u) (cmul s v) := by
  apply Prod.ext <;> simp only [cneg,cadd,csub,cmul] <;> grind

def regularLossCoefficient (r s : C S) (p q : S) : Fin 4→Fin 4→S :=
  fun i j=>p*gramCoeff oneComplex minusOneComplex i j+q*gramCoeff r (cneg s) i j

theorem regular_loss_quadratic_form (r s u v : C S) (p q : S) :
    quadraticFour (regularLossCoefficient r s p q) (realVec4 u v)=
      p*magnitudeSq (csub u v)+q*magnitudeSq (csub (cmul r u) (cmul s v)) := by
  unfold regularLossCoefficient
  rw [quadratic_combination,gram_magnitude,gram_magnitude,front_linear_form,regular_back_linear_form]

theorem face_loss_normalizer (D X M H P : S) (Mn:M≠0) (Hn:H≠0)
    (h:P=D*X/M) : (D/(M*H))*X=P/H := by grind

theorem sink_loss_normalizer (D X M H P Q : S) (Mn:M≠0) (Hn:H≠0)
    (h:P=D*X/M) : (D*Q/(M*H))*X=Q*P/H := by grind

theorem squared_loss_normalized_sum (r f b : S) (r0n:0≤r)
    (hr:r^2=(1-f)*(1-b)) :
    1-r=f/(1+r)+(1-f)*b/(1+r) := by
  have O:=OrderedRing.zero_lt_one (R:=S)
  have R:1+r≠0 := by intro H;grind
  grind

/-- Exact loss after normalization, with two physical endpoint
determinant defects f and b. The weights p,q are rational in positive
norm products and the return modulus. -/
theorem normalized_regular_loss_quadratic
    (r0 r1 u v : C S) (dSq Mf Mb r f b : S)
    (Mf0:Mf≠0) (Mb0:Mb≠0) (r0n:0≤r)
    (hf:f=dSq*magnitudeSq (csub u v)/Mf)
    (hb:b=dSq*magnitudeSq (csub (cmul r0 u) (cmul r1 v))/Mb)
    (hr:r^2=(1-f)*(1-b)) :
    1-r=quadraticFour
      (regularLossCoefficient r0 r1 (dSq/(Mf*(1+r))) (dSq*(1-f)/(Mb*(1+r))))
      (realVec4 u v) := by
  rw [regular_loss_quadratic_form]
  have R:1+r≠0 := by
    have O:=OrderedRing.zero_lt_one (R:=S)
    intro H;grind
  rw [face_loss_normalizer _ _ _ _ _ Mf0 R hf,
    sink_loss_normalizer _ _ _ _ _ _ Mb0 R hb]
  exact squared_loss_normalized_sum r f b r0n hr

def parabolicLossCoefficient (r κ v : C S) (p q : S) : Fin 4→Fin 4→S :=
  fun i j=>p*gramCoeff oneComplex (0,0) i j+
    q*gramCoeff (cadd r (cmul κ v)) κ i j

theorem parabolic_front_linear_form (a w : C S) :
    cadd (cmul oneComplex a) (cmul (0,0) w)=a := by
  apply Prod.ext <;> simp only [oneComplex,cadd,cmul] <;> grind

theorem parabolic_back_rewrite (r κ u v : C S) :
    cadd (cmul r (csub u v)) (cmul κ (cmul u v))=
      cadd (cmul (cadd r (cmul κ v)) (csub u v)) (cmul κ (cmul v v)) := by
  apply Prod.ext <;> simp only [cadd,cmul,csub] <;> grind

theorem parabolic_loss_quadratic_form (r κ u v : C S) (p q : S) :
    quadraticFour (parabolicLossCoefficient r κ v p q) (realVec4 (csub u v) (cmul v v))=
      p*magnitudeSq (csub u v)+q*magnitudeSq (cadd (cmul r (csub u v)) (cmul κ (cmul u v))) := by
  unfold parabolicLossCoefficient
  rw [quadratic_combination,gram_magnitude,gram_magnitude,parabolic_front_linear_form,
    ←parabolic_back_rewrite]

theorem parabolic_frozen_norm (u v : C S) :
    fourNormSq (realVec4 (csub u v) (cmul v v))=
      magnitudeSq (csub u v)+(magnitudeSq v)^2 := by
  rw [norm_real_vec4,magnitude_mul]
  grind

theorem normalized_parabolic_loss_quadratic
    (r0 κ u v : C S) (dSq Mf Mb r f b : S)
    (Mf0:Mf≠0) (Mb0:Mb≠0) (r0n:0≤r)
    (hf:f=dSq*magnitudeSq (csub u v)/Mf)
    (hb:b=dSq*magnitudeSq (cadd (cmul r0 (csub u v)) (cmul κ (cmul u v)))/Mb)
    (hr:r^2=(1-f)*(1-b)) :
    1-r=quadraticFour
      (parabolicLossCoefficient r0 κ v (dSq/(Mf*(1+r))) (dSq*(1-f)/(Mb*(1+r))))
      (realVec4 (csub u v) (cmul v v)) := by
  rw [parabolic_loss_quadratic_form]
  have R:1+r≠0 := by
    have O:=OrderedRing.zero_lt_one (R:=S)
    intro H;grind
  rw [face_loss_normalizer _ _ _ _ _ Mf0 R hf,
    sink_loss_normalizer _ _ _ _ _ _ Mb0 R hb]
  exact squared_loss_normalized_sum r f b r0n hr

#print axioms gram_magnitude
#print axioms regular_loss_quadratic_form
#print axioms normalized_regular_loss_quadratic
#print axioms parabolic_loss_quadratic_form
#print axioms parabolic_frozen_norm
#print axioms normalized_parabolic_loss_quadratic
end LQG.SpinFoam.DampedDerivative
