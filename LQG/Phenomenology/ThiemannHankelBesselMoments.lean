import LQG.Phenomenology.ThiemannCompactJacobiGram

/-! # All-degree source Hankel-to-negative-clock normalization
Construct the actual shifted Jacobi Rodrigues row at an arbitrary positive
rational order a (including a<1). Pair it with every Taylor monomial of
the physical J_(a−1)(st) kernel using its actual beta moments. Prove every
old Taylor coefficient vanishes and each surviving coefficient is exactly
the Taylor coefficient of J_(a+2j)(s). No spectral norm or polynomial
orthogonality hypothesis. Continuum integral: tr-physical-clock-hankel.md. -/
namespace LQG.Phenomenology.TRHankelBesselMoments
open Lean.Grind Std
open LQG.Phenomenology.TRCompactJacobiGram (Poly ev fac sign)

private theorem cancel (x p q:Rat)(hx:x≠0)(h:x*p=x*q):p=q:=by
  have v:=Rat.mul_inv_cancel x hx;grind

/-- B(x,h+1), the true compact monomial integral. -/
def beta (x:Rat):Nat→Rat
| 0=>1/x
| h+1=>((h:Rat)+1)*beta x h/(x+(h:Rat)+1)

private theorem bstep (x:Rat)(hx:0<x)(h:Nat):
    (x+(h:Rat)+1)*beta (x+1) h = x*beta x h ∧
    (x+(h:Rat)+1)*beta x (h+1) = ((h:Rat)+1)*beta x h := by
  have second (y:Rat)(hy:0<y)(k:Nat):
      (y+(k:Rat)+1)*beta y (k+1)=((k:Rat)+1)*beta y k:=by
    have nn:0≤(k:Rat):=Rat.natCast_nonneg
    have hd:y+(k:Rat)+1≠0:=by grind
    rw [beta]
    have v:=Rat.div_mul_cancel (a:=((k:Rat)+1)*beta y k) hd
    grind
  refine ⟨?_,second x hx h⟩
  induction h with
  | zero=>
    simp only [beta,Rat.natCast_ofNat]
    have h1:=Rat.div_mul_cancel (a:=(1:Rat)) (show x≠0 by grind)
    have h2:=Rat.div_mul_cancel (a:=(1:Rat)) (show x+1≠0 by grind)
    grind
  | succ h ih=>
    have u:=second x hx h
    have v:=second (x+1) (show 0<x+1 by grind) h
    have hn:0≤(h:Rat):=Rat.natCast_nonneg
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    apply cancel (x+(h:Rat)+1) _ _ (by grind)
    grind

/-- Shifted Rodrigues derivative step on coefficient lists. -/
def step (a:Rat)(h:Nat):Poly→Poly
| []=>[]
| (d,c)::rest=>(d,(a+(h:Rat)+(d:Rat))*c)::
  (d+1,-(a+2*(h:Rat)+1+(d:Rat))*c)::step a h rest

def row (a:Rat):(h j:Nat)→Poly
| _,0=>[(0,1)]
| h,j+1=>step a h (row a (h+1) j)

private theorem ev_step (a:Rat)(h:Nat)(p:Poly)(f:Nat→Rat):
  ev (step a h p) f=ev p (fun d=>(a+(h:Rat)+(d:Rat))*f d
          -(a+2*(h:Rat)+1+(d:Rat))*f (d+1)):=by
  induction p with
  | nil=>rfl
  | cons e p ih=>rcases e with ⟨d,c⟩;simp only [step,ev];grind

private theorem escale (p:Poly)(c:Rat)(f:Nat→Rat):
    ev p (fun i=>c*f i)=c*ev p f:=by
  induction p with
  | nil=>simp only [ev];grind
  | cons e p ih=>rcases e with ⟨d,x⟩;simp only [ev];grind

/-- Actual power moment of the unnormalized (jth derivative) row. -/
def moment (a:Rat)(h j n:Nat):Rat:=
  ev (row a h j) (fun d=>beta (a+(h:Rat)+(n:Rat)+(d:Rat)) h)

private theorem ibp (a:Rat)(ha:0<a)(h j n:Nat):
  moment a h (j+1) n = -(n:Rat)*
      ev (row a (h+1) j) (fun d=>beta (a+(h:Rat)+(n:Rat)+(d:Rat)) (h+1)):=by
  unfold moment;rw [row,ev_step,←escale]
  apply congrArg (ev _);funext d
  let x:=a+(h:Rat)+(n:Rat)+(d:Rat)
  have nn:0≤(n:Rat):=Rat.natCast_nonneg
  have hn:0≤(h:Rat):=Rat.natCast_nonneg
  have dn:0≤(d:Rat):=Rat.natCast_nonneg
  have hx:0<x:=by dsimp [x];grind
  have v:=bstep x hx h
  simp only [Rat.natCast_add,Rat.natCast_ofNat]
  rw [show a+(h:Rat)+(n:Rat)+((d:Rat)+1)=x+1 by dsimp [x];grind]
  change (a+(h:Rat)+(d:Rat))*beta x h-(a+2*(h:Rat)+1+(d:Rat))*beta (x+1) h=
    -(n:Rat)*beta x (h+1)
  apply cancel (x+(h:Rat)+1) _ _ (by grind)
  obtain ⟨v1,v2⟩:=v
  calc
    _=(a+(h:Rat)+(d:Rat))*((x+(h:Rat)+1)*beta x h)-
      (a+2*(h:Rat)+1+(d:Rat))*((x+(h:Rat)+1)*beta (x+1) h):=by grind
    _=_:=by rw [v1];have z:=congrArg (fun t:Rat=> -(n:Rat)*t) v2;dsimp [x] at *;grind

/-- Every coefficient below the physical Bessel mode's initial power
vanishes. This is before taking a limit or applying a norm estimate. -/
theorem before_order (a:Rat)(ha:0<a)(h j n:Nat)(lt:n<j):
    moment a h j n=0 := by
  induction j generalizing h n with
  | zero=>omega
  | succ j ih=>
    rw [ibp a ha]
    cases n with
    | zero=>simp only [Rat.natCast_ofNat];grind
    | succ n=>
      have v:=ih (h+1) n (by omega)
      unfold moment at v
      simp only [Rat.natCast_add,Rat.natCast_ofNat] at *
      have eq:(fun d:Nat=>beta (a+(h:Rat)+((n:Rat)+1)+(d:Rat)) (h+1))=
        (fun d:Nat=>beta (a+((h:Rat)+1)+(n:Rat)+(d:Rat)) (h+1)):=by
        funext d;apply congrArg (fun x=>beta x (h+1));grind
      rw [eq,v];grind

/-- Recursive falling product (n+j)!/n!. -/
def fall (n:Nat):Nat→Rat
| 0=>1
| j+1=>((n:Rat)+(j:Rat)+1)*fall n j

/-- Every remaining Taylor moment, explicitly including the sign and beta
denominator. j! times the normalized Jacobi row is used in moment. -/
theorem after_order (a:Rat)(ha:0<a)(h j n:Nat):
    moment a h j (n+j)=sign j * fall n j * beta (a+(h:Rat)+(n:Rat)+(j:Rat)) (h+j) := by
  induction j generalizing h with
  | zero=>simp only [moment,row,ev,Nat.add_zero,Rat.natCast_ofNat,sign,fall];grind
  | succ j ih=>
    rw [ibp a ha]
    have v:=ih (h+1)
    unfold moment at v
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at v ⊢
    have eq:(fun d:Nat=>beta (a+(h:Rat)+((n:Rat)+((j:Rat)+1))+(d:Rat)) (h+1))=
        (fun d:Nat=>beta (a+((h:Rat)+1)+((n:Rat)+(j:Rat))+(d:Rat)) (h+1)):=by
        funext d;apply congrArg (fun x=>beta x (h+1));grind
    rw [eq,v,fall,sign,show h+(j+1)=(h+1)+j by omega]
    have e:a+(h:Rat)+(n:Rat)+((j:Rat)+1)=a+((h:Rat)+1)+(n:Rat)+(j:Rat):=by grind
    rw [e];grind

/-- Corresponding rising product x(x+1)⋯(x+j−1). -/
def rise (x:Rat):Nat→Rat | 0=>1 | j+1=>(x+(j:Rat))*rise x j

private theorem beta_rise (x:Rat)(hx:0<x)(j:Nat):
    rise x (j+1)*beta x j=fac j := by
  induction j with
  | zero=>
    simp only [rise,beta,fac,Rat.natCast_ofNat]
    have v:=Rat.div_mul_cancel (a:=(1:Rat)) (show x≠0 by grind)
    grind
  | succ j ih=>
    have v:=(bstep x hx j).2
    rw [rise,fac]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    grind

/-- The Gamma-free all-degree Bessel series binding on the genuine half:
after all lower powers vanish, multiplying by Γ(a+n+2j+1)/Γ(a+n+j)
times the ordinary j! correction leaves exactly (−1)^j(n+j)!/n!. -/
theorem exact_bessel_tail (a:Rat)(ha:0<a)(j n:Nat):
    rise (a+(n:Rat)+(j:Rat)) (j+1)*moment a 0 j (n+j)=
      sign j*fall n j*fac j := by
  have nn:0≤(n:Rat):=Rat.natCast_nonneg
  have jj:0≤(j:Rat):=Rat.natCast_nonneg
  have br:=beta_rise (a+(n:Rat)+(j:Rat)) (by grind) j
  rw [after_order a ha];simp only [Nat.zero_add,Rat.natCast_ofNat]
  rw [show a+0+(n:Rat)+(j:Rat)=a+(n:Rat)+(j:Rat) by grind]
  grind
end LQG.Phenomenology.TRHankelBesselMoments
#print axioms LQG.Phenomenology.TRHankelBesselMoments.before_order
#print axioms LQG.Phenomenology.TRHankelBesselMoments.exact_bessel_tail
