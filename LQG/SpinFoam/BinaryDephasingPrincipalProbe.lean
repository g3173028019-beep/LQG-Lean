import LQG.SpinFoam.PrincipalSpectralFrame

/-! Binary color-dephasing algebra for the actual source-free reflected
transfer. The complete operator and spectral cluster calculus are
separate analytic arguments. Here the actual finite HS masks, trace
insertions and pressure Rayleigh estimates are proved natively. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def cutMask {n : Nat} (p : Fin n→Bool) (i j : Fin n) : K :=
  if p i = p j then 0 else 1

def cornerMask {n : Nat} (p q : Fin n→Bool) (i j : Fin n) : K :=
  if p i && q j then 1 else 0

/-- Exact inclusion-exclusion of the THREE physically implementable
binary color dephasings. This isolates the two asymmetric corners. -/
theorem binary_cut_identity {n : Nat} (p q : Fin n→Bool)
    (h : ∀i,¬(p i=true ∧ q i=true)) (i j : Fin n) :
    cutMask p i j+cutMask q i j-cutMask (fun k=>p k || q k) i j =
      2*((cornerMask p q i j:K)+cornerMask q p i j) := by
  have hi:=h i
  have hj:=h j
  unfold cutMask cornerMask
  cases pi:p i <;> cases qi:q i <;> cases pj:p j <;> cases qj:q j <;>
    simp [pi,qi,pj,qj] at hi hj ⊢ <;> grind only

def maskWeighted {n : Nat} (m : Fin n→Fin n→K) (w : Fin n→Fin n→K) : K :=
  sumF n (fun i=>sumF n (fun j=>m i j*w i j))

theorem sumF_sub (n : Nat) (f g : Fin n→K) :
    sumF n (fun i=>f i-g i)=sumF n f-sumF n g := by
  have h : (fun i=>f i-g i)=(fun i=>f i+(-1)*g i) := by
    funext i; grind only
  rw [h,sumF_add,sumF_mul_left]
  grind only

theorem weighted_mask_linear {n : Nat} (a b c : K)
    (u v w e : Fin n→Fin n→K) :
    maskWeighted (fun i j=>a*u i j+b*v i j+c*w i j) e =
      a*maskWeighted u e+b*maskWeighted v e+c*maskWeighted w e := by
  unfold maskWeighted
  have h : (fun i=>sumF n (fun j=>(a*u i j+b*v i j+c*w i j)*e i j)) =
      (fun i=>a*sumF n (fun j=>u i j*e i j)+
        b*sumF n (fun j=>v i j*e i j)+c*sumF n (fun j=>w i j*e i j)) := by
    funext i
    have he : (fun j=>(a*u i j+b*v i j+c*w i j)*e i j) =
        (fun j=>a*(u i j*e i j)+b*(v i j*e i j)+c*(w i j*e i j)) := by
      funext j; grind only
    rw [he,sumF_add,sumF_add,sumF_mul_left,sumF_mul_left,sumF_mul_left]
  rw [h,sumF_add,sumF_add,sumF_mul_left,sumF_mul_left,sumF_mul_left]

theorem weighted_mask_swap {n : Nat} (p q : Fin n→Bool) (w : Fin n→Fin n→K)
    (hw : ∀i j,w i j=w j i) :
    maskWeighted ((cornerMask p q):Fin n→Fin n→K) w =
      maskWeighted ((cornerMask q p):Fin n→Fin n→K) w := by
  unfold maskWeighted
  rw [sumF_swap]
  apply congrArg (sumF n)
  funext i
  apply congrArg (sumF n)
  funext j
  rw [hw j i]
  have e : (cornerMask p q j i:K)=cornerMask q p i j := by
    unfold cornerMask
    cases hp:p j <;> cases hq:q i <;> simp [hp,hq]
  rw [e]

/-- With symmetric trace weights from the adjoint-real principal
projection, the three actual binary dephasing responses isolate
FOUR times the single oriented corner weight. -/
theorem weighted_binary_cut_identity {n : Nat} (p q : Fin n→Bool)
    (h : ∀i,¬(p i=true ∧ q i=true))
    (w : Fin n→Fin n→K) (hw : ∀i j,w i j=w j i) :
    maskWeighted (cutMask p) w+maskWeighted (cutMask q) w-
        maskWeighted (cutMask (fun i=>p i || q i)) w =
        4*maskWeighted (cornerMask p q) w := by
  have h1:=weighted_mask_linear (1:K) 1 (-1)
    (cutMask p) (cutMask q) (cutMask (fun i=>p i || q i)) w
  have h2:=weighted_mask_linear (2:K) 2 0
    (cornerMask p q) (cornerMask q p) (fun _ _=>0) w
  have he : (fun i j=>1*cutMask p i j+1*cutMask q i j+(-1)*cutMask (fun k=>p k||q k) i j) =
      (fun i j=>(2:K)*cornerMask p q i j+2*cornerMask q p i j+0*0) := by
    funext i j
    have e:=binary_cut_identity (K:=K) p q h i j
    grind only
  rw [he] at h1
  rw [h2,←weighted_mask_swap p q w hw] at h1
  grind only

/-- Three left cluster slopes recover the actual positive-principal
corner weight, including degenerate top eigenstates (trace, not min). -/
theorem cluster_trace_corner {n : Nat} (p q : Fin n→Bool)
    (h : ∀i,¬(p i=true ∧ q i=true))
    (w : Fin n→Fin n→K) (hw : ∀i j,w i j=w j i)
    (rho da db du : K)
    (ha : da=2*rho*maskWeighted (cutMask p) w)
    (hb : db=2*rho*maskWeighted (cutMask q) w)
    (hu : du=2*rho*maskWeighted (cutMask (fun i=>p i || q i)) w) :
    da+db-du=8*rho*maskWeighted (cornerMask p q) w := by
  rw [ha,hb,hu]
  have e:=weighted_binary_cut_identity p q h w hw
  grind only

/-- Two-band prepared return through a physical dephasing, which
scales the orthogonal removed component and nothing else. -/
theorem dephased_two_band {n : Nat} (kept removed : Fin n→K) (t : K)
    (h : dotF kept removed=0) :
    normSq (fun i=>kept i+t*removed i)=
      normSq kept+t^2*normSq removed := by
  have he : (fun i=>kept i+t*removed i)=(fun i=>1*kept i+t*removed i) := by
    funext i; grind only
  rw [he,normSq_linear_combination,h]
  grind only

theorem coherent_two_band_deficit {n : Nat} (kept removed : Fin n→K)
    (t : K) (h0:0≤t) (h1:t≤1) (ho : dotF kept removed=0)
    (c : K) (hc : 0≤c) (hw : c≤normSq removed) :
    (1-t^2)*c≤normSq (fun i=>kept i+removed i)-
        normSq (fun i=>kept i+t*removed i) := by
  have e : (fun i=>kept i+removed i)=(fun i=>kept i+1*removed i) := by
    funext i; grind only
  rw [e,dephased_two_band kept removed 1 ho,dephased_two_band kept removed t ho]
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 h0
  have h3 : 0≤1-t^2 := by grind
  have h4:=OrderedRing.mul_le_mul_of_nonneg_left hw h3
  grind only

/-- If the full positive edge is attained after strict dephasing,
the maximizing vector has exactly zero removed mass. -/
theorem saturation_forces_diagonal (rho t mass value : K)
    (hr : 0<rho) (ht : 0≤t) (ht1 : t<1) (hm : 0≤mass)
    (h : value≤rho*(1-(1-t^2)*mass)) (he : value=rho) : mass=0 := by
  have a:=OrderedRing.mul_lt_mul_of_pos_right ht1 (show 0<(1:K) by grind)
  have b:=OrderedRing.mul_le_mul_of_nonneg_right (show t≤1 by grind) ht
  have h2:0<1-t^2 := by grind
  by_cases q:mass=0
  · exact q
  · have hm':0<mass := by grind
    have p:=OrderedRing.mul_pos h2 hm'
    have w:=OrderedRing.mul_pos hr p
    grind

/-- Cleared weighted Cauchy estimate for the finite-strength pressure
loss. The two physical cost scales A=rho*(1-t^2), B=gap are positive. -/
theorem pressure_loss_quadratic (A B x y : K) :
    A*B*(3*x+2*y)^2≤(9*B+4*A)*(A*x^2+B*y^2) := by
  have h:=OrderedRing.sq_nonneg (a:=2*A*x-3*B*y)
  have e:(2*A*x-3*B*y)^2 =
      (9*B+4*A)*(A*x^2+B*y^2)-A*B*(3*x+2*y)^2 := by grind only
  rw [e] at h
  grind

theorem finite_strength_dephasing (A B a x y loss : K)
    (hA:0<A) (hB:0<B) (ha:0≤a) (hx:0≤x) (hy:0≤y)
    (h : a≤3*x+2*y) (hl : A*x^2+B*y^2≤loss) :
    A*B*a^2≤(9*B+4*A)*loss := by
  have hxy : 0≤3*x+2*y := by grind
  have ha2:=OrderedRing.mul_le_mul_of_nonneg_right h ha
  have hx2:=OrderedRing.mul_le_mul_of_nonneg_left h hxy
  have ha3:a^2≤(3*x+2*y)^2 := by grind
  have hp:=OrderedRing.mul_le_mul_of_nonneg_left ha3
    (OrderedRing.mul_nonneg (Preorder.le_of_lt hA) (Preorder.le_of_lt hB))
  have hpos : 0≤9*B+4*A := by grind
  have hu:=OrderedRing.mul_le_mul_of_nonneg_left hl hpos
  exact IsPreorder.le_trans _ _ _ hp
    (IsPreorder.le_trans _ _ _ (pressure_loss_quadratic A B x y) hu)

abbrev SqMatrix (K : Type) (n : Nat) := Fin n→Fin n→K

def mmul {n : Nat} (A B : SqMatrix K n) : SqMatrix K n :=
  fun i j=>sumF n (fun k=>A i k*B k j)

def madd {n : Nat} (A B : SqMatrix K n) : SqMatrix K n :=
  fun i j=>A i j+B i j

def mtrace {n : Nat} (A : SqMatrix K n) : K :=
  sumF n (fun i=>A i i)

theorem mtrace_cyclic {n : Nat} (A B : SqMatrix K n) :
    mtrace (mmul A B)=mtrace (mmul B A) := by
  unfold mtrace mmul
  rw [sumF_swap]
  apply congrArg (sumF n)
  funext i
  apply congrArg (sumF n)
  funext j
  grind only

theorem mmul_assoc {n : Nat} (A B C : SqMatrix K n) :
    mmul (mmul A B) C=mmul A (mmul B C) := by
  funext i j
  unfold mmul
  have h : (fun k=>sumF n (fun l=>A i l*B l k)*C k j) =
      (fun k=>sumF n (fun l=>(A i l*B l k)*C k j)) := by
    funext k
    exact (sumF_mul_right n _ _).symm
  rw [h,sumF_swap]
  apply congrArg (sumF n)
  funext l
  rw [←sumF_mul_left]
  apply congrArg (sumF n)
  funext k
  grind only

theorem mmul_add_right {n : Nat} (A B C : SqMatrix K n) :
    mmul A (madd B C)=madd (mmul A B) (mmul A C) := by
  funext i j
  unfold mmul madd
  have e : (fun k=>A i k*(B k j+C k j)) =
      (fun k=>A i k*B k j+A i k*C k j) := by
    funext k; grind only
  rw [e,sumF_add]

theorem mtrace_add {n : Nat} (A B : SqMatrix K n) :
    mtrace (madd A B)=mtrace A+mtrace B := by
  unfold mtrace madd
  exact sumF_add n _ _

/-- Each one-sided derivative of the congruence C_t T C_t inserts
Q T+T Q. Cyclic trace converts either insertion into the same
actual single Q-marked power; no commutation of Q with T is used. -/
theorem trace_double_insertion {n : Nat} (U T Q : SqMatrix K n)
    (h : mmul T U=mmul U T) :
    mtrace (mmul U (madd (mmul Q T) (mmul T Q)))=
       2*mtrace (mmul Q (mmul U T)) := by
  rw [mmul_add_right,mtrace_add]
  have h1:mtrace (mmul U (mmul Q T))=mtrace (mmul Q (mmul U T)) := by
    rw [mtrace_cyclic U (mmul Q T),mmul_assoc,h]
  have h2:mtrace (mmul U (mmul T Q))=mtrace (mmul Q (mmul U T)) := by
    rw [←mmul_assoc,mtrace_cyclic]
  rw [h1,h2]
  grind only

/-- A derivative insertion at an arbitrary interior position of
a trace is cyclically transported, combining two commuting powers. -/
theorem trace_arbitrary_insertion {n : Nat}
    (P R T Q : SqMatrix K n)
    (hPR : mmul P R=mmul R P)
    (hTR : mmul T (mmul R P)=mmul (mmul R P) T) :
    mtrace (mmul (mmul P (madd (mmul Q T) (mmul T Q))) R)=
      2*mtrace (mmul Q (mmul (mmul R P) T)) := by
  rw [mtrace_cyclic (mmul P _) R,←mmul_assoc]
  exact trace_double_insertion (mmul R P) T Q hTR

#print axioms binary_cut_identity
#print axioms weighted_binary_cut_identity
#print axioms cluster_trace_corner
#print axioms coherent_two_band_deficit
#print axioms saturation_forces_diagonal
#print axioms finite_strength_dephasing
#print axioms mmul_assoc
#print axioms trace_arbitrary_insertion
end LQG.SpinFoam.PrincipalGramAlgebra
