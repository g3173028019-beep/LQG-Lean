import LQG.Continuum.EPRLNativeAreaJacobian
import Mathlib.Tactic.FinCases

namespace LQG.Continuum.EPRLNativeAreaJacobian
noncomputable section
open LQG.Continuum.EPRLBulkGeometricPencil
open scoped Matrix BigOperators
set_option maxHeartbeats 800000
def heronRad (a b c:ℝ) : ℝ := 2*a*b+2*a*c+2*b*c-a^2-b^2-c^2
def heronArea (a b c:ℝ) : ℝ := Real.sqrt (heronRad a b c)/4

/-- Genuine area differential for the actual squared edge coordinates.
This is the local Heron derivative underlying the native integer
Jacobian and restores its physical positive row factors. -/
theorem heron_area_deriv (a b c x y z:ℝ) (h:0<heronRad a b c) :
    HasDerivAt (fun t:ℝ=>heronArea (a+t*x) (b+t*y) (c+t*z))
      (((b+c-a)*x+(a+c-b)*y+(a+b-c)*z)/(4*Real.sqrt (heronRad a b c))) 0 := by
  let P:=2*((b+c-a)*x+(a+c-b)*y+(a+b-c)*z)
  let Q:=heronRad x y z
  have hEq : (fun t:ℝ=>heronRad (a+t*x) (b+t*y) (c+t*z)) =
      fun t=>heronRad a b c+t*P+t^2*Q := by
    funext t
    dsimp [heronRad,P,Q]
    ring
  have hpoly' : HasDerivAt (fun t:ℝ=>heronRad a b c+t*P+t^2*Q) P 0 := by
    have h1 := (hasDerivAt_id' (0:ℝ)).mul_const P
    have h2 := ((hasDerivAt_id' (0:ℝ)).pow 2).mul_const Q
    have h3 := (HasDerivAt.const_add (heronRad a b c) h1).add h2
    convert h3 using 1 <;> norm_num
  have hpoly : HasDerivAt (fun t:ℝ=>heronRad (a+t*x) (b+t*y) (c+t*z)) P 0 := by
    rw [hEq]
    exact hpoly'
  have hS := hpoly.sqrt (by simpa using h.ne')
  have hD := hS.div_const 4
  have hL : HasDerivAt (fun t:ℝ=>heronArea (a+t*x) (b+t*y) (c+t*z))
      ((P/(2*Real.sqrt (heronRad a b c)))/4) 0 := by
    simpa [heronArea] using hD
  convert hL using 1
  dsimp [P]
  ring


def nativeSquaredI (s:List Nat) (i j:Nat) : Int := sq ((vertices s)[j]!-(vertices s)[i]!)
def nativeSquaredR (s:List Nat) (i j:Nat) : ℝ := (nativeSquaredI s i j:ℝ)/324
def edgeDir (x:I10→ℝ) (i j:Nat) : ℝ :=
  ∑ q:I10,if ed[q.val]! = (i,j) then x q else 0
def triangleRods (s:List Nat) (r:I10) : ℝ×ℝ×ℝ :=
  let (a,b,c):=tr[r.val]!
  (nativeSquaredR s a b,nativeSquaredR s a c,nativeSquaredR s b c)
def nativeAreaCurve (s:List Nat) (r:I10) (x:I10→ℝ) (t:ℝ) : ℝ :=
  let (a,b,c):=tr[r.val]!
  heronArea (nativeSquaredR s a b+t*edgeDir x a b)
    (nativeSquaredR s a c+t*edgeDir x a c)
    (nativeSquaredR s b c+t*edgeDir x b c)

def heronRadI (a b c:Int) : Int := 2*a*b+2*a*c+2*b*c-a^2-b^2-c^2
theorem native_heron_positive :
    certificates.all (fun sc=>(List.range 10).all fun r=>
      let (a,b,c):=tr[r]!
      decide (0<heronRadI (nativeSquaredI sc.1 a b) (nativeSquaredI sc.1 a c)
        (nativeSquaredI sc.1 b c)))=true := by decide +kernel

theorem native_heron_rad_pos (s:List Nat) (cert:Cert) (hs:(s,cert)∈certificates) (r:I10) :
    let (a,b,c):=tr[r.val]!
    0<heronRad (nativeSquaredR s a b) (nativeSquaredR s a c) (nativeSquaredR s b c) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp native_heron_positive (s,cert) hs)
     r.val (List.mem_range.mpr r.isLt)
  rcases he : tr[r.val]! with ⟨a,b,c⟩
  simp [he] at h ⊢
  have hh := h
  have hR : (0:ℝ)<(heronRadI (nativeSquaredI s a b) (nativeSquaredI s a c)
        (nativeSquaredI s b c):ℝ) := by exact_mod_cast hh
  dsimp [heronRad,nativeSquaredR,heronRadI] at *
  push_cast at hR
  have eq : 2*((nativeSquaredI s a b:ℝ)/324)*((nativeSquaredI s a c:ℝ)/324)+
      2*((nativeSquaredI s a b:ℝ)/324)*((nativeSquaredI s b c:ℝ)/324)+
      2*((nativeSquaredI s a c:ℝ)/324)*((nativeSquaredI s b c:ℝ)/324)-
      ((nativeSquaredI s a b:ℝ)/324)^2-((nativeSquaredI s a c:ℝ)/324)^2-
      ((nativeSquaredI s b c:ℝ)/324)^2 =
      (2*(nativeSquaredI s a b:ℝ)*(nativeSquaredI s a c:ℝ)+
      2*(nativeSquaredI s a b:ℝ)*(nativeSquaredI s b c:ℝ)+
      2*(nativeSquaredI s a c:ℝ)*(nativeSquaredI s b c:ℝ)-
      (nativeSquaredI s a b:ℝ)^2-(nativeSquaredI s a c:ℝ)^2-
      (nativeSquaredI s b c:ℝ)^2)/324^2 := by ring
  rw [eq]
  positivity


theorem lookup_map {α β:Type} [Inhabited α] [Inhabited β]
    (l:List α) (f:α→β) (i:Nat) (h:i<l.length) :
    (l.map f)[i]! = f (l[i]!) := by
  have hm:i<(l.map f).length := by simpa using h
  rw [getElem!_pos (l.map f) i hm,getElem!_pos l i h,List.getElem_map]

def nativeRowMask (abc:Nat×Nat×Nat) (ij:Nat×Nat) : Bool :=
  let (a,b,c):=abc
  let (i,j):=ij
  (i==a || i==b || i==c) && (j==a || j==b || j==c)

theorem native_slots (r q:I10) :
    let (a,b,c):=tr[r.val]!
    let e:=ed[q.val]!
    nativeRowMask (a,b,c) e=decide (e=(a,b)∨e=(a,c)∨e=(b,c)) ∧ a<b ∧ b<c := by
  have h : (∀ r q:I10,
    let (a,b,c):=tr[r.val]!
    let e:=ed[q.val]!
    nativeRowMask (a,b,c) e=decide (e=(a,b)∨e=(a,c)∨e=(b,c)) ∧ a<b ∧ b<c) := by decide +kernel
  exact h r q

theorem area_matrix_lookup (s:List Nat) (r q:I10) :
    areaMatrixI s r q =
      let (a,b,c):=tr[r.val]!
      let (i,j):=ed[q.val]!
      if nativeRowMask (a,b,c) (i,j) then
        nativeSquaredI s a b+nativeSquaredI s a c+nativeSquaredI s b c-2*nativeSquaredI s i j else 0 := by
  unfold areaMatrixI areaJac
  dsimp only
  rw [lookup_map tr _ r.val r.isLt]
  rcases ht:tr[r.val]! with ⟨a,b,c⟩
  simp only
  rw [lookup_map ed _ q.val q.isLt]
  rfl

/-- Entry-by-entry recovery of the already archived physical 10x10
area Jacobian from the three true rods of each area row. -/
theorem area_matrix_entry (s:List Nat) (r q:I10) :
    areaMatrixR s r q=
      let (a,b,c):=tr[r.val]!
      let e:=ed[q.val]!
      (if e=(a,b) then (nativeSquaredI s a c:ℝ)+(nativeSquaredI s b c:ℝ)-(nativeSquaredI s a b:ℝ) else 0)+
      (if e=(a,c) then (nativeSquaredI s a b:ℝ)+(nativeSquaredI s b c:ℝ)-(nativeSquaredI s a c:ℝ) else 0)+
      (if e=(b,c) then (nativeSquaredI s a b:ℝ)+(nativeSquaredI s a c:ℝ)-(nativeSquaredI s b c:ℝ) else 0) := by
  have hm:=native_slots r q
  rw [areaMatrixR,Matrix.map_apply,area_matrix_lookup]
  rcases ht:tr[r.val]! with ⟨a,b,c⟩
  rcases he:ed[q.val]! with ⟨i,j⟩
  simp only [ht,he] at hm ⊢
  obtain ⟨hm,hab,hbc⟩:=hm
  rw [hm]
  have habn:a≠b:=hab.ne
  have hbcn:b≠c:=hbc.ne
  have hcan:a≠c:=(lt_trans hab hbc).ne
  by_cases h1:(i,j)=(a,b)
  · have hi:i=a:=congrArg Prod.fst h1
    have hj:j=b:=congrArg Prod.snd h1
    subst i;subst j
    simp [habn,hbcn,hcan]
    push_cast
    ring
  · by_cases h2:(i,j)=(a,c)
    · have hi:i=a:=congrArg Prod.fst h2
      have hj:j=c:=congrArg Prod.snd h2
      subst i;subst j
      simp [habn,hbcn,hcan,Ne.symm hbcn]
      push_cast
      ring
    · by_cases h3:(i,j)=(b,c)
      · have hi:i=b:=congrArg Prod.fst h3
        have hj:j=c:=congrArg Prod.snd h3
        subst i;subst j
        simp [habn,hbcn,hcan,Ne.symm habn,Ne.symm hbcn]
        push_cast
        ring
      · simp [h1,h2,h3]

theorem native_area_row_dot (s:List Nat) (r:I10) (x:I10→ℝ) :
    (areaMatrixR s *ᵥ x) r=
      let (a,b,c):=tr[r.val]!
      324*((nativeSquaredR s a c+nativeSquaredR s b c-nativeSquaredR s a b)*edgeDir x a b+
       (nativeSquaredR s a b+nativeSquaredR s b c-nativeSquaredR s a c)*edgeDir x a c+
       (nativeSquaredR s a b+nativeSquaredR s a c-nativeSquaredR s b c)*edgeDir x b c) := by
  rcases he : tr[r.val]! with ⟨a,b,c⟩
  simp only [he]
  let A:=nativeSquaredR s a b
  let B:=nativeSquaredR s a c
  let C:=nativeSquaredR s b c
  calc
    _ = ∑ q:I10,324*((B+C-A)*(if ed[q.val]! = (a,b) then x q else 0)+
      (A+C-B)*(if ed[q.val]! = (a,c) then x q else 0)+
      (A+B-C)*(if ed[q.val]! = (b,c) then x q else 0)) := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro q hq
      change areaMatrixR s r q*x q=_
      rw [area_matrix_entry,he]
      dsimp only
      have e1 : ((nativeSquaredI s a c:ℝ)+(nativeSquaredI s b c:ℝ)-(nativeSquaredI s a b:ℝ))*x q =
          324*((B+C-A)*x q) := by dsimp [A,B,C,nativeSquaredR];ring
      have e2 : ((nativeSquaredI s a b:ℝ)+(nativeSquaredI s b c:ℝ)-(nativeSquaredI s a c:ℝ))*x q =
          324*((A+C-B)*x q) := by dsimp [A,B,C,nativeSquaredR];ring
      have e3 : ((nativeSquaredI s a b:ℝ)+(nativeSquaredI s a c:ℝ)-(nativeSquaredI s b c:ℝ))*x q =
          324*((A+B-C)*x q) := by dsimp [A,B,C,nativeSquaredR];ring
      simp only [add_mul,ite_mul,zero_mul,mul_add,mul_ite,mul_zero]
      rw [e1,e2,e3]

    _ = _ := by
      dsimp [A,B,C,edgeDir]
      rw [←Finset.mul_sum]
      simp only [Finset.sum_add_distrib,←Finset.mul_sum]

theorem actual_native_area_differential (s:List Nat) (cert:Cert)
    (hs:(s,cert)∈certificates) (r:I10) (x:I10→ℝ) :
    HasDerivAt (nativeAreaCurve s r x)
      ((areaMatrixR s *ᵥ x) r/
        (1296*Real.sqrt (let (a,b,c):=tr[r.val]!
          heronRad (nativeSquaredR s a b) (nativeSquaredR s a c) (nativeSquaredR s b c)))) 0 := by
  have hpos:=native_heron_rad_pos s cert hs r
  have hdot:=native_area_row_dot s r x
  rcases he : tr[r.val]! with ⟨a,b,c⟩
  simp [he] at hpos hdot ⊢
  unfold nativeAreaCurve
  rw [he,hdot]
  convert heron_area_deriv (nativeSquaredR s a b) (nativeSquaredR s a c) (nativeSquaredR s b c)
    (edgeDir x a b) (edgeDir x a c) (edgeDir x b c) hpos using 1
  field_simp [(Real.sqrt_pos.2 hpos).ne'] <;> ring

#print axioms actual_native_area_differential


/-- The actual differentiable physical map of the ten Heron areas has
zero tangent kernel on every old native simplex. -/
theorem actual_native_area_differential_kernel_zero
    (s:List Nat) (cert:Cert) (hs:(s,cert)∈certificates) (x:I10→ℝ)
    (h:∀ r,deriv (nativeAreaCurve s r x) 0=0) : x=0 := by
  apply native_area_jacobian_injective s cert hs
  change areaMatrixR s *ᵥ x=areaMatrixR s *ᵥ 0
  rw [Matrix.mulVec_zero]
  funext r
  have hd := (actual_native_area_differential s cert hs r x).deriv
  rw [h r] at hd
  have hp:=native_heron_rad_pos s cert hs r
  rcases he:tr[r.val]! with ⟨a,b,c⟩
  simp only [he] at hp hd
  have hn : (1296*Real.sqrt (heronRad (nativeSquaredR s a b) (nativeSquaredR s a c)
    (nativeSquaredR s b c)))≠0 := by positivity
  exact (div_eq_zero_iff.mp hd.symm).resolve_right hn
#print axioms actual_native_area_differential_kernel_zero
end
end LQG.Continuum.EPRLNativeAreaJacobian
