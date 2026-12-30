import LQG.Canonical.ADMChristoffelJet

/-! Linearize the actually computed three-dimensional Riemann tensor,
Ricci tensor and scalar, not an independent linearized curvature ansatz.
The base spatial metric is Euclidean; B and its two spatial derivatives
are arbitrary. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike
noncomputable section
set_option backward.isDefEq.respectTransparency false

def linR (B:Tensor) (r j a b:Coord) (x:V3) :=
  (1/2:ℝ)*pd a (delta B r b j) x - (1/2:ℝ)*pd b (delta B r a j) x

theorem Rjet (B:Tensor) (hb:regular B) (r j a b:Coord) (x:V3) :
    HasDerivAt (fun s=>Vendor.Lightlike.riemann (curve B s) r j a b x) (linR B r j a b x) 0 := by
  let C:=fun (i j k:Coord) (s:ℝ)=>Vendor.Lightlike.christoffel (curve B s) i j k x
  have h (i j k:Coord):HasDerivAt (C i j k) ((1/2:ℝ)*delta B i j k x) 0 := cp_derivative B hb i j k x
  have e (i j k:Coord):C i j k 0=0 := by
    change Vendor.Lightlike.christoffel (curve B 0) i j k x=0
    rw [christoffel_factor B hb,zero_mul]
  have cross (l:Coord) : HasDerivAt (fun s=>C r a l s*C l b j s-C r b l s*C l a j s) 0 0 := by
    simpa only [e,mul_zero,zero_mul,zero_add,sub_self] using ((h r a l).fun_mul (h l b j)).fun_sub ((h r b l).fun_mul (h l a j))
  have cs : HasDerivAt (fun s=>∑ l,(C r a l s*C l b j s-C r b l s*C l a j s)) 0 0 := by
    simpa using (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>cross l))
  simpa only [Vendor.Lightlike.riemann,C,linR,zero_add,add_zero] using ((partial_christoffel B hb r b j a x).fun_sub
      (partial_christoffel B hb r a j b x)).fun_add cs

theorem Ricjet (B:Tensor) (hb:regular B) (i j:Coord) (x:V3) :
    HasDerivAt (fun s=>Vendor.Lightlike.ricci (curve B s) i j x) (∑r,linR B r i r j x) 0 :=
  HasDerivAt.fun_sum (u:=Finset.univ) (fun r _=>Rjet B hb r i r j x)

theorem scalarJet (B:Tensor) (hb:regular B) (x:V3) :
    HasDerivAt (fun s=>Vendor.Lightlike.scalarCurvature (curve B s) x)
      (∑ i,∑r,linR B r i r i x) 0 := by
  have z (i j:Coord): Vendor.Lightlike.ricci (curve B 0) i j x=0 := by
    have e:curve B 0=(fun _:V3=>(1:M3)) := funext (curve_zero B)
    simp [Vendor.Lightlike.ricci,e,Vendor.Lightlike.riemann_const]
  have coeff (i j:Coord): DifferentiableAt ℝ (fun s:ℝ=>invG B i j (s,x)) 0 :=
    ((inv_regular B hb x i j).differentiableAt (by norm_num)).comp (f:=fun s:ℝ=>(s,x)) (0:ℝ) (differentiableAt_id.prodMk (differentiableAt_const x))
  have u (i j:Coord):HasDerivAt (fun s=>invG B i j (s,x)*Vendor.Lightlike.ricci (curve B s) i j x)
      ((1:M3) i j*(∑r,linR B r i r j x)) 0 := by
    simpa [z,invG,curve_zero] using (coeff i j).hasDerivAt.fun_mul (Ricjet B hb i j x)
  have sumId (i:Coord) (f:V3) : (∑j,(1:M3) i j *f j)=f i := congrFun (Matrix.one_mulVec f) i
  have a := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>u i j))
  simp_rw [sumId] at a
  simpa only [Vendor.Lightlike.scalarCurvature,invG] using a

def d2 (f:V3→ℝ) (a b:Coord) (x:V3) := pd a (pd b f) x
def linearScalar (B:Tensor) (x:V3) := ∑a,∑b,
  (d2 (fun y=>B y a b) a b x-d2 (fun y=>B y b b) a a x)

private theorem partial_reg (B:Tensor) (hb:regular B) (a i j:Coord) :
    Differentiable ℝ (pd a (fun y=>B y i j)) :=
  ((hb i j).fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) |>.clm_apply (differentiable_const _)

theorem lin_contract (B:Tensor) (hb:regular B) (x:V3) :
    (∑i,∑r,linR B r i r i x)=linearScalar B x := by
  have eval (u i j k:Coord) : pd u (delta B i j k) x=
      d2 (fun y=>B y i k) u j x+d2 (fun y=>B y i j) u k x-d2 (fun y=>B y j k) u i x := by
    let f:=pd j (fun y=>B y i k)
    let g:=pd k (fun y=>B y i j)
    let l:=pd i (fun y=>B y j k)
    have hf:DifferentiableAt ℝ f x:=partial_reg B hb _ _ _ x
    have hg:DifferentiableAt ℝ g x:=partial_reg B hb _ _ _ x
    have hl:DifferentiableAt ℝ l x:=partial_reg B hb _ _ _ x
    have hfg:DifferentiableAt ℝ (fun y=>f y+g y) x:=hf.add hg
    change fderiv ℝ (fun y=>f y+g y-l y) x _=_
    rw [fderiv_fun_sub hfg hl,fderiv_fun_add hf hg]; rfl
  simp only [linR,eval,linearScalar,Fin.sum_univ_three]; ring

theorem geometric_linearization (B:Tensor) (hb:regular B) (x:V3) :
    HasDerivAt (fun s=>Vendor.Lightlike.scalarCurvature (curve B s) x) (linearScalar B x) 0 := by
  rw [←lin_contract B hb x]; exact scalarJet B hb x

#print axioms geometric_linearization
end
end LQG.Canonical.ADMVariation
