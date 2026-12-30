import LQG.SpinFoam.RepairCompactBoostHilbertBridge
noncomputable section
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset MeasureTheory Filter
open scoped ComplexConjugate Topology InnerProductSpace
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier
set_option maxHeartbeats 200000
open LQG.SpinFoam.Edge

def massVelocity (g:SU2)(t:ℝ):ℝ :=
  Real.exp t*normSq (g.val 0 0)-Real.exp (-t)*normSq (g.val 1 0)

lemma compactMass_pos_actual (g:SU2)(t:ℝ):0<compactMass g t:=by
  have h: normSq (g.val 0 0)+normSq (g.val 1 0)=1:=by
    simpa [ray,sizeSq] using ray_unit g
  unfold compactMass
  by_cases ha:0<normSq (g.val 0 0)
  · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) ha)
      (mul_nonneg (Real.exp_pos _).le (normSq_nonneg _))
  · have hb:0<normSq (g.val 1 0):=by linarith [normSq_nonneg (g.val 0 0)]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (Real.exp_pos _).le (normSq_nonneg _)) (mul_pos (Real.exp_pos _) hb)

lemma compactMass_deriv_all (g:SU2)(t:ℝ):
    HasDerivAt (compactMass g) (massVelocity g t) t:=by
  have h1:HasDerivAt (fun s=>Real.exp s*normSq (g.val 0 0))
     (Real.exp t*normSq (g.val 0 0)) t:=(Real.hasDerivAt_exp t).mul_const _
  have h2:HasDerivAt (fun s=>Real.exp (-s)*normSq (g.val 1 0))
      (-(Real.exp (-t)*normSq (g.val 1 0))) t:=by
    have hh:=((Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)).mul_const (normSq (g.val 1 0))
    convert hh using 1
    · funext u
      rfl
    · ring
  change HasDerivAt (fun s=>Real.exp s*normSq (g.val 0 0)+Real.exp (-s)*normSq (g.val 1 0))
    (Real.exp t*normSq (g.val 0 0)-Real.exp (-t)*normSq (g.val 1 0)) t
  rw [sub_eq_add_neg]
  exact h1.add h2

lemma compactMass_joint:Continuous (fun z:ℝ×SU2=>compactMass z.2 z.1):=by
  change Continuous (fun z:ℝ×SU2=>Real.exp z.1*normSq (entry (0,0) z.2)+
    Real.exp (-z.1)*normSq (entry (1,0) z.2))
  have h0:Continuous (fun z:ℝ×SU2=>entry (0,0) z.2):=(entry (0,0)).continuous.comp continuous_snd
  have h1:Continuous (fun z:ℝ×SU2=>entry (1,0) z.2):=(entry (1,0)).continuous.comp continuous_snd
  exact ((Real.continuous_exp.comp continuous_fst).mul (Complex.continuous_normSq.comp h0)).add
    ((Real.continuous_exp.comp continuous_fst.neg).mul (Complex.continuous_normSq.comp h1))

lemma massVelocity_joint:Continuous (fun z:ℝ×SU2=>massVelocity z.2 z.1):=by
  change Continuous (fun z:ℝ×SU2=>Real.exp z.1*normSq (entry (0,0) z.2)-
    Real.exp (-z.1)*normSq (entry (1,0) z.2))
  have h0:Continuous (fun z:ℝ×SU2=>entry (0,0) z.2):=(entry (0,0)).continuous.comp continuous_snd
  have h1:Continuous (fun z:ℝ×SU2=>entry (1,0) z.2):=(entry (1,0)).continuous.comp continuous_snd
  exact ((Real.continuous_exp.comp continuous_fst).mul (Complex.continuous_normSq.comp h0)).sub
    ((Real.continuous_exp.comp continuous_fst.neg).mul (Complex.continuous_normSq.comp h1))

def boostPower (l:ℕ)(p:ℝ):ℂ := Complex.I*(p:ℂ)-1-(l:ℂ)/2
def boostFactor (l:ℕ)(p t:ℝ)(g:SU2):ℂ :=
  Complex.exp ((Real.log (compactMass g t):ℂ)*boostPower l p)
def boostFactorVelocity (l:ℕ)(p t:ℝ)(g:SU2):ℂ :=
  boostFactor l p t g * (((massVelocity g t /compactMass g t:ℝ):ℂ)*boostPower l p)

lemma boostFactor_exact (l:ℕ)(p t:ℝ)(g:SU2):
    boostFactor l p t g=((compactMass g t:ℝ):ℂ)^boostPower l p:=by
  rw [boostFactor,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (compactMass_pos_actual g t).ne'),
    ←Complex.ofReal_log (compactMass_pos_actual g t).le]

lemma boostFactor_deriv_all (l:ℕ)(p t:ℝ)(g:SU2):
    HasDerivAt (fun s=>boostFactor l p s g) (boostFactorVelocity l p t g) t:=by
  have hd:HasDerivAt (fun s=>Real.log (compactMass g s))
      (massVelocity g t/compactMass g t) t:= (compactMass_deriv_all g t).log (compactMass_pos_actual g t).ne'
  have hdc:HasDerivAt (fun s=>((Real.log (compactMass g s):ℝ):ℂ)*boostPower l p)
      ((massVelocity g t/compactMass g t:ℝ)*boostPower l p) t:=hd.ofReal_comp.mul_const _
  exact hdc.cexp

def rawPoly (l:ℕ)(i j:I l)(t:ℝ)(g:SU2):ℂ :=
  ∑a:Lightlike.SU2.Str l,∑b:Lightlike.SU2.Str l,
    (conj (Lightlike.SU2.emb l a i)*Lightlike.SU2.emb l b j)*
    ((Real.exp (t*strSign l a b):ℝ):ℂ)*raw (fun k=>(a k,b k)) g

def rawPolyVelocity (l:ℕ)(i j:I l)(t:ℝ)(g:SU2):ℂ :=
  ∑a:Lightlike.SU2.Str l,∑b:Lightlike.SU2.Str l,
    (conj (Lightlike.SU2.emb l a i)*Lightlike.SU2.emb l b j)*
    (((Real.exp (t*strSign l a b)*strSign l a b:ℝ):ℂ))*raw (fun k=>(a k,b k)) g

lemma actual_exp_linear_deriv_all (σ t:ℝ):
    HasDerivAt (fun s:ℝ=>((Real.exp (s*σ):ℝ):ℂ)) ((Real.exp (t*σ)*σ:ℝ):ℂ) t:=by
  have h0:HasDerivAt (fun s:ℝ=>s*σ) σ t:=by simpa using (hasDerivAt_id t).mul_const σ
  exact ((Real.hasDerivAt_exp (t*σ)).comp t h0).ofReal_comp

lemma rawPoly_deriv_all (l:ℕ)(i j:I l)(t:ℝ)(g:SU2):
    HasDerivAt (fun s=>rawPoly l i j s g) (rawPolyVelocity l i j t g) t:=by
  unfold rawPoly rawPolyVelocity
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.fun_sum
  intro b _
  exact ((actual_exp_linear_deriv_all (strSign l a b) t).const_mul
      (conj (Lightlike.SU2.emb l a i)*Lightlike.SU2.emb l b j)).mul_const
      (raw (fun k=>(a k,b k)) g)

lemma rawPoly_joint (l:ℕ)(i j:I l):
    Continuous (fun z:ℝ×SU2=>rawPoly l i j z.1 z.2):=by
  unfold rawPoly
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  have hr:Continuous (fun z:ℝ×SU2=>raw (fun k=>(a k,b k)) z.2):=(raw _).continuous.comp continuous_snd
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_fst.mul continuous_const)))).mul hr

lemma rawPolyVelocity_joint (l:ℕ)(i j:I l):
    Continuous (fun z:ℝ×SU2=>rawPolyVelocity l i j z.1 z.2):=by
  unfold rawPolyVelocity
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  have hr:Continuous (fun z:ℝ×SU2=>raw (fun k=>(a k,b k)) z.2):=(raw _).continuous.comp continuous_snd
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    ((Real.continuous_exp.comp (continuous_fst.mul continuous_const)).mul continuous_const))).mul hr

lemma boostFactor_joint (l:ℕ)(p:ℝ):
    Continuous (fun z:ℝ×SU2=>boostFactor l p z.1 z.2):=by
  unfold boostFactor
  have hlog:=compactMass_joint.log (fun z=> (compactMass_pos_actual z.2 z.1).ne')
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hlog).mul continuous_const)

lemma boostFactorVelocity_joint (l:ℕ)(p:ℝ):
    Continuous (fun z:ℝ×SU2=>boostFactorVelocity l p z.1 z.2):=by
  unfold boostFactorVelocity
  have hv:=massVelocity_joint.div₀ compactMass_joint (fun z=> (compactMass_pos_actual z.2 z.1).ne')
  exact (boostFactor_joint l p).mul ((Complex.continuous_ofReal.comp hv).mul continuous_const)

def physicalBoostJoint (l:ℕ)(p:ℝ)(i j:I l):C(ℝ×SU2,ℂ) :=
  ⟨_,(boostFactor_joint l p).mul (rawPoly_joint l i j)⟩

def physicalBoostVelocityJoint (l:ℕ)(p:ℝ)(i j:I l):C(ℝ×SU2,ℂ) :=
  ⟨_,((boostFactorVelocity_joint l p).mul (rawPoly_joint l i j)).add
      ((boostFactor_joint l p).mul (rawPolyVelocity_joint l i j))⟩

def physicalBoostFunction (l:ℕ)(p:ℝ)(i j:I l)(t:ℝ):FunSpace :=
  (physicalBoostJoint l p i j).curry t
def physicalBoostVelocity (l:ℕ)(p:ℝ)(i j:I l)(t:ℝ):FunSpace :=
  (physicalBoostVelocityJoint l p i j).curry t

theorem physicalBoostFunction_exact (l:ℕ)(p:ℝ)(i j:I l)(t:ℝ)(g:SU2):
    physicalBoostFunction l p i j t g=
      ((compactMass g t:ℝ):ℂ)^boostPower l p*Lightlike.SU2.spinMat l (rawBoost g t) i j:=by
  change boostFactor l p t g*rawPoly l i j t g=_
  rw [boostFactor_exact,rawBoost_spinMat_expansion]
  rfl

theorem actual_physicalBoost_hilbert_deriv (l:ℕ)(p:ℝ)(i j:I l)(t:ℝ):
    HasDerivAt (fun s=>embedding (physicalBoostFunction l p i j s))
      (embedding (physicalBoostVelocity l p i j t)) t:=by
  apply actual_compact_hilbert_deriv
  · exact (physicalBoostVelocityJoint l p i j).continuous
  · intro s g
    exact (boostFactor_deriv_all l p s g).mul (rawPoly_deriv_all l i j s g)

#print axioms actual_physicalBoost_hilbert_deriv

end LQG.SpinFoam.CompactBoostDerivative
