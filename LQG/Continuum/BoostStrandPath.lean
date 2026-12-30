import LQG.Continuum.BoostPhysicalJets
/-! Exact calculus of composed one-parameter physical strand amplitudes.
Multiplication convolves actual twice differentiated functions; when the
zero-field value is one, the second cumulant is additive. -/
noncomputable section
open Complex
namespace LQG.Continuum.BoostJet
structure Path where
  val:ℝ→ℂ
  v:ℝ→ℂ
  a:ℝ→ℂ
  d:∀r,HasDerivAt val (v r) r
  dd:∀r,HasDerivAt v (a r) r
namespace Path
def combine (P Q:Path):Path where
  val r:=P.val r*Q.val r
  v r:=P.v r*Q.val r+P.val r*Q.v r
  a r:=P.a r*Q.val r+2*P.v r*Q.v r+P.val r*Q.a r
  d r:=(P.d r).mul (Q.d r)
  dd r:=by convert ((P.dd r).mul (Q.d r)).add ((P.d r).mul (Q.dd r)) using 1 <;> first | rfl |ring
def scaled (P:Path) (x:ℝ):Path where
  val r:=P.val (x*r)
  v r:=(x:ℂ)*P.v (x*r)
  a r:=(x:ℂ)^2*P.a (x*r)
  d r:=by
    have h:HasDerivAt (fun t:ℝ=>x*t) x r:=by simpa using! (hasDerivAt_id r).const_mul x
    simpa [Complex.real_smul,Function.comp_def] using (P.d (x*r)).scomp r h
  dd r:=by
    have h:HasDerivAt (fun t:ℝ=>x*t) x r:=by simpa using! (hasDerivAt_id r).const_mul x
    convert ((P.dd (x*r)).scomp r h).const_mul (x:ℂ) using 1 <;> first |rfl| (simp [Complex.real_smul];ring)
def phase (c:ℂ):Path where
  val r:=Complex.exp (c*(r:ℂ))
  v r:=c*Complex.exp (c*(r:ℂ))
  a r:=c^2*Complex.exp (c*(r:ℂ))
  d r:=by
    have h:=((hasDerivAt_id r).ofReal_comp.const_mul c).cexp;simpa [mul_comm] using h
  dd r:=by
    have h:=(((hasDerivAt_id r).ofReal_comp.const_mul c).cexp).const_mul c
    convert h using 1 <;> first | rfl | (simp;ring)
def cumul (P:Path):ℂ:=P.a 0-(P.v 0)^2
theorem cumul_combine (P Q:Path) (hp:P.val 0=1) (hq:Q.val 0=1):
    (combine P Q).cumul=P.cumul+Q.cumul:=by simp [cumul,combine,hp,hq];ring
theorem cumul_scaled (P:Path) (x:ℝ):(scaled P x).cumul=(x:ℂ)^2*P.cumul:=by simp [cumul,scaled];ring
theorem cumul_phase (c:ℂ):(phase c).cumul=0:=by simp [cumul,phase]
end Path
def corner {n k:ℕ} (hn:0<n) (hk:k≤n) (g:ℝ):Path where
  val r:=transfer g r n k
  v r:=velocity g r n k
  a r:=accel g r n k
  d r:=(true_jets hn hk g r).1
  dd r:=(true_jets hn hk g r).2
def strandPath {n k:ℕ} (hn:0<n)(hk:k≤n)(g theta:ℝ):List ℝ→Path
  | []=>Path.phase (Complex.I*((n:ℂ)/2-k)*(theta:ℂ))
  | x::xs=>Path.combine (Path.scaled (corner hn hk g) x) (strandPath hn hk g theta xs)
theorem strand_data {n k:ℕ} (hn:0<n) (hk:k≤n) (g theta:ℝ) (xs:List ℝ):
    (strandPath hn hk g theta xs).val 0=1 ∧
    (strandPath hn hk g theta xs).v 0=I*((n:ℂ)/2-k)*(theta+g*xs.sum:ℝ) ∧
    (strandPath hn hk g theta xs).cumul= -(leakage n k g:ℂ)*((xs.map (fun x=>x^2)).sum:ℝ):=by
  induction xs with
  | nil=>simp [strandPath,Path.phase,Path.cumul]
  | cons x xs ih=>
    have ha:(Path.scaled (corner hn hk g) x).val 0=1:=by simp [Path.scaled,corner,at_identity hn hk]
    have hc:(corner hn hk g).cumul= -(leakage n k g:ℂ):=quadratic_loss hk g
    rw [strandPath];refine ⟨by simp [Path.combine,ha,ih.1],?_,?_⟩
    · simp only [Path.combine,ha,ih.1,ih.2.1];simp [Path.scaled,corner,slope hk];push_cast;ring
    · rw [Path.cumul_combine _ _ ha ih.1,Path.cumul_scaled,hc,ih.2.2];simp;push_cast;ring
#print axioms strand_data
end LQG.Continuum.BoostJet
