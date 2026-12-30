import LQG.Continuum.BoostSuppression
import LQG.Continuum.BoostCoherentBound
/-! At least one nonzero physical Cartan boost inside any word implies
a strict half-spin operator contraction independently of every other
insertion, orientation, spin-connection phase, and real Immirzi label. -/
noncomputable section
open Matrix Complex Finset
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff
def capR (R:ℝ):ℝ:=1-(2/3)*repel (R/2)
theorem cap_range (R:ℝ):0<capR R ∧ capR R ≤ 1:=by
  obtain ⟨a,b⟩:=repel_range (R/2);unfold capR;constructor <;>linarith
theorem cap_strict {R:ℝ}(h:R≠0):capR R<1:=by
  have p:=repel_pos (div_ne_zero h (by norm_num: (2:ℝ)≠0));unfold capR;linarith
def scaledContr {n:ℕ}(A:Small n)(c:ℝ):Prop:=∃B:Small n,Contraction B ∧ A=(c:ℂ) • B
theorem scaled_left {n:ℕ}{A B:Small n}{c:ℝ}(h:Contraction A)(k:scaledContr B c):scaledContr (A*B) c:=by
  obtain ⟨T,t,rfl⟩:=k;exact ⟨A*T,product_contract h t,Matrix.mul_smul ..⟩
theorem scaled_right {n:ℕ}{A B:Small n}{c:ℝ}(h:scaledContr A c)(k:Contraction B):scaledContr (A*B) c:=by
  obtain ⟨T,t,rfl⟩:=h;exact ⟨T*B,product_contract t k,Matrix.smul_mul ..⟩
theorem scaled_diag {n:ℕ}(d:Fin (n+1)→ℂ){c:ℝ}(hc:0<c)(h:∀i,‖d i‖ ≤ c):scaledContr (diagonal d) c:=by
  let w:=fun i=>d i/(c:ℂ)
  refine ⟨diagonal w,diagonal_contract _ (fun i=>?_ ),?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le];exact (div_le_one hc).mpr (h i)
  · rw [←Matrix.diagonal_smul];congr 1;funext i;change d i=(c:ℂ)*(d i/(c:ℂ));field_simp [show (c:ℂ)≠0 by exact_mod_cast hc.ne']
theorem strict_insert (s:Insertion)(hb:s.boost=true)(r g:ℝ):
    scaledContr ((s.matrixPath (n:=1) (by decide) g).val r) (capR (s.x*r)):=by
  obtain ⟨h,h'⟩:=s.spin_unit 1
  apply scaled_right _ (unitary_contract _ (by simpa using h))
  apply scaled_left (unitary_contract _ h')
  apply scaled_diag _ (cap_range _).1
  intro k;change ‖(s.single (n:=1) (by decide) g k).val r‖ ≤ _
  simp only [Insertion.single,hb,↓reduceIte,Path.scaled,corner]
  rw [actual (by decide)];exact spin_half_uniform (Nat.lt_succ_iff.mp k.isLt) _ _
theorem strict_word (s:Insertion)(hb:s.boost=true)(r g:ℝ)(xs:List Insertion)(hs:s∈xs):
    scaledContr ((matrixWord (n:=1) (by decide) g xs).val r) (capR (s.x*r)):=by
  induction xs with
  | nil=>simp at hs
  | cons a xs ih=>
    rcases List.mem_cons.mp hs with he|ht
    · subst a;exact scaled_right (strict_insert s hb r g) (word_contract _ _ _ _)
    · exact scaled_left (inserted_contract a _ _ _) (ih ht)
theorem strict_strand (s:Insertion)(hb:s.boost=true)(r g:ℝ)(xs:List Insertion)(hs:s∈xs):
    ‖strandShape 0 g xs r‖ ≤ capR (s.x*r):=by
  obtain ⟨T,hT,eq⟩:=strict_word s hb r g xs hs
  change ‖((matrixWord (n:=1) (by decide) g xs).val r).trace/((1:ℂ)+1)‖ ≤ _
  rw [eq,trace_smul,smul_eq_mul,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cap_range _).1.le]
  exact (mul_le_mul_of_nonneg_left (normalized_trace_le T hT) (cap_range _).1.le).trans_eq (mul_one _)
#print axioms strict_strand
end LQG.Continuum.BoostJet
