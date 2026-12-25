import Collatz.Ledger.HLScopeRenewal

/-! # Decoding a separated pair of arbitrary affine real contractions -/

namespace CollatzConjecture.HLScopeSeparate

open Function HLScopeDecoder

variable {a b : ℝ} {W V : ℕ → ℝ} {B : ℕ → Prop}

private theorem inside (ha : 0 < a) (hb : 0 < b) (s : a+b≤1)
    (f : (Set.range W).Finite)
    (w : ∀ i, W (i+1)=a*W i ∨ W (i+1)=b*W i+(1-b)) :
    ∃ k : ℕ, 0 ≤ W k ∧ W k ≤ 1 := by
  obtain ⟨_,⟨k,rfl⟩,m⟩ := Set.exists_min_image _ (fun t => |2*t-1|) f
    (show (Set.range W).Nonempty from ⟨W 0,0,rfl⟩)
  have t : |2*W k-1| ≤ |2*W (k+1)-1| := m _ ⟨k+1,rfl⟩
  have ua : a < 1 := by linarith
  have ub : b < 1 := by linarith
  refine ⟨k,?_,?_⟩
  · by_contra! n
    rw [abs_of_neg (show 2*W k-1<0 by linarith)] at t
    apply (not_lt_of_ge t)
    rw [abs_lt]
    have x := mul_neg_of_pos_of_neg ha n
    have y := mul_neg_of_pos_of_neg hb n
    have j := mul_lt_mul_of_neg_right ua n
    have l := mul_lt_mul_of_neg_right ub n
    rcases w k with q|q <;> constructor <;> linarith
  by_contra! n
  rw [abs_of_pos (show 0<2*W k-1 by linarith)] at t
  apply (not_lt_of_ge t)
  rw [abs_lt]
  have x := mul_lt_mul_of_pos_left n ha
  have y := mul_lt_mul_of_pos_left n hb
  have j := mul_pos (sub_pos.mpr ua) (sub_pos.mpr n)
  have l := mul_pos (sub_pos.mpr ub) (sub_pos.mpr n)
  rcases w k with q|q <;> constructor <;> linarith

private theorem both (ha : 0 < a) (hb : 0 < b) (s : a+b≤1)
    (f : (Set.range W).Finite)
    (w : ∀ i, B i ∧ W (i+1)=a*W i ∨ ¬ B i ∧ W (i+1)=b*W i+(1-b)) :
    ∃ i j : ℕ, i < j ∧ ∀ n, B (i+n) ↔ B (j+n) := by
  obtain ⟨k,g,u⟩ := inside ha hb s f (fun i => (w i).imp And.right And.right)
  have bound (n : ℕ) : 0 ≤ W (k+n) ∧ W (k+n) ≤ 1 ∧
      (W k < 1 → W (k+n) < 1) ∧ (0 < W k → 0 < W (k+n)) := by
    induction n with
    | zero => exact ⟨g,u,id,id⟩
    | succ n ih =>
      rw [← Nat.add_assoc k n 1]
      obtain ⟨l,r,h,j⟩ := ih
      rcases w (k+n) with ⟨_,q⟩|⟨_,q⟩
      · have x := mul_nonneg ha.le l
        have y := mul_le_mul_of_nonneg_left r ha.le
        refine ⟨by linarith,by linarith,fun _ => by linarith,fun t => ?_⟩
        rw [q]
        exact mul_pos ha (j t)
      have x := mul_nonneg hb.le l
      have y := mul_le_mul_of_nonneg_left r hb.le
      refine ⟨by linarith,by linarith,fun t => ?_,fun _ => by linarith⟩
      linarith [mul_lt_mul_of_pos_left (h t) hb]
  have sep (i j : ℕ) : a*W (k+i) ≠ b*W (k+j)+(1-b) := by
    obtain ⟨_,r,h,_⟩ := bound i
    obtain ⟨l,_,_,t⟩ := bound j
    rcases lt_or_ge (W k) 1 with u0|u0
    · linarith [mul_lt_mul_of_pos_left (h u0) ha,mul_nonneg hb.le l]
    linarith [mul_le_mul_of_nonneg_left r ha.le,mul_pos hb (t (by linarith))]
  have prev (i j : ℕ) (eq : W (k+(i+1))=W (k+(j+1))) :
      W (k+i)=W (k+j) ∧ (B (k+i) ↔ B (k+j)) := by
    rw [← Nat.add_assoc k i 1,← Nat.add_assoc k j 1] at eq
    rcases w (k+i) with ⟨p,r⟩|⟨p,r⟩ <;> rcases w (k+j) with ⟨q,t⟩|⟨q,t⟩ <;>
      rw [r,t] at eq
    · exact ⟨mul_left_cancel₀ ha.ne' eq,iff_of_true p q⟩
    · exact (sep i j eq).elim
    · exact (sep j i eq.symm).elim
    exact ⟨mul_left_cancel₀ hb.ne' (add_right_cancel eq),iff_of_false p q⟩
  have fin : (Set.range (fun n => W (k+n))).Finite := by
    apply f.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨k+i,rfl⟩
  obtain ⟨i,j,lt,z⟩ := before fin (fun i j eq => (prev i j eq).1)
  refine ⟨k+i,k+j,by omega,fun n => ?_⟩
  rw [Nat.add_assoc k i n,Nat.add_assoc k j n]
  exact (prev (i+n) (j+n) (by simpa only [Nat.add_assoc] using z (n+1))).2

theorem decode {F G : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b) (s : a+b≤1)
    (df : ∀ x y, F x-F y=a*(x-y)) (dg : ∀ x y, G x-G y=b*(x-y))
    (ne : ∀ p, F p=p → G p≠p)
    (f : (Set.range V).Finite)
    (v : ∀ i, B i ∧ V (i+1)=F (V i) ∨ ¬ B i ∧ V (i+1)=G (V i)) :
    ∃ i j : ℕ, i < j ∧ ∀ n, B (i+n) ↔ B (j+n) := by
  let p := F 0/(1-a)
  let q := G 0/(1-b)
  have fp : F p=p := by
    have h : p*(1-a)=F 0 := div_mul_cancel₀ _ (by linarith)
    linarith only [df p 0,h]
  have gq : G q=q := by
    have h : q*(1-b)=G 0 := div_mul_cancel₀ _ (by linarith)
    linarith only [dg q 0,h]
  have h : q-p≠0 := sub_ne_zero.mpr (fun t => ne p fp (t ▸ gq))
  let W (i : ℕ) := (V i-p)/(q-p)
  have t : (Set.range W).Finite := by
    apply (f.image (fun z => (z-p)/(q-p))).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  apply both ha hb s t
  intro i
  rcases v i with ⟨j,v0⟩|⟨j,v0⟩
  · refine Or.inl ⟨j,?_⟩
    have k := df (V i) p
    rw [fp] at k
    unfold W
    rw [v0,k,mul_div_assoc]
  refine Or.inr ⟨j,?_⟩
  have k := dg (V i) q
  rw [gq] at k
  unfold W
  rw [v0]
  field_simp
  linear_combination k

def step (p x : ℝ) : ℝ := p*(x-1)

theorem step_diff (p : ℝ) (k : ℕ) (x y : ℝ) :
    (step p)^[k] x-(step p)^[k] y=p^k*(x-y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ']
    simp only [step] at *
    linear_combination p*ih

theorem bands {p q : ℝ} (k : ℕ) (pos : 0 < p) (lt : p < q)
    (s : q*p^k + q*p^(k+1) ≤ 1)
    (f : (Set.range V).Finite)
    (v : ∀ i, B i ∧ V (i+1)=step q ((step p)^[k] (V i)) ∨
      ¬B i ∧ V (i+1)=step q ((step p)^[k+1] (V i))) :
    ∃ i j : ℕ, i < j ∧ ∀ n, B (i+n) ↔ B (j+n) := by
  let C (j : ℕ) (x : ℝ) := step q ((step p)^[j] x)
  have diff (j : ℕ) (x y : ℝ) : C j x-C j y=q*p^j*(x-y) := by
    unfold C
    rw [show ∀ a b, step q a-step q b=q*(a-b) from fun _ _ => by unfold step; ring,
      step_diff,mul_assoc]
  have pq := pos.trans lt
  apply decode (by positivity) (by positivity) s (diff k) (diff (k+1)) _ f v
  intro x t u
  have h : C k (step p x)=x := by
    change C (k+1) x=x at u
    unfold C at *
    rwa [iterate_succ_apply] at u
  have r := diff k (step p x) x
  rw [h,t,sub_self] at r
  have same : step p x=x := sub_eq_zero.mp
    ((mul_eq_zero.mp r.symm).resolve_left (by positivity))
  have w : step q x=x := by
    unfold C at t
    rwa [iterate_fixed same] at t
  unfold step at same w
  have d : (q-p)*(x-1)=0 := by linarith
  have b : x=1 := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (sub_pos.mpr lt).ne')
  rw [b] at same
  norm_num at same

#print axioms decode
#print axioms bands

end CollatzConjecture.HLScopeSeparate
