import Collatz.Ledger.HLScopeAdaptive

/-!
# Recovering the choices between two real affine maps

On a finite trajectory whose two increasing affine maps have distinct
fixed points and positive contraction ratios adding to one, the branch
sequence is eventually periodic. We prove this after affine normalization
to the interval [0,1].
-/

namespace CollatzConjecture.HLScopeDecoder

open Function

theorem before {α : Type} {Y : ℕ → α} (f : (Set.range Y).Finite)
    (back : ∀ i j, Y (i+1)=Y (j+1) → Y i=Y j) :
    ∃ i j : ℕ, i < j ∧ ∀ n, Y (i+n)=Y (j+n) := by
  classical
  let z (i : ℕ) : Set.range Y := ⟨Y i,i,rfl⟩
  let g (v : Set.range Y) := if h : ∃ i, z (i+1)=v then z h.choose else v
  have gh (i : ℕ) : g (z (i+1))=z i := by
    have h : ∃ j, z (j+1)=z (i+1) := ⟨i,rfl⟩
    unfold g
    rw [dite_eq_left h]
    exact Subtype.ext (back _ _ (congrArg Subtype.val h.choose_spec))
  have gi (i n : ℕ) : g^[n] (z (i+n))=z i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← Nat.add_assoc,iterate_succ_apply,gh,ih]
  have := f.to_subtype
  obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (g^[k] : Set.range Y → Set.range Y))
  have a (n : ℕ) : Y (i+n)=Y (j+n) := by
    apply congrArg Subtype.val (show z (i+n)=z (j+n) from ?_)
    rw [← gi (i+n) j,← gi (j+n) i,← show g^[i]=g^[j] from h,
      show i+n+j=j+n+i by omega]
  rcases lt_or_gt_of_ne ne with t|t
  · exact ⟨i,j,t,a⟩
  exact ⟨j,i,t,fun n => (a n).symm⟩

variable {a b : ℝ} {W V : ℕ → ℝ} {B : ℕ → Prop}

private theorem inside (ha : 0 < a) (hb : 0 < b) (s : a+b=1)
    (f : (Set.range W).Finite)
    (w : ∀ i, W (i+1)=a*W i ∨ W (i+1)=b*W i+a) :
    ∃ k : ℕ, 0 ≤ W k ∧ W k ≤ 1 := by
  obtain ⟨_,⟨k,rfl⟩,m⟩ := Set.exists_min_image _ (fun t => |2*t-1|) f
    (show (Set.range W).Nonempty from ⟨W 0,0,rfl⟩)
  have t : |2*W k-1| ≤ |2*W (k+1)-1| := m _ ⟨k+1,rfl⟩
  have p : b*W k=W k-a*W k := by linear_combination W k*s
  refine ⟨k,?_,?_⟩
  · by_contra! n
    rw [abs_of_neg (show 2*W k-1<0 by linarith)] at t
    apply (not_lt_of_ge t)
    rw [abs_lt]
    have x := mul_neg_of_pos_of_neg ha n
    have y := mul_neg_of_pos_of_neg hb n
    rcases w k with q|q <;> constructor <;> linarith
  by_contra! n
  rw [abs_of_pos (show 0<2*W k-1 by linarith)] at t
  apply (not_lt_of_ge t)
  rw [abs_lt]
  have x := mul_lt_mul_of_pos_left n ha
  have y := mul_lt_mul_of_pos_left n hb
  rcases w k with q|q <;> constructor <;> linarith

private theorem both (ha : 0 < a) (hb : 0 < b) (s : a+b=1)
    (f : (Set.range W).Finite)
    (w : ∀ i, B i ∧ W (i+1)=a*W i ∨ ¬ B i ∧ W (i+1)=b*W i+a) :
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
  have sep (i j : ℕ) : a*W (k+i) ≠ b*W (k+j)+a := by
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

theorem decode (ha : 0 < a) (hb : 0 < b) (s : a+b=1) (ne : a^2≠b)
    (f : (Set.range V).Finite)
    (v : ∀ i, B i ∧ V (i+1)=a*(V i-1) ∨ ¬ B i ∧ V (i+1)=b*V i-1) :
    ∃ i j : ℕ, i < j ∧ ∀ n, B (i+n) ↔ B (j+n) := by
  let W (i : ℕ) := (a*b*V i+a^2)/(a^2-b)
  have t : (Set.range W).Finite := by
    apply (f.image (fun z => (a*b*z+a^2)/(a^2-b))).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  apply both ha hb s t
  intro i
  have n := sub_ne_zero.mpr ne
  rcases v i with ⟨p,h⟩|⟨p,h⟩
  · refine Or.inl ⟨p,?_⟩
    unfold W
    rw [h]
    field_simp
    rw [show b = 1-a by linarith]
    ring
  refine Or.inr ⟨p,?_⟩
  unfold W
  rw [h]
  field_simp
  rw [show b = 1-a by linarith]
  ring

#print axioms before
#print axioms decode

end CollatzConjecture.HLScopeDecoder
