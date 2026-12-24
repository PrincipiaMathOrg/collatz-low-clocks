import Collatz.Community.Ledger.SymbolicCombinedCompactNow
namespace CollatzConjecture.SymbolicSurvivalDirectNow
open SymbolicAffineFairBits SymbolicCombinedCompactNow
open Classical
noncomputable section
set_option maxHeartbeats 5000000
def surv (stop : State → Prop) : ℕ → State → ℝ
  | 0,s => if stop s then 0 else 1
  | n+1,s => if stop s then 0 else (surv stop n (next s false)+surv stop n (next s true))/2
theorem surv_bounds (stop : State → Prop) (n : ℕ) (s : State) :
    0 ≤ surv stop n s ∧ surv stop n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [surv]; split <;> norm_num
  | succ n ih =>
    simp only [surv]
    split
    · norm_num
    · have h0 := ih (next s false)
      have h1 := ih (next s true)
      constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]
theorem surv_le_cap (stop : State → Prop) (n : ℕ) (s : State) :
    (n:ℝ)*surv stop n s ≤ cap stop n s := by
  induction n generalizing s with
  | zero => simp [cap]
  | succ n ih =>
    by_cases hs : stop s
    · simp [surv,cap,hs]
    · have h0 := ih (next s false)
      have h1 := ih (next s true)
      have h2 := (surv_bounds stop n (next s false)).2
      have h3 := (surv_bounds stop n (next s true)).2
      simp only [surv,cap,hs,if_false,Nat.cast_succ]
      linarith
theorem surv_antitone_stop (a b : State → Prop) (hn : ∀ s, a s → b s) (n : ℕ) (s : State) :
    surv b n s ≤ surv a n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : b s
    · simp only [surv,h,if_true]; exact (surv_bounds a 0 s).1
    · simp [surv,h,show ¬a s from fun ha => h (hn s ha)]
  | succ n ih =>
    by_cases h : b s
    · change (if b s then 0 else _) ≤ _
      rw [if_pos h]
      exact (surv_bounds a (n+1) s).1
    · have ha : ¬a s := fun ha => h (hn s ha)
      simp only [surv,h,ha,if_false]
      linarith [ih (next s false),ih (next s true)]
def firstZero (s : State) : Prop := s.1=0
def absorb (s : State) : Prop := s=(0,0)
def L (n : ℕ) (x : ℝ) : ℝ := x/Real.sqrt (x^2+3*(n:ℝ)+1)
private theorem pos_rad (n : ℕ) (x : ℝ) : 0<x^2+3*(n:ℝ)+1 := by positivity
private theorem L_time (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : L (n+1) x ≤ L n x := by
  unfold L
  apply div_le_div_of_nonneg_left hx (Real.sqrt_pos.2 (pos_rad n x))
  apply Real.sqrt_le_sqrt
  push_cast
  linarith
private theorem L_zero_le_one (x : ℝ) (hx : 0 ≤ x) : L 0 x ≤ 1 := by
  unfold L
  have hpos := pos_rad 0 x
  apply (div_le_iff₀ (Real.sqrt_pos.2 hpos)).2
  rw [one_mul]
  by_contra! hh
  have h := mul_pos (sub_pos.mpr hh) (show 0<x+Real.sqrt (x^2+3*((0:ℕ):ℝ)+1) by positivity)
  nlinarith [Real.sq_sqrt hpos.le]
private theorem tangent (X B : ℝ) (hX : 0<X) (hB : 0<B) :
    (3*B-X)/(2*B*Real.sqrt B) ≤ 1/Real.sqrt X := by
  have hx := Real.sq_sqrt hX.le
  have hb := Real.sq_sqrt hB.le
  apply (div_le_div_iff₀ (by positivity : 0<2*B*Real.sqrt B) (Real.sqrt_pos.2 hX)).2
  have h := mul_nonneg (sq_nonneg (Real.sqrt X-Real.sqrt B))
    (show 0 ≤ Real.sqrt X+2*Real.sqrt B by positivity)
  have he : (Real.sqrt X-Real.sqrt B)^2*(Real.sqrt X+2*Real.sqrt B)=
      X*Real.sqrt X-3*B*Real.sqrt X+2*B*Real.sqrt B := by
    linear_combination Real.sqrt X * hx + (2 * Real.sqrt B - 3 * Real.sqrt X) * hb
  rw [he] at h
  linarith
theorem L_jump (n : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    L (n+1) x ≤ (L n (x-1)+L n (x+1))/2 := by
  let X0 := (x-1)^2+3*(n:ℝ)+1
  let X1 := (x+1)^2+3*(n:ℝ)+1
  let B := x^2+3*((n+1:ℕ):ℝ)+1
  have hB : 0<B := pos_rad (n+1) x
  have h0 : 0<X0 := pos_rad n (x-1)
  have h1 : 0<X1 := pos_rad n (x+1)
  have hB' : (x-1)*(3*B-X0)+(x+1)*(3*B-X1)=4*x*B := by
    dsimp [B,X0,X1]
    push_cast
    ring
  have t0 := mul_le_mul_of_nonneg_left (tangent X0 B h0 hB) (show 0 ≤ x-1 by linarith)
  have t1 := mul_le_mul_of_nonneg_left (tangent X1 B h1 hB) (show 0 ≤ x+1 by linarith)
  have he : (x-1)*((3*B-X0)/(2*B*Real.sqrt B))+
      (x+1)*((3*B-X1)/(2*B*Real.sqrt B))=2*(x/Real.sqrt B) := by
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,hB']
    have hn : Real.sqrt B≠0 := ne_of_gt (Real.sqrt_pos.2 hB)
    field_simp [ne_of_gt hB,hn]
    <;> ring
  change x/Real.sqrt B ≤ ((x-1)/Real.sqrt X0+(x+1)/Real.sqrt X1)/2
  rw [mul_one_div] at t0 t1
  linarith
theorem first_zero_lower (n : ℕ) (s : State) :
    L n (s.1:ℝ) ≤ surv firstZero n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : s.1=0
    · simp [L,surv,firstZero,h]
    · simpa [surv,firstZero,h] using L_zero_le_one (s.1:ℝ) (by positivity)
  | succ n ih =>
    rcases s with ⟨q,e⟩
    by_cases hq : q=0
    · simp [L,surv,firstZero,hq]
    · have hqpos : 1 ≤ q := by omega
      have hqR : (1:ℝ) ≤ q := by exact_mod_cast hqpos
      have h0 := ih (next (q,e) false)
      have h1 := ih (next (q,e) true)
      have hn : ¬firstZero (q,e) := hq
      simp only [surv,hn,if_false]
      by_cases he : e%2=0
      · have hq0 : (next (q,e) false).1=q := by simp [next,he]
        have hq1 : (next (q,e) true).1=q := by simp [next,he]
        rw [hq0] at h0
        rw [hq1] at h1
        have ht := L_time n (q:ℝ) (by positivity)
        linarith
      · have hq0 : (next (q,e) false).1=q+1 := by simp [next,he,hq]
        have hq1 : (next (q,e) true).1=q-1 := by simp [next,he,hq]
        rw [hq0,Nat.cast_add,Nat.cast_one] at h0
        rw [hq1,Nat.cast_sub hqpos,Nat.cast_one] at h1
        have ht := L_jump n (q:ℝ) hqR
        linarith
theorem absorbed_lower_positive_gap (n : ℕ) (s : State) :
    L n (s.1:ℝ) ≤ surv absorb n s := by
  apply (first_zero_lower n s).trans
  apply surv_antitone_stop absorb firstZero
  intro t ht
  have h : t=(0,0) := ht
  simp [firstZero,h]
private theorem denom_pos (n : ℕ) : 0<3*(n:ℝ)+2 := by positivity
private theorem lower_time (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    c/Real.sqrt (3*((n+1:ℕ):ℝ)+2) ≤ c/Real.sqrt (3*(n:ℝ)+2) := by
  apply div_le_div_of_nonneg_left hc (Real.sqrt_pos.2 (denom_pos n))
  apply Real.sqrt_le_sqrt
  push_cast
  linarith
private theorem lower_base (c : ℝ) (hc : c ≤ 1) : c/Real.sqrt (3*((0:ℕ):ℝ)+2) ≤ 1 := by
  have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 3*((0:ℕ):ℝ)+2 by norm_num)
  apply (div_le_iff₀ (Real.sqrt_pos.2 (denom_pos 0))).2
  norm_num only [Real.sqrt_one,one_mul] at h ⊢
  linarith
private theorem branch_lower (e : ℤ) (he : e≠0) (H : ℕ) :
    surv absorb H (next (0,e) false)/2 ≤ surv absorb (H+1) (0,e) := by
  have h : ¬absorb (0,e) := by simp [absorb,he]
  simp only [surv,h,if_false]
  linarith [(surv_bounds absorb H (next (0,e) true)).1]
theorem zero_gap_lower_aux (n : ℕ) (e : ℤ) (he : e≠0) (hn : e.natAbs=n) :
    ∃ c : ℝ, 0<c ∧ c ≤ 1 ∧ ∀ H : ℕ, c/Real.sqrt (3*(H:ℝ)+2) ≤ surv absorb H (0,e) := by
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    have hab : ¬absorb (0,e) := by simp [absorb,he]
    by_cases hev : e%2=0
    · have heq : e=2*(e/2) := by omega
      have hne : e/2≠0 := by intro hz; apply he; rw [heq,hz,mul_zero]
      have hsplit : e.natAbs=2*(e/2).natAbs := by
        conv_lhs => rw [heq]
        simp [Int.natAbs_mul]
      have hpos : 0<(e/2).natAbs := by
        by_contra! hh
        have hz : (e/2).natAbs=0 := by omega
        exact hne (by simpa using hz)
      have hlt : (e/2).natAbs<n := by omega
      obtain ⟨c,hc,hc1,hall⟩ := ih (e/2).natAbs hlt (e/2) hne rfl
      refine ⟨c/2,by linarith,by linarith,?_⟩
      intro H
      cases H with
      | zero => simpa [surv,hab] using lower_base (c/2) (by linarith)
      | succ H =>
        have hx : next (0,e) false=(0,e/2) := by simp [next,hev]
        calc
          _ ≤ (c/2)/Real.sqrt (3*(H:ℝ)+2) := lower_time H _ (by linarith)
          _ = (c/Real.sqrt (3*(H:ℝ)+2))/2 := by ring
          _ ≤ surv absorb H (next (0,e) false)/2 := by rw [hx]; linarith [hall H]
          _ ≤ _ := branch_lower e he H
    · refine ⟨1/2,by norm_num,by norm_num,?_⟩
      intro H
      cases H with
      | zero => simpa [surv,hab] using lower_base (1/2) (by norm_num)
      | succ H =>
        have hq : (next (0,e) false).1 = 1 := by simp [next,hev]
        have h := absorbed_lower_positive_gap H (next (0,e) false)
        rw [hq] at h
        have hL : L H (1:ℝ)=1/Real.sqrt (3*(H:ℝ)+2) := by
          unfold L
          congr 1
          ring
        simp only [Nat.cast_one] at h
        rw [hL] at h
        calc
          _ ≤ (1/2:ℝ)/Real.sqrt (3*(H:ℝ)+2) := lower_time H _ (by norm_num)
          _ = (1/Real.sqrt (3*(H:ℝ)+2))/2 := by ring
          _ ≤ surv absorb H (next (0,e) false)/2 := by linarith
          _ ≤ _ := branch_lower e he H
theorem zero_gap_lower (e : ℤ) (he : e≠0) :
    ∃ c : ℝ, 0<c ∧ c ≤ 1 ∧ ∀ H : ℕ, c/Real.sqrt (3*(H:ℝ)+2) ≤ surv absorb H (0,e) :=
  zero_gap_lower_aux e.natAbs e he rfl
#print axioms surv_le_cap
#print axioms L_jump
#print axioms first_zero_lower
#print axioms absorbed_lower_positive_gap
#print axioms zero_gap_lower
end
end CollatzConjecture.SymbolicSurvivalDirectNow
