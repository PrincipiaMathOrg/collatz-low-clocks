import Collatz.Ledger.HLScopeTileBarrier

/-! # A finite pulse response forces a tie at the marked slope -/

namespace CollatzConjecture.HLScopeTies

open HLScopeTwoRoot (F two)
open HLPriority IsUltrametricDist

variable {P Q : Seq} {z : F} {a b c d i j n : ℕ}

def Growth (P : Seq) (b d : ℕ) := Monotone P ∧ ∀ n, P (n+d) ≤ P n + 2*b*d

theorem Growth.line (h : Growth P b d) (pd : 0 < d) (i k : ℕ) :
    P (i+k) ≤ P i + 2*b*(k+d) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k d with l|l
    · have g := h.1 (show i+k ≤ i+d by omega)
      have y := h.2 i
      rw [Nat.mul_add]
      omega
    have q := ih (k-d) (by omega)
    rw [Nat.sub_add_cancel l.le] at q
    have p := h.2 (i+(k-d))
    rw [show i+(k-d)+d=i+k by omega] at p
    rw [Nat.mul_add]
    omega

theorem Growth.late (h : Growth P b d) (pd : 0 < d) (gt : 4*b < a)
    {k : ℕ} (l : d ≤ k) : P (1+k)+k ≤ P 1+a*k := by
  have t := Nat.mul_le_mul_right k (show 4*b+1 ≤ a by omega)
  have u := Nat.mul_le_mul_left (2*b) l
  nlinarith only [h.line pd 1 k,t,u]

noncomputable def coeff (z : F) (i n : ℕ) := 2^i/z^n
noncomputable def dif (z : F) (P Q : Seq) (i : ℕ) := coeff z i (P i)-coeff z i (Q i)
def top (P Q : Seq) (n : ℕ) := max (P n) (Q n)

theorem compare (m : HLScopeTwoRoot.Unit a z) {u v : ℕ}
    (l : u+a*j < v+a*i) : ‖coeff z i u‖ < ‖coeff z j v‖ := by
  have p := norm_pos_iff.mpr m.nz
  rw [coeff,coeff,norm_div,norm_div,norm_pow,norm_pow,norm_pow,norm_pow,two,← m.eq,
    ← pow_mul,← pow_mul]
  rw [div_lt_div_iff₀ (pow_pos p _) (pow_pos p _),← pow_add,← pow_add]
  exact m.inverse (by omega)

theorem late (m : HLScopeTwoRoot.Unit a z) {u v k : ℕ}
    (l : u+k ≤ v+a*k) :
    ‖coeff z (1+k) u‖ ≤ ‖coeff z 1 v‖*‖z‖^k := by
  have p := norm_pos_iff.mpr m.nz
  rw [coeff,coeff,norm_div,norm_div,norm_pow,norm_pow,norm_pow,norm_pow,two,← m.eq,
    ← pow_mul,← pow_mul,div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (pow_pos p _) (pow_pos p _),← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_of_le_one (norm_nonneg _) m.sm.le
  rw [Nat.mul_add]
  omega

theorem norm_dif (m : HLScopeTwoRoot.Unit a z) (e : P i ≠ Q i) :
    ‖dif z P Q i‖=‖coeff z i (top P Q i)‖ := by
  have g : ‖coeff z i (P i)‖≠‖-(coeff z i (Q i))‖ := by
    rw [norm_neg]
    rcases lt_or_gt_of_ne e with l|l
    · exact (compare m (by omega)).ne
    exact (compare m (by omega)).ne'
  rw [dif,sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm g,norm_neg,top]
  rcases lt_or_gt_of_ne e with l|l
  · rw [max_eq_right l.le,max_eq_right (compare m (by omega)).le]
  rw [max_eq_left l.le,max_eq_left (compare m (by omega)).le]

theorem early (m : HLScopeTwoRoot.Unit a z)
    (v : Growth P b d) (w : Growth Q b d) (pd : 0 < d) (gt : 4*b < a)
    (ne : P 1≠Q 1) {k : ℕ} (l : d ≤ k) :
    ‖coeff z (1+k) (P (1+k))‖ ≤ ‖dif z P Q 1‖*‖z‖^k ∧
    ‖coeff z (1+k) (Q (1+k))‖ ≤ ‖dif z P Q 1‖*‖z‖^k := by
  rw [norm_dif m ne,top]
  have := v.late pd gt l
  have := w.late pd gt l
  exact ⟨late m (by omega),late m (by omega)⟩

theorem early_lt (m : HLScopeTwoRoot.Unit a z)
    (v : Growth P b d) (w : Growth Q b d) (pd : 0 < d) (gt : 4*b < a)
    (ne : P 1≠Q 1) {i : ℕ} (l : d < i) : ‖dif z P Q i‖ < ‖dif z P Q 1‖ := by
  have pos : 0 < ‖dif z P Q 1‖ := by
    rw [norm_dif m ne]
    exact norm_pos_iff.mpr (div_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ m.nz))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
  have c := early m v w pd gt ne (show d ≤ k by omega)
  exact ((HLScopeTwoRoot.minus _ _).trans (max_le c.1 c.2)).trans_lt
    (mul_lt_of_lt_one_right pos (pow_lt_one₀ (norm_nonneg _) m.sm (by omega)))

def Response (z : F) (P : Seq) (V : ℕ → F) :=
  (Set.range V).Finite ∧ ∀ i, V i=1+2/z^(P (i+1)-P i)*V (i+1)

variable {V W : ℕ → F}

theorem Response.sum (s : Response z P V) (h : Monotone P)
    (zero : P 0=0) (n : ℕ) :
    V 0=(∑ i ∈ Finset.range n, coeff z i (P i))+coeff z n (P n)*V n := by
  induction n with
  | zero => simp [coeff,zero]
  | succ n ih =>
    have t : coeff z (n+1) (P (n+1))=coeff z n (P n)*(2/z^(P (n+1)-P n)) := by
      rw [coeff,coeff,div_mul_div_comm,← pow_add,
        Nat.add_sub_of_le (h (Nat.le_succ _)),pow_succ]
    rw [ih,s.2 n,t,Finset.sum_range_succ]
    ring


private theorem sum_lt {c : ℝ} (h : 0 < c) {f : ℕ → F} (s : Finset ℕ)
    (p : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (p i (Finset.mem_insert_self _ _))
      (ih (fun _ q => p _ (Finset.mem_insert_of_mem q))))

private theorem pair {c : ℝ} (h : 0 < c) {f : ℕ → F} (s : Finset ℕ)
    (p : ∃ i ∈ s, c ≤ ‖f i‖) (q : ‖∑ i ∈ s, f i‖ < c) :
    ∃ i j, i ∈ s ∧ j ∈ s ∧ i < j ∧ c ≤ ‖f i‖ ∧ ‖f i‖=‖f j‖ ∧
      ∀ k ∈ s, ‖f k‖ ≤ ‖f i‖ := by
  obtain ⟨k,m,z⟩ := p
  obtain ⟨i,a,v⟩ := Finset.exists_max_image s (fun n => ‖f n‖) ⟨k,m⟩
  have t := z.trans (v k m)
  have g := q.trans_le t
  rw [← Finset.add_sum_erase _ _ a] at g
  obtain ⟨j,b,w⟩ : ∃ j ∈ s.erase i, ‖f i‖ ≤ ‖f j‖ := by
    by_contra! bad
    have y := sum_lt (h.trans_le t) _ bad
    rw [norm_add_eq_max_of_norm_ne_norm y.ne',max_eq_left y.le] at g
    exact lt_irrefl _ g
  obtain ⟨ne,p⟩ := Finset.mem_erase.mp b
  have e := le_antisymm w (v j p)
  rcases ne.lt_or_gt with l|l
  · exact ⟨j,i,p,a,l,t.trans w,e.symm,fun k m => (v k m).trans w⟩
  exact ⟨i,j,a,p,l,t,e,v⟩

theorem difference (m : HLScopeTwoRoot.Unit a z)
    (v : Growth P b d) (w : Growth Q b d) (pd : 0 < d) (gt : 4*b < a)
    (p : P 0=0) (q : Q 0=0) (ne : P 1≠Q 1)
    (f : Response z P V) (g : Response z Q W) (eq : V 0=W 0) :
    ∃ n, d < n ∧ ‖∑ i ∈ Finset.range n, dif z P Q i‖ < ‖dif z P Q 1‖ := by
  have pos : 0 < ‖dif z P Q 1‖ := by
    rw [norm_dif m ne]
    exact norm_pos_iff.mpr (div_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ m.nz))
  obtain ⟨_,⟨r,rfl⟩,x⟩ := Set.exists_max_image _ (fun y => ‖y‖) f.1
    (show (Set.range V).Nonempty from ⟨V 0,0,rfl⟩)
  obtain ⟨_,⟨s,rfl⟩,y⟩ := Set.exists_max_image _ (fun y => ‖y‖) g.1
    (show (Set.range W).Nonempty from ⟨W 0,0,rfl⟩)
  let B := ‖V r‖+‖W s‖+1
  have pb : 0 < B := by unfold B; positivity
  obtain ⟨k,lk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr pb) m.sm
  let n := 1+(k+d)
  have t : ‖z‖^(k+d)*B < 1 := by
    apply (lt_div_iff₀ pb).mp
    rw [pow_add]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) m.sm.le)).trans_lt lk
  have h (u v : F) (l : ‖u‖ ≤ ‖dif z P Q 1‖*‖z‖^(k+d)) (b : ‖v‖ ≤ B) :
      ‖u*v‖ < ‖dif z P Q 1‖ := by
    rw [norm_mul]
    refine (mul_le_mul l b (norm_nonneg _) (by positivity)).trans_lt ?_
    rw [mul_assoc]
    exact mul_lt_of_lt_one_right pos t
  have step := early m v w pd gt ne (Nat.le_add_left d k)
  have u := h _ (V n) step.1 ((x _ ⟨n,rfl⟩).trans
    (by unfold B; linarith only [norm_nonneg (W s)]))
  have a := h _ (W n) step.2 ((y _ ⟨n,rfl⟩).trans
    (by unfold B; linarith only [norm_nonneg (V r)]))
  refine ⟨n,by unfold n; omega,?_⟩
  have t :
      ∑ i ∈ Finset.range n, dif z P Q i =
      coeff z n (Q n)*W n-coeff z n (P n)*V n := by
    unfold dif
    rw [Finset.sum_sub_distrib]
    linear_combination -(f.sum v.1 p n) + (g.sum w.1 q n) + eq
  rw [t]
  exact (HLScopeTwoRoot.minus _ _).trans_lt (max_lt a u)

def Peak (P Q : Seq) (a d i : ℕ) :=
  i ≤ d ∧ P i ≠ Q i ∧ ∀ n, n ≤ d → P n ≠ Q n →
    top P Q n + a*i ≤ top P Q i + a*n

def Tie (P Q : Seq) (a d : ℕ) :=
  ∃ i j, i < j ∧ Peak P Q a d i ∧ Peak P Q a d j

theorem tie (m : HLScopeTwoRoot.Unit a z)
    (v : Growth P b d) (w : Growth Q b d) (pd : 0 < d) (gt : 4*b < a)
    (p : P 0=0) (q : Q 0=0) (ne : P 1≠Q 1)
    (f : Response z P V) (g : Response z Q W) (eq : V 0=W 0) : Tie P Q a d := by
  obtain ⟨n,h,l⟩ := difference m v w pd gt p q ne f g eq
  have pos : 0 < ‖dif z P Q 1‖ := by
    rw [norm_dif m ne]
    exact norm_pos_iff.mpr (div_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ m.nz))
  obtain ⟨i,j,_,_,lt,r,t,u⟩ := pair pos _ ⟨1,Finset.mem_range.mpr (by omega),le_rfl⟩ l
  have pk (k : ℕ) (e : ‖dif z P Q k‖=‖dif z P Q i‖) : Peak P Q a d k := by
    have l : k ≤ d := le_of_not_gt (fun b => by
      have z := early_lt m v w pd gt ne b
      rw [e] at z
      exact (not_lt_of_ge r) z)
    have dp : P k ≠ Q k := by
      intro y
      have g := pos.trans_le r
      rw [← e,dif,y,sub_self,norm_zero] at g
      exact lt_irrefl _ g
    refine ⟨l,dp,fun a' v b => ?_⟩
    have q := u a' (Finset.mem_range.mpr (by omega))
    rw [← e,norm_dif m dp,norm_dif m b] at q
    exact le_of_not_gt (fun l => (not_lt_of_ge q) (compare m l))
  exact ⟨i,j,lt,pk i rfl,pk j t.symm⟩

#print axioms difference
#print axioms tie
#print axioms early_lt
#print axioms Response.sum

end CollatzConjecture.HLScopeTies
