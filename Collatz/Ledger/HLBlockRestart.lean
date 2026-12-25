import Collatz.Ledger.HLRestartPrice
import Collatz.Ledger.SignedPower

/-!
# Inverse packets and simultaneous restarts

Realize a whole inverse word from its one ternary column. Compare the
actual price at the endpoint, including after previous transfers. Shorten
an arbitrary number of gaps while preserving the inverse column.
-/

namespace CollatzConjecture.HLBlockRestart

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice
open Function

variable {x y e f g : Seq} {L : List Test} {k i j z m a b : ℕ}

def offset (g : Seq) : ℕ → ℕ
  | 0 => 0
  | k+1 => 3*offset g k+2^date g k

def Column (g : Seq) (k z : ℕ) : Prop :=
  2^date g k*z ≡ offset g k [MOD 3^k]

private theorem halves (r z : ℕ) :
    shortcutStep^[r] (2^r*z)=z ∧ shortcutOddCount r (2^r*z)=0 := by
  induction r with
  | zero => simp [shortcutOddCount]
  | succ r ih =>
    rw [pow_succ',mul_assoc,iterate_succ_apply,shortcutOddCount]
    simpa [shortcutStep,Nat.even_iff] using ih

private theorem edge {q : ℕ} (hk : 0 < k) (g : 2^k*q=3*z+1) :
    shortcutStep^[k] z=q ∧ shortcutOddCount k z=1 := by
  obtain _|k := k
  · omega
  rw [pow_succ',mul_assoc] at g
  have od : ¬ Even z := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply,shortcutOddCount,shortcutStep,ite_eq_right od,ite_eq_right od,
    show (3*z+1)/2=2^k*q by omega,(halves k q).1,(halves k q).2]
  simp

theorem Column.last (h : Column g (k+1) z) (hz : 0 < z) (hk : 0 < g k) :
    ∃ v, 0 < v ∧ 2^g k*z=3*v+1 ∧ Column g k v := by
  unfold Column at h
  rw [date,pow_add (2:ℕ),mul_assoc,offset,pow_succ' 3] at h
  have d := h.of_dvd (show 3 ∣ 3*3^k from dvd_mul_right _ _)
  have dh : 2^date g k*(2^g k*z) ≡ 2^date g k*1 [MOD 3] := by
    apply d.trans
    simp [Nat.ModEq,Nat.add_mod]
  have a := dh.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_right _)
  have mod : (2^g k*z)%3=1 := a
  have lo : 2 ≤ 2^g k*z :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk).trans (Nat.le_mul_of_pos_right _ hz)
  let v := (2^g k*z-1)/3
  have eq : 2^g k*z=3*v+1 := by unfold v; omega
  refine ⟨v,by omega,eq,?_⟩
  rw [eq,mul_add,mul_one,mul_left_comm (2^date g k) 3] at h
  exact Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0)
    (Nat.ModEq.add_right_cancel' _ h)

/-- Every positive integer in the residue class realizes this inverse word. -/
theorem Column.realize (h : Column g k z) (hz : 0 < z) (pos : ∀ i < k, 0 < g i) :
    ∃ m, 0 < m ∧ shortcutStep^[date g k] m=z ∧ shortcutOddCount (date g k) m=k := by
  induction k generalizing z with
  | zero => exact ⟨z,hz,rfl,rfl⟩
  | succ k ih =>
    have q := pos k (by omega)
    obtain ⟨v,hv,eq,u⟩ := h.last hz q
    obtain ⟨m,p,t,c⟩ := ih u hv (fun i hi => pos i (by omega))
    obtain ⟨w,r⟩ := edge q eq
    refine ⟨m,p,?_,?_⟩
    · rw [date,Nat.add_comm,iterate_add_apply,t,w]
    rw [date,shortcutOddCount_add,c,t,r]

/-- Compare against all inverse words at once, with no condition on
their intermediate heights. -/
theorem column_price (h : Compared L x e) (st : Stable L) (t : Reach L x e z a b)
    (c : Column g k z) (pos : ∀ i < k, 0 < g i) : b*3^k ≤ a*2^date g k := by
  obtain ⟨m,p,w,d⟩ := c.realize t.pos pos
  have hit : shortcutStep^[date g k] m=shortcutStep^[0] z := w
  have v := (t.contact st p hit).le h
  simpa [d,shortcutOddCount] using v

theorem match_column (hy : Marks y f)
    (d : ∀ i < k, 2^g i ≡ 2^f i [MOD 3^(i+1)]) : Column g k (y k) := by
  induction k with
  | zero => simp [Column,Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    have a := (d k (by omega)).mul_right (y (k+1))
    rw [hy.step] at a
    have q := (ih (fun i hi => d i (by omega)))
    unfold Column at q ⊢
    rw [date,pow_add (2:ℕ),mul_assoc,offset]
    apply (a.mul_left _).trans
    rw [mul_add,mul_one,mul_left_comm (2^date g k) 3,pow_succ' 3]
    exact (q.mul_left' 3).add_right _

theorem block_price (h : Compared L x e) (st : Stable L)
    (t : Reach L x e (y 0) a b) (hy : Marks y f)
    (d : ∀ i < k, 2^g i ≡ 2^f i [MOD 3^(i+1)]) (pos : ∀ i < k, 0 < g i) :
    b*2^date f k ≤ a*2^date g k := by
  have u := column_price h st (t.mark hy k) (match_column hy d) pos
  rw [mul_right_comm a] at u
  exact Nat.le_of_mul_le_mul_right u (by positivity)

theorem rotation {u : ℕ} (hu : 3^i ∣ u) :
    4^u ≡ 1 [MOD 3^(i+1)] := by
  obtain ⟨k,rfl⟩ := hu
  obtain ⟨v,q,_⟩ := SignedPower.binomial i
  have m : 4^(3^i) ≡ 1 [MOD 3^(i+1)] := by
    rw [q]
    simp [Nat.ModEq,Nat.add_mod]
  rw [pow_mul]
  simpa using m.pow k

#print axioms Column.last
#print axioms Column.realize
#print axioms column_price
#print axioms match_column
#print axioms block_price
#print axioms rotation

/-- At once, independently shorten each gap i by 2uᵢ where 3^i divides
uᵢ. The original payoff has to cover the product of all savings. -/
theorem simultaneous (h : Compared L x e) (st : Stable L)
    (t : Reach L x e (y 0) a b) (hy : Marks y f) (u : Seq)
    (d : ∀ i < k, 3^i ∣ u i) (pos : ∀ i < k, 2*u i < f i) :
    b*4^date u k ≤ a := by
  let g (i : ℕ) := f i-2*u i
  have eq (i : ℕ) (hi : i < k) : f i=2*u i+g i := by
    have := pos i hi
    unfold g
    omega
  have trit (i : ℕ) (hi : i < k) : 2^g i ≡ 2^f i [MOD 3^(i+1)] := by
    rw [eq i hi,pow_add (2:ℕ),pow_mul,show (2:ℕ)^2=4 by decide]
    simpa using ((rotation (d i hi)).symm.mul_right (2^g i))
  have time (n : ℕ) (hn : n ≤ k) : date f n = 2*date u n + date g n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [date,date,date,eq n hn,ih (by omega)]
      omega
  have q := block_price h st t hy trit (fun i hi => by
    have := pos i hi
    unfold g
    omega)
  rw [time k le_rfl,pow_add (2:ℕ),pow_mul,show (2:ℕ)^2=4 by decide,← mul_assoc] at q
  exact Nat.le_of_mul_le_mul_right q (by positivity)

theorem suffix (h : Compared L x e) (st : Stable L) (p : ℕ) (u : Seq)
    (d : ∀ i < k, 3^i ∣ u i) (pos : ∀ i < k, 2*u i < e (p+i)) :
    2^date e p*4^date u k ≤ 3^p := by
  have t := (start h).mark h.marks p
  have hx := HLScopeCommon.shift h.marks p
  simpa using simultaneous h st (y:=fun i => x (p+i)) t hx u d pos

def discount (e : Seq) (p i : ℕ) :=
  3^i*((e (p+i)-1)/(2*3^i))

/-- Explicit inequality with no auxiliary choice of word. -/
theorem discount_bound (h : Compared L x e) (st : Stable L) (p k : ℕ) :
    2^date e p*4^date (discount e p) k ≤ 3^p := by
  apply suffix h st p _ (fun _ _ => dvd_mul_right _ _)
  intro i _
  rw [← mul_assoc]
  have := Nat.mul_div_le (e (p+i)-1) (2*3^i)
  have := h.marks.pos (p+i)
  omega

theorem separated (h : Compared L x e) (st : Stable L) (p i u : ℕ)
    (d : 3^i ∣ u) (pos : 2*u < e (p+i)) :
    2^date e p*4^u ≤ 3^p := by
  let v (j : ℕ) := if j=i then u else 0
  have t (j : ℕ) (l : j ≤ i) : date v j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [date,ih (by omega)]
      simp [v,show j≠i by omega]
  have eq : date v (i+1) = u := by rw [date,t _ le_rfl]; simp [v]
  rw [← eq]
  apply suffix h st
  · intro j _
    by_cases a : j=i
    · simpa [v,a] using d
    simp [v,a]
  intro j _
  by_cases a : j=i
  · simpa [v,a] using pos
  simpa [v,a] using h.marks.pos (p+j)

#print axioms simultaneous
#print axioms suffix
#print axioms discount_bound
#print axioms separated

end CollatzConjecture.HLBlockRestart
