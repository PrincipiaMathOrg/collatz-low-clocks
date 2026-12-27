import Collatz.Community.Ledger.Ray29TwoPortSection

/-! At the signed index −7 the lower and upper have a 41-trit difference
after 234 clocks. Positive translates give a strictly ordered family of
original comparison tickets. -/
namespace CollatzConjecture.Ray29MinusSevenLadder
open Function
open Ray29TwoPortSection (buyer)
open private affine lowerAffine upperAffine along from Collatz.Community.Ledger.Ray29TwoPortSection
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

def index (j q : ℕ) := 2^210*(2^j*q)-7

/-- Both original ports at clock 234, before adding any variable odd run. -/
theorem heads (w : ℕ) (hw : 0<w) :
    shortcutStep^[234] (buyer (2^210*w-7)) = 3^172*w-1 ∧
    shortcutStep^[234] (9*buyer (2^210*w-7)-1) = 3^131*w-1 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have idx : 2^210*(v+1)-7 = (2^210-7)+2^210*v := by rw [Nat.mul_succ]; omega
  have emit (h : ℕ) : 3^h*(v+1)-1 = (3^h-1)+3^h*v := by
    rw [Nat.mul_succ]; have hp : 0 < 3^h := Nat.pow_pos (by decide); omega
  rw [idx, lowerAffine, emit 172, emit 131]
  constructor
  · apply affine <;> decide +kernel
  · have tidy := upperAffine (2^210-7) (2^210) v
    rw [lowerAffine] at tidy
    rw [tidy]
    apply affine <;> decide +kernel

/-- Apply an ordinary odd run to a positive translated head. -/
private theorem oddRun (j a : ℕ) (ha : 0<a) :
    shortcutStep^[j] (2^j*a-1) = 3^j*a-1 := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    have step : shortcutStep (2^(j+1)*a-1)=2^j*(3*a)-1 := by
      have eq : 2^(j+1)*a=2*(2^j*a) := by rw [pow_succ]; ring
      have p : 0<2^j*a := Nat.mul_pos (Nat.two_pow_pos _) ha
      rw [eq,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      rw [show 2^j*(3*a)=3*(2^j*a) by ring]
      omega
    rw [Function.iterate_succ_apply,step,ih _ (by omega),pow_succ,Nat.mul_assoc]

theorem contacts (j q : ℕ) (hq : 0<q) :
    shortcutStep^[j+234] (buyer (index j q)) = 3^(j+172)*q-1 ∧
    shortcutStep^[j+234] (9*buyer (index j q)-1) = 3^(j+131)*q-1 := by
  have h := heads _ (Nat.mul_pos (Nat.two_pow_pos j) hq)
  have tail (p : ℕ) : shortcutStep^[j] (3^p*(2^j*q)-1)=3^(j+p)*q-1 := by
    rw [show 3^p*(2^j*q)=2^j*(3^p*q) by ring,
        oddRun _ _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) hq), pow_add, Nat.mul_assoc]
  unfold index
  simp only [Function.iterate_add_apply,h.1,h.2, tail, and_self]

theorem ticket {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j q : ℕ) (hq : 0<q)
    (buy : P (buyer (index j q)) ↔ P (9*buyer (index j q)-1)) :
    P (3^(j+172)*q-1) ↔ P (3^(j+131)*q-1) := by
  have a := along inv (j+234) (buyer (index j q))
  have b := along inv (j+234) (9*buyer (index j q)-1)
  rw [(contacts j q hq).1] at a
  rw [(contacts j q hq).2] at b
  exact a.symm.trans (buy.trans b)

theorem ladder {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (r k q : ℕ) (hq : 0<q)
    (buy : ∀ i, i<k →
      (P (buyer (index (r+41*i) q)) ↔ P (9*buyer (index (r+41*i) q)-1))) :
    P (3^(r+41*k+131)*q-1) ↔ P (3^(r+131)*q-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have last := ticket inv (r+41*k) q hq (buy k (Nat.lt_succ_self _))
    rw [show r+41*(k+1)+131=r+41*k+172 by omega]
    exact last.trans (ih (fun i hi => buy i (Nat.lt_succ_of_lt hi)))

theorem monotone_index {i j q : ℕ} (h : i ≤ j) : index i q ≤ index j q := by
  unfold index
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q
    (Nat.pow_le_pow_right (by decide : 0<2) h))) _
end CollatzConjecture.Ray29MinusSevenLadder
