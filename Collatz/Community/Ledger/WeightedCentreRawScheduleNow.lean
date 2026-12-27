import Collatz.Community.Ledger.WeightedCentreNegativeTerminalNow

namespace CollatzConjecture.WeightedCentreRawScheduleNow
set_option maxHeartbeats 5000000

/-- Natural arithmetic form of the exact counted cash test. -/
def Cash (A P a b n : ℕ) : Prop := A*a^n<P*b^n

/-- Natural arithmetic form of the common-raw-centre root order test.
Larger lower repetition n makes order harder; larger upper u helps. -/
def Order (CL CU a b c d n u : ℕ) : Prop :=
  CU*c^u*b^n≤CL*a^n*d^u

private theorem pow_head (n : ℕ) : n+1≤(2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

private theorem base_pow_le (a b k : ℕ) (h : a≤b) : a^k≤b^k := by
  gcongr

/-- The exact strict cash test is upward closed. -/
theorem cash_mono (A P a b n m : ℕ) (ha : 0<a) (hab : a≤b)
    (hnm : n ≤ m) (h : Cash A P a b n) : Cash A P a b m := by
  let k := m-n
  have hm : m=n+k := by dsimp [k];omega
  unfold Cash at h ⊢
  rw [hm,pow_add,pow_add]
  calc
    _ = (A*a^n)*a^k := by ring
    _ < (P*b^n)*a^k := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos ha)
    _ ≤ (P*b^n)*b^k := Nat.mul_le_mul_left _ (base_pow_le a b k hab)
    _ = _ := by ring

/-- A finite exact doubling certificate gives existence with a natural
bound, instead of relying on real logarithms to select a repetition. -/
theorem cash_exists (A P a b k : ℕ) (ha : 0<a) (hp : 0<P)
    (hd : 2*a^k≤b^k) : Cash A P a b (k*A) := by
  unfold Cash
  have hA : A<(2:ℕ)^A := by have h:=pow_head A;omega
  have hpow : (2*a^k)^A≤(b^k)^A := base_pow_le _ _ _ hd
  calc
    _ = A*(a^k)^A := by rw [pow_mul]
    _ < 2^A*(a^k)^A := Nat.mul_lt_mul_of_pos_right hA (by positivity)
    _ = (2*a^k)^A := by rw [mul_pow]
    _ ≤ (b^k)^A := hpow
    _ ≤ P*(b^k)^A := by simpa only [one_mul] using
      Nat.mul_le_mul_right ((b^k)^A) (by omega : 1≤P)
    _ = _ := by rw [pow_mul]

/-- Increasing only the upper repetition preserves the exact root order. -/
theorem order_upper_mono (CL CU a b c d n u v : ℕ) (hcd : c≤d)
    (huv : u≤v) (h : Order CL CU a b c d n u) :
    Order CL CU a b c d n v := by
  let k := v-u
  have hv : v=u+k := by dsimp [k];omega
  unfold Order at h ⊢
  rw [hv,pow_add,pow_add]
  calc
    _ = (CU*c^u*b^n)*c^k := by ring
    _ ≤ (CL*a^n*d^u)*c^k := Nat.mul_le_mul_right _ h
    _ ≤ (CL*a^n*d^u)*d^k := Nat.mul_le_mul_left _ (base_pow_le c d k hcd)
    _ = _ := by ring

/-- Decreasing only the lower repetition preserves order. The proof
cancels a strictly positive natural factor; no real approximation. -/
theorem order_lower_antitone (CL CU a b c d n m u : ℕ)
    (ha : 0<a) (hab : a≤b) (hnm : n ≤ m)
    (h : Order CL CU a b c d m u) : Order CL CU a b c d n u := by
  let k := m-n
  have hm : m=n+k := by dsimp [k];omega
  unfold Order at h ⊢
  rw [hm,pow_add,pow_add] at h
  have hh : (CU*c^u*b^n)*a^k≤(CL*a^n*d^u)*a^k := calc
    _ ≤ (CU*c^u*b^n)*b^k := Nat.mul_le_mul_left _ (base_pow_le a b k hab)
    _ = CU*c^u*(b^n*b^k) := by ring
    _ ≤ CL*(a^n*a^k)*d^u := h
    _ = _ := by ring
  by_contra! bad
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right bad (Nat.pow_pos ha))) hh

/-- With exact doubling certificates on each arm, there is a genuinely
coordinatewise least pair satisfying the two cash and root order tests.
Every other sufficient schedule dominates it, so any monotone valuation
or clock budget is minimized by this same pair. -/
theorem least_schedule (AL PL AU PU CL CU a b c d k l : ℕ)
    (ha : 0<a) (hc : 0<c) (hab : a≤b) (hcd : c≤d)
    (hPL : 0<PL) (hPU : 0<PU) (hCL : 0<CL)
    (doublingL : 2*a^k≤b^k) (doublingU : 2*c^l≤d^l) :
    ∃ n u : ℕ, 2≤n ∧ 2≤u ∧ Cash AL PL a b n ∧ Cash AU PU c d u ∧
      Order CL CU a b c d n u ∧
      ∀ n' u' : ℕ, 2≤n' → 2≤u' → Cash AL PL a b n' →
        Cash AU PU c d u' → Order CL CU a b c d n' u' → n≤n' ∧ u≤u' := by
  classical
  have hnex : ∃ n, 2≤n ∧ Cash AL PL a b n := by
    refine ⟨max 2 (k*AL),le_max_left _ _,?_⟩
    exact cash_mono AL PL a b _ _ ha hab (le_max_right _ _)
      (cash_exists AL PL a b k ha hPL doublingL)
  let n := Nat.find hnex
  have hn : 2≤n ∧ Cash AL PL a b n := Nat.find_spec hnex
  have hcash := cash_exists AU PU c d l hc hPU doublingU
  have horder : Order CL CU a b c d n (l*(CU*b^n)) := by
    have h := cash_exists (CU*b^n) (CL*a^n) c d l hc (by positivity) doublingU
    unfold Cash at h
    unfold Order
    calc
      _ = (CU*b^n)*c^(l*(CU*b^n)) := by ring
      _ ≤ (CL*a^n)*d^(l*(CU*b^n)) := h.le
  have huex : ∃ u, 2≤u ∧ Cash AU PU c d u ∧ Order CL CU a b c d n u := by
    let u := max 2 (max (l*AU) (l*(CU*b^n)))
    have hu0 : 2≤u := le_max_left _ _
    have hu1 : l*AU≤u := (le_max_left _ _).trans (le_max_right _ _)
    have hu2 : l*(CU*b^n)≤u := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨u,hu0,cash_mono AU PU c d _ _ hc hcd hu1 hcash,
      order_upper_mono CL CU a b c d n _ _ hcd hu2 horder⟩
  let u := Nat.find huex
  have hu : 2≤u ∧ Cash AU PU c d u ∧ Order CL CU a b c d n u := Nat.find_spec huex
  refine ⟨n,u,hn.1,hu.1,hn.2,hu.2.1,hu.2.2,?_⟩
  intro n' u' hn' hu' hcL hcU ho
  have hnle : n≤n' := Nat.find_min' hnex ⟨hn',hcL⟩
  have ho' := order_lower_antitone CL CU a b c d n n' u' ha hab hnle ho
  have hule : u≤u' := Nat.find_min' huex ⟨hu',hcU,ho'⟩
  exact ⟨hnle,hule⟩

#print axioms cash_mono
#print axioms cash_exists
#print axioms order_upper_mono
#print axioms order_lower_antitone
#print axioms least_schedule
end CollatzConjecture.WeightedCentreRawScheduleNow
