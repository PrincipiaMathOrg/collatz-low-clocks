import Collatz.Community.Ledger.WeightedCentreParetoSourceNow

namespace CollatzConjecture.WeightedCentreFiniteCashDecoderNow
set_option maxHeartbeats 5000000

/-- The bounded parent headroom and exact debt lattice reduce actual
cash to strict leading cash one repeat later. No claim that the next
repeat is physically available. -/
theorem actual_next (X beta B D scale l l' : ℚ)
    (hX : 0<X) (hb : 0<beta) (hs : 0<scale)
    (head : B ≤ (17/16)*beta*X) (debt : 48*D ≤ l*X)
    (cash : scale*(l*X-D)<B) (next : l' ≤ (8/9)*l) :
    scale*l'<beta := by
  have e : 47*(l*X) ≤ 48*(l*X-D) := by linarith only [debt]
  have e1 := mul_le_mul_of_nonneg_left e hs.le
  have e2 := mul_lt_mul_of_pos_left cash (by norm_num : (0:ℚ)<48)
  have e3 : 47*(scale*l)*X<51*beta*X := by
    nlinarith only [e1,e2,head]
  have e4 : 47*(scale*l)<51*beta := by
    by_contra! h
    have z := mul_le_mul_of_nonneg_right h hX.le
    exact (not_le_of_gt e3) z
  have e5 := mul_le_mul_of_nonneg_left next hs.le
  nlinarith only [e4,e5,hb]

/-- Leading cash suffices after crediting the actual debt against the
small constant shift in the parent-price equation. -/
theorem leading_actual (X beta B D scale l carry : ℚ)
    (hX : 0<X) (parent : beta*X-carry ≤ B) (head : carry ≤ scale*D)
    (leading : scale*l<beta) :
    scale*(l*X-D)<B := by
  have h := mul_lt_mul_of_pos_right leading hX
  nlinarith only [h,parent,head]

/-- Exact finite cash availability: only the leading minimum's
immediate predecessor can require an actual-price comparison. -/
theorem predecessor_iff
    (Lead Pay : ℕ → Prop) (m N : ℕ) (hm : 2 ≤ m) (hlead : Lead m)
    (minLead : ∀ n, 2 ≤ n → Lead n → m ≤ n)
    (sufficient : ∀ n, 2 ≤ n → n ≤ N → Lead n → Pay n)
    (necessary : ∀ n, 2 ≤ n → n ≤ N → Pay n → Lead (n+1)) :
    (∃ n, 2 ≤ n ∧ n ≤ N ∧ Pay n) ↔
      (2 ≤ m-1 ∧ m-1 ≤ N ∧ Pay (m-1)) ∨ m ≤ N := by
  constructor
  · rintro ⟨n,hn,hN,hp⟩
    have h := minLead (n+1) (by omega) (necessary n hn hN hp)
    by_cases hmn : m ≤ n
    · exact Or.inr (hmn.trans hN)
    · have he : n=m-1 := by omega
      exact Or.inl ⟨by omega,by omega,by simpa only [←he] using hp⟩
  · rintro (⟨hm1,hN,hp⟩|hN)
    · exact ⟨m-1,hm1,hN,hp⟩
    · exact ⟨m,hm,hN,sufficient m hm hN hlead⟩

/-- Moreover the successful one-predecessor branch is the exact least
actual cash repeat and the other branch uses the leading minimum. -/
theorem predecessor_least
    (Lead Pay : ℕ → Prop) (m N : ℕ) (hm : 2 ≤ m) (hlead : Lead m)
    (minLead : ∀ n, 2 ≤ n → Lead n → m ≤ n)
    (sufficient : ∀ n, 2 ≤ n → n ≤ N → Lead n → Pay n)
    (necessary : ∀ n, 2 ≤ n → n ≤ N → Pay n → Lead (n+1))
    (existsPay : ∃ n, 2 ≤ n ∧ n ≤ N ∧ Pay n) :
    ∃ n, 2 ≤ n ∧ n ≤ N ∧ Pay n ∧
      (∀ j, 2 ≤ j → j ≤ N → Pay j → n ≤ j) ∧ (n=m-1 ∨ n=m) := by
  classical
  by_cases h : 2 ≤ m-1 ∧ m-1 ≤ N ∧ Pay (m-1)
  · refine ⟨m-1,h.1,h.2.1,h.2.2,?_,Or.inl rfl⟩
    intro j hj hJ hp
    have he := minLead (j+1) (by omega) (necessary j hj hJ hp)
    omega
  · have hN : m ≤ N := by
      rcases (predecessor_iff Lead Pay m N hm hlead minLead sufficient necessary).1 existsPay with hh|hh
      · contradiction
      · exact hh
    refine ⟨m,hm,hN,sufficient m hm hN hlead,?_,Or.inr rfl⟩
    intro j hj hJ hp
    have he := minLead (j+1) (by omega) (necessary j hj hJ hp)
    by_contra! bad
    have eq : j=m-1 := by omega
    apply h
    exact ⟨by omega,by omega,by simpa only [←eq] using hp⟩

/-- Wire the sandwich to exact rational literal prices and the
valuation/clock interval. The source bridge supplies its actual
positive literal price and debt bounds. -/
theorem affine_cash_least
    (lambda : ℕ → ℚ) (X beta B D scale carry : ℚ)
    (m N : ℕ) (hm : 2 ≤ m) (hX : 0<X) (hb : 0<beta) (hs : 0<scale)
    (head : B ≤ (17/16)*beta*X)
    (lowerHead : beta*X-carry ≤ B) (credit : carry ≤ scale*D)
    (debt : ∀ n, 2 ≤ n → n ≤ N → 48*D ≤ lambda n*X)
    (next : ∀ n, lambda (n+1) ≤ (8/9)*lambda n)
    (hlead : scale*lambda m<beta)
    (minLead : ∀ n, 2 ≤ n → scale*lambda n<beta → m ≤ n) :
    (∃ n, 2 ≤ n ∧ n ≤ N ∧ scale*(lambda n*X-D)<B) ↔
      (2 ≤ m-1 ∧ m-1 ≤ N ∧ scale*(lambda (m-1)*X-D)<B) ∨ m ≤ N := by
  exact predecessor_iff (fun n=>scale*lambda n<beta)
    (fun n=>scale*(lambda n*X-D)<B) m N hm hlead minLead
    (fun n _ _ h=>leading_actual X beta B D scale (lambda n) carry hX lowerHead credit h)
    (fun n hn hN h=>actual_next X beta B D scale (lambda n) (lambda (n+1))
      hX hb hs head (debt n hn hN) h (next n))

/-- With the least individual upper cash and least strict augmented
order fixed, their maximum is the least joint upper repeat. Its
use with the source and target exact lattice is pointwise. -/
theorem upper_max (Pay Order : ℕ → Prop) (p o N : ℕ)
    (hp : 2 ≤ p) (ho : 2 ≤ o) (hPay : Pay p) (hOrder : Order o)
    (payUp : ∀ a b, 2 ≤ a → a ≤ b → b ≤ N → Pay a → Pay b)
    (orderUp : ∀ a b, 2 ≤ a → a ≤ b → b ≤ N → Order a → Order b)
    (leastPay : ∀ n, 2 ≤ n → n ≤ N → Pay n → p ≤ n)
    (leastOrder : ∀ n, 2 ≤ n → n ≤ N → Order n → o ≤ n) :
    (∃ n, 2 ≤ n ∧ n ≤ N ∧ Pay n ∧ Order n) ↔ max p o ≤ N := by
  constructor
  · rintro ⟨n,hn,hN,hp',ho'⟩
    exact max_le ( (leastPay n hn hN hp').trans hN)
      ((leastOrder n hn hN ho').trans hN)
  · intro hN
    exact ⟨max p o,hp.trans (le_max_left _ _),hN,
      payUp p _ hp (le_max_left _ _) hN hPay,
      orderUp o _ ho (le_max_right _ _) hN hOrder⟩

#print axioms actual_next
#print axioms affine_cash_least
#print axioms predecessor_least
#print axioms upper_max
end CollatzConjecture.WeightedCentreFiniteCashDecoderNow
