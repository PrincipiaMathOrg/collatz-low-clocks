import Collatz.Community.Ledger.SuffixSafeCofinalBand10897
import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus

namespace CollatzConjecture.SuffixSafeWallet.ClockSeparation
open Function FullHorizonOccupancy

private theorem one_or_two (i : ℕ) : shortcutStep^[i] 1=1 ∨ shortcutStep^[i] 1=2 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h <;> rw [h] <;> decide

private theorem two_order (a k : ℕ) (o : Odd a) : (a*2^k).factorization 2=k := by
  have na : a≠0 := by rcases o with ⟨b,eb⟩;omega
  have nd : ¬2 ∣ a := by rcases o with ⟨b,eb⟩;omega
  rw [Nat.factorization_mul na (by positivity),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,
    Nat.factorization_pow_self (by decide : Nat.Prime 2),Nat.zero_add]

private theorem odd_s (i : ℕ) : Odd (shortcutSlope i 1) := by
  rw [shortcutSlope_eq_three_pow]
  exact (by decide : Odd (3:ℕ)).pow

private theorem expand (i E k : ℕ) (hi : i≤E) :
    shortcutStep^[i] (1+2^E*k) = shortcutStep^[i] 1+
      (shortcutSlope i 1*2^(E-i))*k := by
  have e : 2^E*k=2^i*(2^(E-i)*k) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  rw [e,shortcutIterate_add_pow,←Nat.mul_assoc]

/-- No two clocks in the window can join the two displaced copies of the 1–2 cycle. -/
theorem no_join (H k i j : ℕ) (pos : 0<k) (hi : i≤H) (hj : j≤H) :
    shortcutStep^[i] (1+2^(H+1)*k) ≠ shortcutStep^[j] (1+19683*(2^(H+1)*k)) := by
  have right : 19683*(2^(H+1)*k)=2^(H+1)*(19683*k) := by ring
  rw [right,expand i (H+1) k (by omega),expand j (H+1) (19683*k) (by omega)]
  let a := shortcutSlope i 1*2^(H+1-i)
  let b := (19683*shortcutSlope j 1)*2^(H+1-j)
  have ea : 2 ∣ a := by
    dsimp only [a];exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  have eb : 2 ∣ b := by
    dsimp only [b];exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  have d1 := dvd_mul_of_dvd_left ea k
  have d2 := dvd_mul_of_dvd_left eb k
  have changeB : (shortcutSlope j 1*2^(H+1-j))*(19683*k)=b*k := by dsimp only [b];ring
  rw [changeB]
  change shortcutStep^[i] 1+a*k ≠ shortcutStep^[j] 1+b*k
  intro h
  have center : shortcutStep^[i] 1=shortcutStep^[j] 1 := by
    rcases one_or_two i with v|v <;> rcases one_or_two j with w|w <;> omega
  have eq : a=b := Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel (center ▸ h))
  have valuation := congrArg (fun n : ℕ => n.factorization 2) eq
  dsimp only [a,b] at valuation
  rw [two_order _ _ (odd_s i),two_order _ _ ((by decide : Odd (19683:ℕ)).mul (odd_s j))] at valuation
  have ij : i=j := by omega
  subst j
  have sa : 0<shortcutSlope i 1 := shortcutSlope_pos _ _
  have po : 0<(2:ℕ)^(H+1-i) := by positivity
  have absurd : shortcutSlope i 1=19683*shortcutSlope i 1 := Nat.eq_of_mul_eq_mul_right po eq
  omega

end CollatzConjecture.SuffixSafeWallet.ClockSeparation
