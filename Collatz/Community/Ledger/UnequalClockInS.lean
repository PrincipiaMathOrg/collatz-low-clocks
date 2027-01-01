import Mathlib
import Collatz.Community.Ledger.HalvingCRT
import Collatz.Community.Ledger.UnequalClockWindowMember
import Collatz.Community.Ledger.UnequalClockAgreement

/-!
# Paid members of the halving family in the literal sparse set `S`

For every `h ≥ 230` there is `k` with `17 + 243k = 2^h w` such that `B = 10 + 144k` lies in the
literal `S` (`HalvingCRT.halving_crt_mem_S`, row #13203), both endpoints are paid
(`196609·T^150 B ≤ B`, `196609·T^(h+4+r)(9B-1) < B`, `r = prec h`), and hence `Q P B` holds for
every `shortcutStep`-invariant `P` agreeing with `1` below `B`. The size and budget
hypotheses of `halving_crt_mem_S` are discharged at bitlength `r + 11`
(`UnequalClockWindowMember.member`).
-/

namespace CollatzConjecture.UnequalClockInS

open TriplingMersenneSupport TriplingPositivePoleOriginalRequest

theorem prec_eq {h r : ℕ} (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r))
    (hmin : 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h)) : HalvingCRT.prec h = r := by
  apply le_antisymm
  · unfold HalvingCRT.prec
    exact Nat.find_min' _ hr
  · by_contra hlt
    have hp := HalvingCRT.prec_spec h
    have h1 : 2 ^ (h + HalvingCRT.prec h) ≤ 2 ^ (h + r - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (h + r) = 2 * 2 ^ (h + r - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

theorem budget_at {h r : ℕ} (hh : 230 ≤ h) (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r))
    (hmin : 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h)) :
    2 ^ (h - 2 + (r + 11)) ≤ 3 ^ (h - 3 + r / 2) := by
  have h49 := UnequalClockWindowMember.r_ge_49 hh hr
  have e : 2 ^ (h - 2 + (r + 11)) = 512 * 2 ^ (h + r) := by
    rw [show h - 2 + (r + 11) = (h + r) + 9 by omega, pow_add]; ring
  have h2 : 3 ^ (h + 21) ≤ 3 ^ (h - 3 + r / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ^ (h + 21) = 10460353203 * 3 ^ h := by rw [pow_add, mul_comm]; norm_num
  omega

/-- **Infinitely many paid members of the literal `S`**, one at every height `h ≥ 230`. -/
theorem paid_in_S (h : ℕ) (hh : 230 ≤ h) :
    ∃ k w, 0 < w ∧ 2 ^ h * w = 17 + 243 * k ∧ S (10 + 144 * k) ∧
      196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
      196609 * shortcutStep^[h + 4 + HalvingCRT.prec h] (89 + 1296 * k) < 10 + 144 * k ∧
      ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
        (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) := by
  obtain ⟨w, r, hw, h243, hrh, hr, hmin, hd, -, hge, hlt, -⟩ :=
    UnequalClockWindowMember.member h hh
  have hpr := prec_eq hr hmin
  have hk : 2 ^ h * w = 17 + 243 * ((2 ^ h * w) / 243) := by omega
  have hs1 : Nat.size w ≤ r + 11 := Nat.size_le.mpr hlt
  have hs2 : r + 10 < Nat.size w := Nat.lt_size.mpr hge
  have hsz : Nat.size w = r + 11 := by omega
  have mem := HalvingCRT.halving_crt_mem_S hh hk.symm (by omega)
    (by rw [hpr, hsz]; exact budget_at hh hr hmin) (by rw [hpr]; exact hd)
  dsimp only at mem
  obtain ⟨hB, -, -, hS⟩ := mem
  rw [hB] at hS
  obtain ⟨p1, p2⟩ := UnequalClockBothPaid.both_paid hh hw hk hr hd
  refine ⟨_, w, hw, hk, hS, p1, by rw [hpr]; exact p2, fun {P} hp below => ?_⟩
  have e : 9 * (10 + 144 * ((2 ^ h * w) / 243)) - 1 = 89 + 1296 * ((2 ^ h * w) / 243) := by omega
  rw [e]
  exact (UnequalClockAgreement.paid_agrees hp below (by omega) (Or.inr ⟨p1, by omega⟩)).trans
    (UnequalClockAgreement.paid_agrees hp below (by omega) (Or.inl p2)).symm

end CollatzConjecture.UnequalClockInS
