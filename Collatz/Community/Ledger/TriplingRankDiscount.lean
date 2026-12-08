import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.TriplingFiniteUpperComplement

namespace CollatzConjecture.TriplingRankDiscount

/-- Lowering helper prices preserves a prior induction comparison whenever
its original parent's price is unchanged. No rank compatibility is needed. -/
theorem below_of_le {U V : ℕ → ℕ} {P : ℕ → Prop} {B : ℕ}
    (lower : ∀ n, U n ≤ V n) (same : V B ≤ U B)
    (below : TriplingAgreementBelowWith U P B) :
    TriplingAgreementBelowWith V P B := by
  intro c pos adm cheap
  exact below c pos adm ((lower c).trans_lt (cheap.trans_le same))

/-- Two open clock-two families whose intrinsic prices can be reduced. -/
def cut (V : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 1099511627776 = 1099511627768 ∨
    n % 78364164096 = 44323773706 then n else V n

theorem cut_le {V : ℕ → ℕ} (floor : ∀ n, n ≤ V n) (n : ℕ) : cut V n ≤ V n := by
  unfold cut
  split <;> simp_all

theorem cut_floor {V : ℕ → ℕ} (floor : ∀ n, n ≤ V n) (n : ℕ) : n ≤ cut V n := by
  unfold cut
  split <;> simp_all

theorem cut_of_binary (V : ℕ → ℕ) {n : ℕ}
    (mark : n % 1099511627776 = 1099511627768) : cut V n = n := by
  simp [cut, mark]

theorem cut_of_half (V : ℕ → ℕ) {n : ℕ}
    (mark : n % 78364164096 = 44323773706) : cut V n = n := by
  simp [cut, mark]

theorem cut_of_off (V : ℕ → ℕ) {n : ℕ}
    (binary : n % 1099511627776 ≠ 1099511627768)
    (half : n % 78364164096 ≠ 44323773706) : cut V n = V n := by
  simp [cut, binary, half]

/-- The binary discount is confined to depth three. -/
theorem binary_depth {d u : ℕ} (odd : Odd u)
    (mark : (2^d*u) % 1099511627776 = 1099511627768) : d = 3 := by
  have low : d ≤ 3 := by
    by_contra h
    have dvd : 16 ∣ 2^d*u := (Nat.pow_dvd_pow 2 (show 4 ≤ d by omega)).trans (dvd_mul_right _ _)
    have hm := Nat.mod_eq_zero_of_dvd dvd
    omega
  have hu := Nat.odd_iff.mp odd
  interval_cases d <;> norm_num at mark ⊢ <;> omega

/-- Every physical profile touched by the binary discount has clock two. -/
theorem binary_only_clock {d D g u v : ℕ} (odd : Odd u) (hg : 2 ≤ g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (mark : (2^d*u)%1099511627776=1099511627768) : d=3 ∧ D=5 ∧ g=2 := by
  have hd := binary_depth odd mark
  subst d
  have um : u%8=7 := by norm_num at mark; omega
  have four : 4 ∣ 2^g*v := (Nat.pow_dvd_pow 2 hg).trans (dvd_mul_right _ _)
  have fm := Nat.mod_eq_zero_of_dvd four
  have DD : D=5 := by
    rcases phase with h | h
    · omega
    · norm_num at h
      subst D
      norm_num at shape
      omega
  subst D
  have gg : g=2 := by
    by_contra h
    have eight : 8 ∣ 2^g*v := (Nat.pow_dvd_pow 2 (show 3≤g by omega)).trans (dvd_mul_right _ _)
    have em := Nat.mod_eq_zero_of_dvd eight
    norm_num at shape
    omega
  exact ⟨rfl,rfl,gg⟩

#print axioms below_of_le
#print axioms binary_only_clock
end CollatzConjecture.TriplingRankDiscount
