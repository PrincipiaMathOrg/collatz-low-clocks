import Collatz.Community.Ledger.TriplingMersenneClockCore
import Collatz.Ledger.OddMergerObstruction

/-! Synchronization after the Mersenne center. The general statement
applies whenever both starting values plus one are odd multiples of a
large common factor. It uses the ledger's bounds for shortcut iterates. -/
namespace CollatzConjecture.TriplingMersennePostSynchronization

private theorem slope_odd (k n : ℕ) : Odd (shortcutSlope k n) := by
  rw [shortcutSlope_eq_three_pow]
  exact (show Odd (3:ℕ) by decide).pow

/-- Scaling by an additional binary denominator preserves an error
strictly smaller than the power of three at the common horizon. -/
private theorem envelope {n C X : ℕ} (hn : n+1=C*X) (k d : ℕ) :
    let a := 2^d*(C*shortcutSlope k n)
    a*X ≤ 2^(k+d)*(shortcutStep^[k] n+1) ∧
    2^(k+d)*(shortcutStep^[k] n+1) < a*X+3^(k+d) := by
  dsimp only
  obtain ⟨low,high⟩ := shortcutIterate_add_one_bounds k n
  have pos : 0 < shortcutSlope k n := by rw [shortcutSlope_eq_three_pow]; positivity
  have high' : 2^k*(shortcutStep^[k] n+1) < shortcutSlope k n*(n+1)+3^k := by
    rw [Nat.mul_succ (shortcutSlope k n) n]
    omega
  have b : 2^(k+d)*(shortcutStep^[k] n+1) = 2^d*(2^k*(shortcutStep^[k] n+1)) := by
    rw [pow_add]
    ring
  have a : 2^d*(C*shortcutSlope k n)*X = 2^d*(shortcutSlope k n*(n+1)) := by
    rw [hn]
    ring
  rw [a,b]
  refine ⟨Nat.mul_le_mul_left _ low,?_⟩
  have e : 2^d*3^k ≤ (3:ℕ)^(k+d) := by
    rw [pow_add, Nat.mul_comm (3^k)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)
  have lt := Nat.mul_lt_mul_of_pos_left high' (Nat.two_pow_pos d)
  rw [Nat.mul_add (2^d) (shortcutSlope k n*(n+1)) (3^k)] at lt
  omega

private theorem unique_bucket {a b X V : ℕ} (ha : a*X ≤ V) (ua : V < a*X+X)
    (hb : b*X ≤ V) (ub : V < b*X+X) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · have := Nat.mul_le_mul_right X h
    rw [Nat.succ_mul] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_right X h
    rw [Nat.succ_mul] at this
    omega

private theorem ordered {n m A B X p q : ℕ} (hn : n+1=A*X) (hm : m+1=B*X)
    (oa : Odd A) (le : q ≤ p) (width : 3^p ≤ X)
    (meet : shortcutStep^[p] n = shortcutStep^[q] m) :
    p=q ∧ A*shortcutSlope p n=B*shortcutSlope q m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have ⟨la,ua⟩ := envelope hn (q+d) 0
  have ⟨lb,ub⟩ := envelope hm q d
  simp only [pow_zero, one_mul, Nat.add_zero] at la ua
  rw [meet] at la ua
  have coeff : A*shortcutSlope (q+d) n = 2^d*(B*shortcutSlope q m) :=
    unique_bucket la (by omega) lb (by omega)
  cases d with
  | zero => simpa using coeff
  | succ d =>
    have odd := oa.mul (slope_odd (q+(d+1)) n)
    obtain ⟨t, ht⟩ := odd
    have e : 2^(d+1)*(B*shortcutSlope q m) = 2*(2^d*(B*shortcutSlope q m)) := by
      rw [pow_succ]
      ring
    rw [e] at coeff
    omega

/-- Any meeting below this common-factor threshold is synchronous. The
two affine leading coefficients also agree at that clock. -/
theorem synchronize {n m A B X p q : ℕ} (hn : n+1=A*X) (hm : m+1=B*X)
    (oa : Odd A) (ob : Odd B) (width : 3^(max p q) ≤ X)
    (meet : shortcutStep^[p] n = shortcutStep^[q] m) :
    p=q ∧ A*shortcutSlope p n=B*shortcutSlope q m := by
  rcases le_total q p with h|h
  · exact ordered hn hm oa h (by simpa [max_eq_left h] using width) meet
  · obtain ⟨ht,hc⟩ := ordered hm hn ob h (by simpa [max_eq_right h] using width) meet.symm
    exact ⟨ht.symm,hc.symm⟩

/-- At the two physical center exits, the shorter arm accumulates exactly
three additional odd steps by the unique possible meeting clock. -/
theorem post_center {J p q : ℕ} (h : max p q ≤ J-3)
    (meet : shortcutStep^[p] (27*3^(J-3)-1) = shortcutStep^[q] (3^(J-3)-1)) :
    p=q ∧ shortcutOddCount q (3^(J-3)-1) =
      3+shortcutOddCount p (27*3^(J-3)-1) := by
  have px : 0 < (3:ℕ)^(J-3) := by positivity
  obtain ⟨clock,coeff⟩ := synchronize (A:=27) (B:=1) (X:=3^(J-3))
    (by omega) (by omega) (by decide) (by decide)
    (Nat.pow_le_pow_right (by decide) h) meet
  simp only [one_mul,shortcutSlope_eq_three_pow] at coeff
  have eq : (3:ℕ)^(3+shortcutOddCount p (27*3^(J-3)-1)) =
      3^(shortcutOddCount q (3^(J-3)-1)) := by
    rw [pow_add]
    exact coeff
  refine ⟨clock, ?_⟩
  apply Nat.le_antisymm
  · by_contra! lt
    have := Nat.pow_lt_pow_right (by decide : 1 < 3) lt
    omega
  · by_contra! lt
    have := Nat.pow_lt_pow_right (by decide : 1 < 3) lt
    omega

#print axioms synchronize
#print axioms post_center
end CollatzConjecture.TriplingMersennePostSynchronization
