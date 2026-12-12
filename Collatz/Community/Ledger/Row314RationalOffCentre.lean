import Mathlib

/-! Off-centre: a 3-adic obstruction to rational-return relations about centres a/d with
v3(a/d - 1) <= 1 (e.g. the expanding-word anchor -10/3). Companion to
`Row314BatchRationalReturns.arm`. -/

namespace Row314RationalOffCentre

/-- 3-adic obstruction to every rational-return relation (forward or reversed) at a centre a/d
    with v3(a/d - 1) ≤ 1: no two naturals ≡ 1 mod 9 can be the caller and helper of
    `Row314BatchRationalReturns.arm` (d*b = a+2^(j+p)*t, d*c = a+2^j*(3^o*t)) once o > 0.
    Here f = v3(a-d) and 3^(f+1) ∣ 9d says v3(a-d) - v3(d) ≤ 1. Swapping b and c gives the reversed case. -/
theorem no_return_at_bad_center {d a t : ℤ} {j p o f b c : ℕ} (ho : 0 < o)
    (hf : (3:ℤ)^f ∣ a - d) (hf1 : ¬ (3:ℤ)^(f+1) ∣ a - d) (hd : (3:ℤ)^(f+1) ∣ 9*d)
    (hb : b % 9 = 1) (hc : c % 9 = 1)
    (B : d*(b:ℤ) = a + 2^(j+p)*t) (C : d*(c:ℤ) = a + 2^j*(3^o*t)) : False := by
  have nine (x : ℕ) (hx : x % 9 = 1) : (3:ℤ)^(f+1) ∣ d*((x:ℤ) - 1) := by
    obtain ⟨q, hq⟩ := hd
    have h9 : (9:ℤ) ∣ (x:ℤ) - 1 := by omega
    obtain ⟨r, hr⟩ := h9
    exact ⟨q*r, by rw [hr]; linear_combination r*hq⟩
  have hb' := nine b hb
  have hc' := nine c hc
  have h1 : (3:ℤ)^f ∣ 2^(j+p)*t := by
    have e : (2:ℤ)^(j+p)*t = d*((b:ℤ)-1) - (a-d) := by linear_combination -B
    rw [e]; exact dvd_sub ((pow_dvd_pow 3 (Nat.le_succ f)).trans hb') hf
  have cop : IsCoprime ((3:ℤ)^f) ((2:ℤ)^(j+p)) := IsCoprime.pow ⟨1, -1, by norm_num⟩
  have ht : (3:ℤ)^f ∣ t := cop.dvd_of_dvd_mul_left h1
  have h2 : (3:ℤ)^(f+1) ∣ 2^j*(3^o*t) := by
    obtain ⟨q, hq⟩ := ht
    obtain ⟨o', rfl⟩ := Nat.exists_eq_add_of_lt ho
    exact ⟨2^j*3^o'*q, by rw [hq]; ring⟩
  apply hf1
  have e : a - d = d*((c:ℤ)-1) - 2^j*(3^o*t) := by linear_combination -C
  rw [e]; exact dvd_sub hc' h2

/-- The critical anchor B* = -10/3 (d = 3, a = -10): no forward or reversed return of any
    length relates two height-one naturals (≡ 1 mod 9) about it. -/
theorem critical_anchor_blocked {t : ℤ} {j p o b c : ℕ} (ho : 0 < o)
    (hb : b % 9 = 1) (hc : c % 9 = 1)
    (B : 3*(b:ℤ) = -10 + 2^(j+p)*t) (C : 3*(c:ℤ) = -10 + 2^j*(3^o*t)) : False :=
  no_return_at_bad_center (f := 0) ho (by norm_num) (by norm_num) (by norm_num) hb hc B C

end Row314RationalOffCentre
