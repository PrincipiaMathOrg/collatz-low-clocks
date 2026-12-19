import Mathlib

/-!
# The ternary sieve for early-arm relays

Part lean-845025ac14b5, the "necessary congruences" section of kelvinleung's note n-2e526edaad.

Buyer `B = 10 + 144k`, `W = 134 + 1944k`, clock `d`, `G = 4^(d+1) W + 1`.  A physical early
contact with a helper of first height `h` and second height `L` means
`G = 3^(L+1) r` and `2^(L+1) r - 1 = 3^(h+2) w` (stated without subtraction).

* `early_congr` : `2^(L+1) G = 3^(L+1) + 3^(h+L+3) w` (so `G ≡ (3/2)^(L+1) mod 3^(u+3)`,
  `u = h + L`).
* `same_index` : put `U = m + 2`.  Two physical contacts at the same clock `d`, both with
  `U ≤ h + L`, and the same index `min L (U+2)` have `k ≡ k' [MOD 3^m]` (`m = U - 2`).
  This uses `1944 = 8 * 3^5`.
* `at_most_classes` : hence there is a function `cls` with `k % 3^m = cls (min L (m+4))` for
  every physical contact with `m + 2 ≤ h + L`: the residues of `k` modulo `3^(U-2)` lie in at
  most `U + 3` classes (indices `0, …, U+2`).

Not in this file: the price bound `u_c > 2d` from affordability (enters as the hypothesis
`U ≤ h + L`), and the counting/density estimates of the note.
-/

namespace CollatzConjecture.EarlyArmTernarySieve

theorem early_congr (d k L h r w : ℕ) (hG : 4^(d+1)*(134+1944*k) + 1 = 3^(L+1)*r)
    (hr : 2^(L+1)*r = 3^(h+2)*w + 1) :
    2^(L+1)*(4^(d+1)*(134+1944*k) + 1) = 3^(L+1) + 3^(h+L+3)*w := by
  rw [hG]
  calc 2^(L+1)*(3^(L+1)*r) = 3^(L+1)*(2^(L+1)*r) := by ring
    _ = 3^(L+1)*(3^(h+2)*w + 1) := by rw [hr]
    _ = 3^(L+1) + 3^(h+L+3)*w := by ring

theorem cop32 : IsCoprime (3:ℤ) 2 := ⟨1, -1, by norm_num⟩

theorem dvd_core (m d k L h r w : ℕ) (hG : 4^(d+1)*(134+1944*k) + 1 = 3^(L+1)*r)
    (hr : 2^(L+1)*r = 3^(h+2)*w + 1) (hu : m + 2 ≤ h + L) :
    (3:ℤ)^(m+5) ∣ 2^(L+1)*((4:ℤ)^(d+1)*(134+1944*(k:ℤ)) + 1) - 3^(L+1) := by
  have e := congrArg (Nat.cast : ℕ → ℤ) (early_congr d k L h r w hG hr)
  push_cast at e
  rw [e, add_sub_cancel_left]
  exact Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _

theorem G_dvd_of_large (m d k L h r w : ℕ) (hG : 4^(d+1)*(134+1944*k) + 1 = 3^(L+1)*r)
    (hr : 2^(L+1)*r = 3^(h+2)*w + 1) (hu : m + 2 ≤ h + L) (hL : m + 4 ≤ L) :
    (3:ℤ)^(m+5) ∣ (4:ℤ)^(d+1)*(134+1944*(k:ℤ)) + 1 := by
  have a := dvd_core m d k L h r w hG hr hu
  have b : (3:ℤ)^(m+5) ∣ 3^(L+1) := pow_dvd_pow 3 (by omega)
  have c := dvd_add a b
  rw [sub_add_cancel] at c
  exact (IsCoprime.pow cop32 : IsCoprime ((3:ℤ)^(m+5)) (2^(L+1))).dvd_of_dvd_mul_left c

theorem same_index (m d k k' L L' h h' r r' w w' : ℕ)
    (hG : 4^(d+1)*(134+1944*k) + 1 = 3^(L+1)*r) (hr : 2^(L+1)*r = 3^(h+2)*w + 1)
    (hG' : 4^(d+1)*(134+1944*k') + 1 = 3^(L'+1)*r') (hr' : 2^(L'+1)*r' = 3^(h'+2)*w' + 1)
    (hu : m + 2 ≤ h + L) (hu' : m + 2 ≤ h' + L')
    (idx : min L (m+4) = min L' (m+4)) : k % 3^m = k' % 3^m := by
  have hGG : (3:ℤ)^(m+5) ∣ ((4:ℤ)^(d+1)*(134+1944*(k:ℤ)) + 1) -
      ((4:ℤ)^(d+1)*(134+1944*(k':ℤ)) + 1) := by
    by_cases hL : m + 4 ≤ L
    · have hL' : m + 4 ≤ L' := by omega
      exact dvd_sub (G_dvd_of_large m d k L h r w hG hr hu hL)
        (G_dvd_of_large m d k' L' h' r' w' hG' hr' hu' hL')
    · have hLL : L' = L := by omega
      rw [hLL] at hG' hr' hu'
      have a := dvd_core m d k L h r w hG hr hu
      have b := dvd_core m d k' L h' r' w' hG' hr' hu'
      have c := dvd_sub a b
      have e : (2^(L+1)*((4:ℤ)^(d+1)*(134+1944*(k:ℤ)) + 1) - 3^(L+1)) -
          (2^(L+1)*((4:ℤ)^(d+1)*(134+1944*(k':ℤ)) + 1) - 3^(L+1)) =
          2^(L+1)*(((4:ℤ)^(d+1)*(134+1944*(k:ℤ)) + 1) -
            ((4:ℤ)^(d+1)*(134+1944*(k':ℤ)) + 1)) := by ring
      rw [e] at c
      exact (IsCoprime.pow cop32 : IsCoprime ((3:ℤ)^(m+5)) (2^(L+1))).dvd_of_dvd_mul_left c
  have e2 : ((4:ℤ)^(d+1)*(134+1944*(k:ℤ)) + 1) - ((4:ℤ)^(d+1)*(134+1944*(k':ℤ)) + 1) =
      3^5 * (2^(2*d+5) * ((k:ℤ) - k')) := by
    have p : (2:ℤ)^(2*d+5) = 4^(d+1)*8 := by
      rw [show 2*d+5 = 2*(d+1) + 3 by ring, pow_add, pow_mul]
      norm_num
    rw [p]
    ring
  rw [e2, show (3:ℤ)^(m+5) = 3^5 * 3^m by ring] at hGG
  have h1 : (3:ℤ)^m ∣ 2^(2*d+5) * ((k:ℤ) - k') :=
    (mul_dvd_mul_iff_left (by norm_num : (3:ℤ)^5 ≠ 0)).mp hGG
  have h2 : (3:ℤ)^m ∣ (k:ℤ) - k' :=
    (IsCoprime.pow cop32 : IsCoprime ((3:ℤ)^m) (2^(2*d+5))).dvd_of_dvd_mul_left h1
  have h3 : Nat.ModEq (3^m) k k' := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [← neg_sub]
    exact (dvd_neg).mpr h2
  exact h3

/-- Physical early contact at clock `d` for `k`, with index `i = min L (m+4)` and
`m + 2 ≤ h + L`. -/
def Phys (m d i k : ℕ) : Prop :=
  ∃ L h r w : ℕ, 4^(d+1)*(134+1944*k) + 1 = 3^(L+1)*r ∧ 2^(L+1)*r = 3^(h+2)*w + 1 ∧
    m + 2 ≤ h + L ∧ min L (m+4) = i

/-- At most `U + 3 = m + 5` residue classes of `k` modulo `3^m`: the residue is a function of
the index `min L (m+4) ∈ {0, …, m+4}`. -/
theorem at_most_classes (m d : ℕ) : ∃ cls : ℕ → ℕ, ∀ k L h r w : ℕ,
    4^(d+1)*(134+1944*k) + 1 = 3^(L+1)*r → 2^(L+1)*r = 3^(h+2)*w + 1 → m + 2 ≤ h + L →
    k % 3^m = cls (min L (m+4)) := by
  classical
  refine ⟨fun i => if hx : ∃ k, Phys m d i k then (Classical.choose hx) % 3^m else 0, ?_⟩
  intro k L h r w hG hr hu
  have hx : ∃ k, Phys m d (min L (m+4)) k := ⟨k, L, h, r, w, hG, hr, hu, rfl⟩
  show k % 3^m = (if hx : ∃ k, Phys m d (min L (m+4)) k then (Classical.choose hx) % 3^m else 0)
  rw [dif_pos hx]
  obtain ⟨L', h', r', w', hG', hr', hu', hi⟩ := Classical.choose_spec hx
  exact same_index m d k _ L L' h h' r r' w w' hG hr hG' hr' hu hu' hi.symm

#print axioms same_index
#print axioms at_most_classes

end CollatzConjecture.EarlyArmTernarySieve
