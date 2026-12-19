import Collatz.Community.Ledger.ThreeRow314Height41NearShellV2
import Collatz.Community.Ledger.ThreeRow314Height41NearShellV1

/-! # Row 314, height 41: two nested near-shell families

Proves, under the original-rank sparse Below, the callback `P (82+288k) <-> P (9(82+288k)-1)` for
`46 + 162k = 2^41 n` in two families of shells (`hs : 3^22 n + 1 = 2^V w`):
* `A41Nested25.q314_a41_v25`: `V = 3j + 20`, `H = 3^(2j+14) w = 25 (mod 32)`. Nested join on the
  landed chains A/B/U of `ThreeRow314Height41NearShellV2`: `9H - 1 = 2^(i+5) p`, `e = 3^(i+1) p`.
  For `V = 5 (mod 6)` this lies in the open near half `H = 1 (mod 4)`.
* `A41Nested13.q314_a41_v0_13`: `V = 3j + 9`, `G = 3^(2j+6) w = 13 (mod 32)`. Uses the landed cores of
  `NearShellV2` (chain A) and `NearShellV1` (chain E) unchanged; `27G + 1 = 2^(i+5) p`, `e = 3^i p`.
  For `V = 3 (mod 6)` this lies inside the open near half.

Credits: landed `ThreeRow314Height41NearShellV2` (cores, `ThreeRow314Height41NearV2k`,
`ThreeRow314Height41NearV4`), `ThreeRow314Height41NearShellV1`, `ThreeRow314Height41FarShell`
(`coords`), `ThreeRow314Height22FarShell` (`esc_iff`), `TriplingNineStackedThree`,
`ThreeGradeLadder`, `ThreeOriginalPrices`.

Connection to Collatz: these are partial step results, not a proof of the conjecture. Each closes
the sparse-Below callback for row 314, height 41 on one more residue class of shells, shrinking the
open near half of one row in the `noDivergentOrbit` / `noNontrivialCycle` chain; other near
classes remain open.
-/

namespace CollatzConjecture.A41Nested25
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices
open CollatzConjecture.ThreeRow314Height22FarShell (esc_iff two_odd two_even)
open CollatzConjecture.ThreeRow314Height41NearV2k (eqv sodd seven split2 core sideU sideA sideB)
open CollatzConjecture.ThreeRow314Height41FarShell (coords)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- `H ≡ 25 (mod 32)`: `12H - 7` or `4H - 7` joins `9H - 7`; `9H - 1 = 2^(i+5) p`, `e = 3^(i+1) p`. -/
theorem nested25 (H : ℕ) (h : H % 32 = 25) :
    (P (12*H - 7) ↔ P (9*H - 7)) ∨ (P (4*H - 7) ↔ P (9*H - 7)) := by
  obtain ⟨N, hN⟩ : ∃ N, 9*H - 1 = 32*N := ⟨(9*H - 1)/32, by omega⟩
  obtain ⟨i, p, hNp, hp2⟩ := split2 N (by omega)
  have p1 : 1 ≤ p := by omega
  obtain ⟨e, he⟩ : ∃ e, e = 3^(i+1)*p := ⟨_, rfl⟩
  have eodd : e % 2 = 1 := by
    rw [he]; exact Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (Nat.odd_iff.mpr hp2))
  have hU : P (9*H - 7) ↔ P (3*e - 1) := by
    have t : 2^(i+1)*(3*p) = 6*N := by rw [hNp]; ring
    calc P (9*H - 7) ↔ P (2*(1 + 2*(8*N - 2))) := eqv (by omega)
      _ ↔ P (1 + 2*(8*N - 2)) := seven hp _
      _ ↔ P (2 + 3*(8*N - 2)) := sodd hp _
      _ ↔ P (4*(2^(i+1)*(3*p) - 1)) := eqv (by rw [t]; omega)
      _ ↔ P (2^(i+1)*(3*p) - 1) := two_even hp _
      _ ↔ P (3^(i+1)*(3*p) - 1) := esc_iff hp _ _ (by omega)
      _ ↔ P (3*e - 1) := eqv (by rw [he]; ring_nf)
  have hA : P (12*H - 7) ↔ P (9*e - 1) := by
    have t : 2^(i+3)*p = 8*N := by rw [hNp]; ring
    calc P (12*H - 7) ↔ P (1 + 2*(6*H - 4)) := eqv (by omega)
      _ ↔ P (2 + 3*(6*H - 4)) := sodd hp _
      _ ↔ P (2*(4*(2^(i+3)*p - 1))) := eqv (by rw [t]; omega)
      _ ↔ P (4*(2^(i+3)*p - 1)) := seven hp _
      _ ↔ P (2^(i+3)*p - 1) := two_even hp _
      _ ↔ P (3^(i+3)*p - 1) := esc_iff hp _ _ p1
      _ ↔ P (9*e - 1) := eqv (by rw [he]; ring_nf)
  have hB : P (4*H - 7) ↔ P (e - 1) := by
    obtain ⟨a, ha⟩ : ∃ a, 3*H = 7 + 4*a := ⟨(3*H - 7)/4, by omega⟩
    have t : 2^i*(3*p) = 3*N := by rw [hNp]; ring
    calc P (4*H - 7) ↔ P (1 + 2*(2*H - 4)) := eqv (by omega)
      _ ↔ P (2 + 3*(2*H - 4)) := sodd hp _
      _ ↔ P (2*(2*(1 + 2*a))) := eqv (by omega)
      _ ↔ P (2*(1 + 2*a)) := seven hp _
      _ ↔ P (1 + 2*a) := seven hp _
      _ ↔ P (2 + 3*a) := sodd hp _
      _ ↔ P (1 + 2*(4*N - 2)) := eqv (by omega)
      _ ↔ P (2 + 3*(4*N - 2)) := sodd hp _
      _ ↔ P (4*(2^i*(3*p) - 1)) := eqv (by rw [t]; omega)
      _ ↔ P (2^i*(3*p) - 1) := two_even hp _
      _ ↔ P (3^i*(3*p) - 1) := esc_iff hp _ _ (by omega)
      _ ↔ P (e - 1) := eqv (by rw [he]; ring_nf)
  have h13 : e % 4 = 1 ∨ e % 4 = 3 := by omega
  rcases h13 with h1 | h3
  · left
    obtain ⟨a, ha⟩ : ∃ a, 3*e = 4*a + 3 := ⟨(3*e - 3)/4, by omega⟩
    rw [hA, hU, show 9*e - 1 = 4*(3*a + 2) by omega, show 3*e - 1 = 4*a + 2 by omega,
      two_even hp, two_odd hp]
  · right
    obtain ⟨a, ha⟩ : ∃ a, e = 4*a + 3 := ⟨e/4, by omega⟩
    rw [hB, hU, show e - 1 = 4*a + 2 by omega, show 3*e - 1 = 4*(3*a + 2) by omega,
      two_odd hp, two_even hp]

/-- **Row 314, height 41, shells `V = 3j + 20` with `H = 3^(2j+14) w ≡ 25 (mod 32)`**. -/
theorem q314_a41_v25 (k n j w : ℕ) (h : 46 + 162*k = 2^41*n)
    (hs : 3^22*n + 1 = 2^(3*j+20)*w)
    (hH : 3^(2*j+14)*w % 32 = 25)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  obtain ⟨H, hHd⟩ : ∃ H, H = 3^(2*j+14)*w := ⟨_, rfl⟩
  rw [← hHd] at hH
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hHd; rw [hHd] at hH; omega
    · exact h0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^(3*j+13)*w := ⟨_, rfl⟩
  have hs' : 31381059609*n + 1 = 128*Y := by
    rw [hY, show 128*(2^(3*j+13)*w) = 2^(3*j+20)*w by ring, ← hs]; norm_num
  have h' : 46 + 162*k = 2199023255552*n := by rw [h]; norm_num
  obtain ⟨z, -, hYz, hkz⟩ := coords k n Y h' hs'
  have eu : P (6561*Y - 14) ↔ P (9*H - 7) := by rw [hY, hHd]; exact sideU hp j w w1
  have eA : P (6561*Y - 10) ↔ P (12*H - 7) := by rw [hY, hHd]; exact sideA hp j w w1
  have eB : P (59049*Y - 187) ↔ P (4*H - 7) := by rw [hY, hHd]; exact sideB hp j w w1
  have jj : (P (6561*Y - 10) ↔ P (6561*Y - 14)) ∨ (P (59049*Y - 187) ↔ P (6561*Y - 14)) := by
    rcases nested25 hp H hH with jA | jB
    · exact Or.inl (eA.trans (jA.trans eu.symm))
    · exact Or.inr (eB.trans (jB.trans eu.symm))
  exact core hp k z Y hYz hkz below jj

#print axioms q314_a41_v25

end CollatzConjecture.A41Nested25

namespace CollatzConjecture.A41Nested13
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices
open CollatzConjecture.ThreeRow314Height22FarShell (esc_iff two_odd two_even)
open CollatzConjecture.ThreeRow314Height41NearV2k (eqv sodd seven split2 esc5)
open CollatzConjecture.ThreeRow314Height41FarShell (coords)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- `G ≡ 13 (mod 32)`: `27G - 7` or `4G - 7` joins `18G - 7`; `27G + 1 = 2^(i+5) p`, `e = 3^i p`. -/
theorem nested13 (G : ℕ) (h : G % 32 = 13) :
    (P (27*G - 7) ↔ P (18*G - 7)) ∨ (P (4*G - 7) ↔ P (18*G - 7)) := by
  obtain ⟨N, hN⟩ : ∃ N, 27*G + 1 = 32*N := ⟨(27*G + 1)/32, by omega⟩
  obtain ⟨i, p, hNp, hp2⟩ := split2 N (by omega)
  have p1 : 1 ≤ p := by omega
  obtain ⟨e, he⟩ : ∃ e, e = 3^i*p := ⟨_, rfl⟩
  have eodd : e % 2 = 1 := by
    rw [he]; exact Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (Nat.odd_iff.mpr hp2))
  have hU : P (18*G - 7) ↔ P (3*e - 1) := by
    have t : 2^i*(3*p) = 3*N := by rw [hNp]; ring
    calc P (18*G - 7) ↔ P (1 + 2*(9*G - 4)) := eqv (by omega)
      _ ↔ P (2 + 3*(9*G - 4)) := sodd hp _
      _ ↔ P (1 + 2*(16*N - 6)) := eqv (by omega)
      _ ↔ P (2 + 3*(16*N - 6)) := sodd hp _
      _ ↔ P (4*(4*(2^i*(3*p) - 1))) := eqv (by rw [t]; omega)
      _ ↔ P (4*(2^i*(3*p) - 1)) := two_even hp _
      _ ↔ P (2^i*(3*p) - 1) := two_even hp _
      _ ↔ P (3^i*(3*p) - 1) := esc_iff hp _ _ (by omega)
      _ ↔ P (3*e - 1) := eqv (by rw [he]; ring_nf)
  have hA : P (27*G - 7) ↔ P (9*e - 1) := by
    have t : 2^(i+2)*p = 4*N := by rw [hNp]; ring
    calc P (27*G - 7) ↔ P (4*(2*(2^(i+2)*p - 1))) := eqv (by rw [t]; omega)
      _ ↔ P (2*(2^(i+2)*p - 1)) := two_even hp _
      _ ↔ P (2^(i+2)*p - 1) := seven hp _
      _ ↔ P (3^(i+2)*p - 1) := esc_iff hp _ _ p1
      _ ↔ P (9*e - 1) := eqv (by rw [he]; ring_nf)
  have hE : P (4*G - 7) ↔ P (e - 1) := by
    obtain ⟨a, ha⟩ : ∃ a, 3*G = 7 + 4*a := ⟨(3*G - 7)/4, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, 2 + 3*a = 2*(1 + 2*b) := ⟨(3*a)/4, by omega⟩
    calc P (4*G - 7) ↔ P (1 + 2*(2*G - 4)) := eqv (by omega)
      _ ↔ P (2 + 3*(2*G - 4)) := sodd hp _
      _ ↔ P (2*(2*(1 + 2*a))) := eqv (by omega)
      _ ↔ P (2*(1 + 2*a)) := seven hp _
      _ ↔ P (1 + 2*a) := seven hp _
      _ ↔ P (2 + 3*a) := sodd hp _
      _ ↔ P (2*(1 + 2*b)) := eqv hb
      _ ↔ P (1 + 2*b) := seven hp _
      _ ↔ P (2 + 3*b) := sodd hp _
      _ ↔ P (2*(2^i*p - 1)) := eqv (by rw [← hNp]; omega)
      _ ↔ P (2^i*p - 1) := seven hp _
      _ ↔ P (3^i*p - 1) := esc_iff hp _ _ p1
      _ ↔ P (e - 1) := eqv (by rw [he])
  have h13 : e % 4 = 1 ∨ e % 4 = 3 := by omega
  rcases h13 with h1 | h3
  · left
    obtain ⟨a, ha⟩ : ∃ a, 3*e = 4*a + 3 := ⟨(3*e - 3)/4, by omega⟩
    rw [hA, hU, show 9*e - 1 = 4*(3*a + 2) by omega, show 3*e - 1 = 4*a + 2 by omega,
      two_even hp, two_odd hp]
  · right
    obtain ⟨a, ha⟩ : ∃ a, e = 4*a + 3 := ⟨e/4, by omega⟩
    rw [hE, hU, show e - 1 = 4*a + 2 by omega, show 3*e - 1 = 4*(3*a + 2) by omega,
      two_odd hp, two_even hp]

/-- `U` side for `V = 3j + 9`: `6561·2^(3j+2) w - 14 ↦ 18G - 7`. -/
theorem side0U (j w : ℕ) (w1 : 1 ≤ w) :
    P (6561*(2^(3*j+2)*w) - 14) ↔ P (18*(3^(2*j+6)*w) - 7) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 13122*w := ⟨_, rfl⟩
  have e1 : 6561*(2^(3*j+2)*w) = 2*(2^(3*j)*c) := by rw [hc]; ring
  have e2 : 18*(3^(2*j+6)*w) = 3^(2*j)*c := by rw [hc]; ring
  have p : 1 ≤ c := by omega
  have q : 7 ≤ 2^(3*j)*c := le_trans (by omega : 7 ≤ c) (Nat.le_mul_of_pos_left c (by positivity))
  rw [e1, e2]
  have r : 2*(2^(3*j)*c) - 14 = 2*(2^(3*j)*c - 7) := by
    generalize 2^(3*j)*c = X at q ⊢; omega
  rw [r, seven hp]
  exact esc5 hp _ _ p

/-- Chain A side for `V = 3j + 9`: `6561·2^(3j+2) w - 10 ↦ 27G - 7`. -/
theorem side0A (j w : ℕ) (w1 : 1 ≤ w) :
    P (6561*(2^(3*j+2)*w) - 10) ↔ P (27*(3^(2*j+6)*w) - 7) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 19683*w := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2^(3*j)*(6561*w) := ⟨_, rfl⟩
  have e1 : 6561*(2^(3*j+2)*w) = 2*(2*A) := by rw [hA]; ring
  have e2 : 27*(3^(2*j+6)*w) = 3^(2*j)*c := by rw [hc]; ring
  have e3 : 3*A = 2^(3*j)*c := by rw [hA, hc]; ring
  have p : 1 ≤ c := by omega
  have A3 : 3 ≤ A := by
    rw [hA]; exact le_trans (by omega : 3 ≤ 6561*w) (Nat.le_mul_of_pos_left _ (by positivity))
  rw [e1, e2]
  calc P (2*(2*A) - 10) ↔ P (2*(2*A - 5)) := eqv (by omega)
    _ ↔ P (2*A - 5) := seven hp _
    _ ↔ P (1 + 2*(A - 3)) := eqv (by omega)
    _ ↔ P (2 + 3*(A - 3)) := sodd hp _
    _ ↔ P (2^(3*j)*c - 7) := eqv (by rw [← e3]; omega)
    _ ↔ P (3^(2*j)*c - 7) := esc5 hp _ _ p

/-- Chain E side for `V = 3j + 9`: `729·2^(3j+2) w - 7 ↦ 4G - 7`. -/
theorem side0E (j w : ℕ) (w1 : 1 ≤ w) :
    P (729*(2^(3*j+2)*w) - 7) ↔ P (4*(3^(2*j+6)*w) - 7) := by
  have e1 : 729*(2^(3*j+2)*w) = 2^(3*j)*(2916*w) := by ring
  have e2 : 4*(3^(2*j+6)*w) = 3^(2*j)*(2916*w) := by ring
  rw [e1, e2]
  exact esc5 hp _ _ (by omega)

/-- **Row 314, height 41, shells `V = 3j + 9` with `G = 3^(2j+6) w ≡ 13 (mod 32)`**. -/
theorem q314_a41_v0_13 (k n j w : ℕ) (h : 46 + 162*k = 2^41*n)
    (hs : 3^22*n + 1 = 2^(3*j+9)*w)
    (hG : 3^(2*j+6)*w % 32 = 13)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  obtain ⟨G, hGd⟩ : ∃ G, G = 3^(2*j+6)*w := ⟨_, rfl⟩
  rw [← hGd] at hG
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hGd; rw [hGd] at hG; omega
    · exact h0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^(3*j+2)*w := ⟨_, rfl⟩
  have hs' : 31381059609*n + 1 = 128*Y := by
    rw [hY, show 128*(2^(3*j+2)*w) = 2^(3*j+9)*w by ring, ← hs]; norm_num
  have h' : 46 + 162*k = 2199023255552*n := by rw [h]; norm_num
  obtain ⟨z, -, hYz, hkz⟩ := coords k n Y h' hs'
  have eu : P (6561*Y - 14) ↔ P (18*G - 7) := by rw [hY, hGd]; exact side0U hp j w w1
  have eA : P (6561*Y - 10) ↔ P (27*G - 7) := by rw [hY, hGd]; exact side0A hp j w w1
  have eE : P (729*Y - 7) ↔ P (4*G - 7) := by rw [hY, hGd]; exact side0E hp j w w1
  rcases nested13 hp G hG with jA | jE
  · exact ThreeRow314Height41NearV2k.core hp k z Y hYz hkz below
      (Or.inl (eA.trans (jA.trans eu.symm)))
  · exact ThreeRow314Height41NearV4.core hp k z Y hYz hkz below
      (Or.inl (eE.trans (jE.trans eu.symm)))

#print axioms q314_a41_v0_13

end CollatzConjecture.A41Nested13
