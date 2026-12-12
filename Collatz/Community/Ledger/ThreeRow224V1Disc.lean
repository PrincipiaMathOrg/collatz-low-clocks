import Collatz.Community.Ledger.ThreeRow314Height41Classes

/-! Row 224 at the original Three rank, heights 19 and 21, shell `V = 1`, the 2-adic disc
`w ≡ -1 (mod 2^16)` (the accumulation point of the open set).

Connection to Collatz: this is a partial step result, not a proof of the conjecture. Under the sparse Below it settles the callback `P B <-> P (9B-1)` for row 224 at heights 19 and 21 in the shell `V = 1` on the disc `w = -1 mod 2^16` only, a step of the `noDivergentOrbit` / `noNontrivialCycle` chain; the rest of shell `V = 1` stays open. -/

namespace CollatzConjecture.ThreeRow224V1Disc
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeRow314Height41

/-- Class check for row 224 at height `j`, cofactor `n ≡ r (mod 2^t·9)`. -/
def check (j t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) : Bool :=
  let b0 := 20 + 2^(j+2)*r
  cert.all (okH b0 (2^(j+2+t)*9)) &&
    decide (walk (arm b0 (j+2+t) 2) cert = some (arm (9*b0-1) (j+2+t) 4))

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **Soundness of one checked row-224 class.** -/
theorem class_sound (j t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) (hc : check j t r cert = true)
    (k n m : ℕ) (hh : 56 + 72*k = 2^j*n) (hm : n = r + 2^t*9*m)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hall, hw⟩ := hc
  set b0 := 20 + 2^(j+2)*r with hb0
  have hb : 244 + 288*k = b0 + 2^(j+2+t)*9*m := by
    have h1 : 2^(j+2)*n = 4*(2^j*n) := by ring
    have h2 : 2^(j+2)*n = b0 + 2^(j+2+t)*9*m - 20 := by
      rw [hm, hb0]; ring_nf; omega
    omega
  have hB : Bottom (b0 + 2^(j+2+t)*9*m) := by rw [← hb]; unfold Bottom; omega
  rw [hb] at below ⊢
  have lo : P (b0 + 2^(j+2+t)*9*m) ↔ P ((arm b0 (j+2+t) 2).1 + 3^(arm b0 (j+2+t) 2).2*m) := by
    rw [show b0 + 2^(j+2+t)*9*m = b0 + 2^(j+2+t)*3^2*m by norm_num]
    exact arm_iff hp _ _ _ _
  have b1 : 1 ≤ b0 := by omega
  have up : P (9*(b0 + 2^(j+2+t)*9*m) - 1) ↔
      P ((arm (9*b0-1) (j+2+t) 4).1 + 3^(arm (9*b0-1) (j+2+t) 4).2*m) := by
    have : 9*(b0 + 2^(j+2+t)*9*m) - 1 = (9*b0 - 1) + 2^(j+2+t)*3^4*m := by
      have : 9*(2^(j+2+t)*9*m) = 2^(j+2+t)*3^4*m := by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo, up]
  exact walk_sound hp b0 _ m hB below cert _ _ hall hw

omit hp in
theorem ok19 : check 19 17 42805 [(71895963412,25,10),(11221074100,35,2),(887604436,25,6),(57581715403,12,18),(5055184891,18,12)] = true := by decide +kernel

omit hp in
theorem res19 (n : ℕ) (hV : (59049*n + 3) % 131072 = 0) : n % 131072 = 42805 := by
  have hA : (73113 * (59049*n + 3)) % 131072 = 0 := by
    rw [Nat.mul_mod, hV, Nat.mul_zero, Nat.zero_mod]
  have hB : 73113 * (59049*n + 3) = n + 219339 + 131072*(32938*n) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, show (73113:ℕ)*59049 = 1 + 131072*32938 from rfl,
      show (73113:ℕ)*3 = 219339 from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
      Nat.add_right_comm]
  rw [hB, Nat.add_mul_mod_self_left] at hA
  clear hV hB
  omega
omit hp in
theorem nine19 (k n : ℕ) (hh : 56 + 72*k = 524288*n) : n % 9 = 1 := by
  have e9 : (56 + 72*k) % 9 = 2 := by clear hh; omega
  have h1 : (524288*n) % 9 = 2 := by rw [← hh]; exact e9
  rw [Nat.mul_mod, show (524288:ℕ) % 9 = 2 from rfl] at h1
  clear hh e9
  omega
omit hp in
theorem cls19 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 3) % 2^17 = 0) :
    n % 1179648 = 42805 := by
  rw [show (2:ℕ)^19 = 524288 from rfl] at hh
  rw [show (3:ℕ)^10 = 59049 from rfl, show (2:ℕ)^17 = 131072 from rfl] at hV
  have h2 := res19 n hV
  have h9 := nine19 k n hh
  clear hh hV
  omega
omit hp in
theorem split19 (n : ℕ) (hr : n % 1179648 = 42805) : n = 42805 + 2^17*9*(n / 1179648) := by
  rw [show (2:ℕ)^17*9 = 1179648 from rfl]
  have := Nat.mod_add_div n 1179648
  omega

/-- **Row 224, height 19, shell `V = 1`, disc `w ≡ -1 (mod 2^16)`** where `3^10 n + 1 = 2w`
(equivalently `2^17 ∣ 3^10 n + 3`). One bought-helper chain covers every depth `v2(w+1) ≥ 16`. -/
theorem q224_j19_V1_disc (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 3) % 2^17 = 0)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) :=
  class_sound hp 19 17 42805 [(71895963412,25,10),(11221074100,35,2),(887604436,25,6),(57581715403,12,18),(5055184891,18,12)] ok19 k n (n / 1179648) hh (split19 n (cls19 k n hh hV)) below

omit hp in
theorem ok21 : check 21 17 975463 [(2045694181492,38,2),(60681602260,25,7),(3936607838155,12,19),(345600688123,18,13)] = true := by decide +kernel

omit hp in
theorem res21 (n : ℕ) (hV : (177147*n + 3) % 131072 = 0) : n % 131072 = 57959 := by
  have hA : (24371 * (177147*n + 3)) % 131072 = 0 := by
    rw [Nat.mul_mod, hV, Nat.mul_zero, Nat.zero_mod]
  have hB : 24371 * (177147*n + 3) = n + 73113 + 131072*(32938*n) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, show (24371:ℕ)*177147 = 1 + 131072*32938 from rfl,
      show (24371:ℕ)*3 = 73113 from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
      Nat.add_right_comm]
  rw [hB, Nat.add_mul_mod_self_left] at hA
  clear hV hB
  omega
omit hp in
theorem nine21 (k n : ℕ) (hh : 56 + 72*k = 2097152*n) : n % 9 = 7 := by
  have e9 : (56 + 72*k) % 9 = 2 := by clear hh; omega
  have h1 : (2097152*n) % 9 = 2 := by rw [← hh]; exact e9
  rw [Nat.mul_mod, show (2097152:ℕ) % 9 = 8 from rfl] at h1
  clear hh e9
  omega
omit hp in
theorem cls21 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 3) % 2^17 = 0) :
    n % 1179648 = 975463 := by
  rw [show (2:ℕ)^21 = 2097152 from rfl] at hh
  rw [show (3:ℕ)^11 = 177147 from rfl, show (2:ℕ)^17 = 131072 from rfl] at hV
  have h2 := res21 n hV
  have h9 := nine21 k n hh
  clear hh hV
  omega
omit hp in
theorem split21 (n : ℕ) (hr : n % 1179648 = 975463) : n = 975463 + 2^17*9*(n / 1179648) := by
  rw [show (2:ℕ)^17*9 = 1179648 from rfl]
  have := Nat.mod_add_div n 1179648
  omega

/-- **Row 224, height 21, shell `V = 1`, disc `w ≡ -1 (mod 2^16)`** where `3^11 n + 1 = 2w`
(equivalently `2^17 ∣ 3^11 n + 3`). One bought-helper chain covers every depth `v2(w+1) ≥ 16`. -/
theorem q224_j21_V1_disc (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 3) % 2^17 = 0)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) :=
  class_sound hp 21 17 975463 [(2045694181492,38,2),(60681602260,25,7),(3936607838155,12,19),(345600688123,18,13)] ok21 k n (n / 1179648) hh (split21 n (cls21 k n hh hV)) below

#print axioms q224_j19_V1_disc
#print axioms q224_j21_V1_disc

end CollatzConjecture.ThreeRow224V1Disc
