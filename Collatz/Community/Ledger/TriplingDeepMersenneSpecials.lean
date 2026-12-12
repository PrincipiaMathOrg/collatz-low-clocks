import Collatz.Community.Ledger.TriplingDeepRowZeroWindow

/-!
# Deep Mersenne tower parents: the two 2-adically Mersenne original rows drop

Lean part lean-5531059ab858 (classification, special rows). Fix `L ≥ 78`, `s > 0`,
`e = 2·3^(L+1)·s`, `3^(L+2)·w + 1 = 2^e`, `243k + 17 = 2^L·w`. Two original rows of
`paperRequests` can meet the parent `10 + 144k` with a source that is `-1` modulo every
power of two the parent fixes:

* `⟨507903, 497664, 150490, 147456⟩`: the source is `33 + 486k = 2^(L+1)·w - 1`.
  Its orbit is the odd tower to `3^(L+1)·w - 1`, then `3` steps to `2^(e-3)`, then halvings;
  it is below the source at index `3L + 4`.
* `⟨561151, 497664, 1330138, 1179648⟩`: the source is `(13 + 243k)/4 = 2^(L-2)·w - 1`.
  Its orbit is the odd tower to `3^(L-2)·w - 1`, then `6` steps to `2^(e-6) + 1`, then
  pairs `4X + 1 ↦ 3X + 1`; it is below the source at index `5L + 12`.

Both indices are at most the binary length of the source, so the bounded descent test of
both rows returns `true` (`special_drops`): neither row has a live source at the parent.
-/

namespace CollatzConjecture.TriplingDeepMersenneSpecials
open Function TriplingAffineRoute TriplingOneFamilySparseRequests TriplingDeepRowZeroWindow

private theorem stepMod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  show (if Even n then n / 2 else (3 * n + 1) / 2) = _
  simp only [Nat.even_iff]

/-- Halvings. -/
theorem halve : ∀ t m, shortcutStep^[t] (2^t * m) = m
  | 0, m => by simp
  | t+1, m => by
      rw [iterate_succ_apply]
      have h : shortcutStep (2^(t+1) * m) = 2^t * m := by
        rw [show 2^(t+1) * m = 2 * (2^t * m) by ring, stepMod]; split <;> omega
      rw [h]; exact halve t m

/-- Two steps `4Y + 1 ↦ 6Y + 2 ↦ 3Y + 1`. -/
theorem two (Y : ℕ) : shortcutStep^[2] (4 * Y + 1) = 3 * Y + 1 := by
  have h1 : shortcutStep (4 * Y + 1) = 6 * Y + 2 := by rw [stepMod]; split <;> omega
  have h2 : shortcutStep (6 * Y + 2) = 3 * Y + 1 := by rw [stepMod]; split <;> omega
  show shortcutStep (shortcutStep (4 * Y + 1)) = _
  rw [h1, h2]

/-- Pairs: `2^(2q) X + 1 ↦ 3^q X + 1` in `2q` steps. -/
theorem pairs : ∀ q X, shortcutStep^[2*q] (2^(2*q) * X + 1) = 3^q * X + 1
  | 0, X => by simp
  | q+1, X => by
      rw [show 2*(q+1) = 2*q + 2 by ring, iterate_add_apply shortcutStep (2*q) 2,
        show 2^(2*q+2) * X = 4 * (2^(2*q) * X) by ring, two,
        show 3 * (2^(2*q) * X) = 2^(2*q) * (3 * X) by ring, pairs q (3 * X)]
      ring

/-- A positive iterate below the start inside the binary length makes the test fire. -/
theorem dropsTrue {n i : ℕ} (hi : i ≤ Nat.size n) (pos : 0 < shortcutStep^[i] n)
    (lt : shortcutStep^[i] n < n) : drops n (Nat.size n) n = true := by
  cases h : drops n (Nat.size n) n
  · exact absurd ⟨pos, lt⟩ ((dropsFalseIff n _ _).mp h i hi)
  · rfl

theorem sizeGe {n m : ℕ} (h : 2^m ≤ n) : m + 1 ≤ Nat.size n := by
  by_contra hc
  have : n < 2^m := Nat.size_le.mp (by omega)
  omega

theorem threePow : ∀ n, 2 * n + 1 ≤ 3^n
  | 0 => by simp
  | n+1 => by have := threePow n; rw [pow_succ]; omega

section Family
variable {M s e w k : ℕ}

theorem eBig (hs : 0 < s) (he : e = 2*3^(M+2+1)*s) : 108*M + 54 ≤ e := by
  have h3 := threePow M
  have h27 : 27*3^M ≤ 3^(M+2+1)*s := by
    calc 27*3^M = 3^(M+2+1) := by ring
      _ ≤ 3^(M+2+1)*s := Nat.le_mul_of_pos_right _ hs
  have he' : e = 2*(3^(M+2+1)*s) := by rw [he]; ring
  omega

theorem wPos (hk : 243*k+17 = 2^(M+2)*w) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with rfl | h
  · simp at hk
  · exact h

/-- First special source `2^(M+3) w - 1` (here `L = M + 2`). -/
theorem first (hs : 0 < s) (he : e = 2*3^(M+2+1)*s) (hw : 3^(M+2+2)*w+1 = 2^e)
    (hk : 243*k+17 = 2^(M+2)*w) :
    drops (2^(M+3)*w - 1) (Nat.size (2^(M+3)*w - 1)) (2^(M+3)*w - 1) = true := by
  have wpos := wPos hk
  have eb := eBig hs he
  -- the tower
  have tower : shortcutStep^[M+3] (2^(M+3)*w - 1) = 3^(M+3)*w - 1 := by
    rw [oddTower w (M+3) wpos (M+3) le_rfl, Nat.sub_self, pow_zero, mul_one]
  -- three steps to 2^(e-3)
  have h8 : 2^e = 8 * 2^(e-3) := by
    rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add]; congr 1; omega
  have hY : 3*(3^(M+3)*w) + 1 = 8 * 2^(e-3) := by rw [← h8, ← hw]; ring
  have Ypos : 0 < 3^(M+3)*w := Nat.mul_pos (by positivity) wpos
  generalize 3^(M+3)*w = Y at hY Ypos tower
  generalize hP : 2^(e-3) = P at hY
  have a1 : shortcutStep (Y-1) = (Y-1)/2 := by rw [stepMod]; split <;> omega
  have a2 : shortcutStep ((Y-1)/2) = (Y-1)/4 := by rw [stepMod]; split <;> omega
  have a3 : shortcutStep ((Y-1)/4) = P := by rw [stepMod]; split <;> omega
  have three : shortcutStep^[3] (Y-1) = P := by
    show shortcutStep (shortcutStep (shortcutStep (Y-1))) = P
    rw [a1, a2, a3]
  -- halvings
  have hPQ : P = 2^(2*M+4) * 2^(e-2*M-7) := by
    rw [← hP, ← pow_add]; congr 1; omega
  have orbit : shortcutStep^[3*M+10] (2^(M+3)*w - 1) = 2^(e-2*M-7) := by
    rw [show 3*M+10 = (2*M+4) + (3 + (M+3)) by omega,
      iterate_add_apply shortcutStep (2*M+4) (3 + (M+3)), iterate_add_apply shortcutStep 3 (M+3),
      tower, three, hPQ, halve]
  -- comparison
  have Qpos : 0 < 2^(e-2*M-7) := by positivity
  have hE : 2^e = 2^(2*M+7) * 2^(e-2*M-7) := by rw [← pow_add]; congr 1; omega
  have hcw : 3^(M+4)*w + 1 = 2^(2*M+7) * 2^(e-2*M-7) := by rw [← hE, ← hw]
  have qb : 2^(3*M+9) ≤ 2^(e-2*M-7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2^(e-2*M-7) = Q at Qpos hE hcw orbit qb
  have hc : 3^(M+4) ≤ 2^(3*M+8) := by
    calc 3^(M+4) = 3^M*81 := by ring
      _ ≤ 8^M*256 := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) M) (by norm_num)
      _ = 2^(3*M+8) := by rw [pow_add, pow_mul]; norm_num
  have ha : 2^(M+3) ≤ 2^(3*M+8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : 2^(M+3)*(3^(M+4)*w) + 2^(M+3) = 4*(2^(3*M+8)*Q) := by
    calc 2^(M+3)*(3^(M+4)*w) + 2^(M+3) = 2^(M+3)*(3^(M+4)*w + 1) := by ring
      _ = 2^(M+3)*(2^(2*M+7)*Q) := by rw [hcw]
      _ = 4*(2^(3*M+8)*Q) := by ring
  have big : Q + 2 ≤ 2^(M+3)*w := by
    by_contra hn
    have h : 2^(M+3)*w ≤ Q + 1 := by omega
    have f1 : 3^(M+4)*(2^(M+3)*w) ≤ 3^(M+4)*(Q+1) := Nat.mul_le_mul_left _ h
    have f2 : 3^(M+4)*(2^(M+3)*w) = 2^(M+3)*(3^(M+4)*w) := by ring
    have f3 : 3^(M+4)*Q ≤ 2^(3*M+8)*Q := Nat.mul_le_mul_right _ hc
    have f4 : 2^(3*M+8) ≤ 2^(3*M+8)*Q := Nat.le_mul_of_pos_right _ Qpos
    have f5 : 3^(M+4)*(Q+1) = 3^(M+4)*Q + 3^(M+4) := by ring
    have Dpos : 0 < 2^(3*M+8) := by positivity
    omega
  have sz := sizeGe (show 2^(3*M+9) ≤ 2^(M+3)*w - 1 by omega)
  exact dropsTrue (by omega) (by rw [orbit]; exact Qpos) (by rw [orbit]; omega)

/-- Second special source `2^M w - 1` (here `L = M + 2`). -/
theorem second (hs : 0 < s) (he : e = 2*3^(M+2+1)*s) (hw : 3^(M+2+2)*w+1 = 2^e)
    (hk : 243*k+17 = 2^(M+2)*w) :
    drops (2^M*w - 1) (Nat.size (2^M*w - 1)) (2^M*w - 1) = true := by
  have wpos := wPos hk
  have eb := eBig hs he
  have tower : shortcutStep^[M] (2^M*w - 1) = 3^M*w - 1 := by
    rw [oddTower w M wpos M le_rfl, Nat.sub_self, pow_zero, mul_one]
  have h64 : 2^e = 64 * 2^(e-6) := by
    rw [show (64:ℕ) = 2^6 by norm_num, ← pow_add]; congr 1; omega
  have hz : 81*(3^M*w) + 1 = 64 * 2^(e-6) := by rw [← h64, ← hw]; ring
  have zpos : 0 < 3^M*w := Nat.mul_pos (by positivity) wpos
  generalize 3^M*w = z at hz zpos tower
  generalize hP : 2^(e-6) = P at hz
  have a1 : shortcutStep (z-1) = (32*P-41)/81 := by rw [stepMod]; split <;> omega
  have a2 : shortcutStep ((32*P-41)/81) = (16*P-7)/27 := by rw [stepMod]; split <;> omega
  have a3 : shortcutStep ((16*P-7)/27) = (8*P+1)/9 := by rw [stepMod]; split <;> omega
  have a4 : shortcutStep ((8*P+1)/9) = (4*P+2)/3 := by rw [stepMod]; split <;> omega
  have a5 : shortcutStep ((4*P+2)/3) = (2*P+1)/3 := by rw [stepMod]; split <;> omega
  have a6 : shortcutStep ((2*P+1)/3) = P+1 := by rw [stepMod]; split <;> omega
  have six : shortcutStep^[6] (z-1) = P+1 := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (z-1)))))) = P+1
    rw [a1, a2, a3, a4, a5, a6]
  have hPR : P = 2^(2*(2*M+8)) * 2^(e-4*M-22) := by
    rw [← hP, ← pow_add]; congr 1; omega
  have orbit : shortcutStep^[5*M+22] (2^M*w - 1) = 3^(2*M+8) * 2^(e-4*M-22) + 1 := by
    rw [show 5*M+22 = 2*(2*M+8) + (6 + M) by omega,
      iterate_add_apply shortcutStep (2*(2*M+8)) (6 + M), iterate_add_apply shortcutStep 6 M,
      tower, six, hPR, pairs]
  have Rb : 2^(5*M+21) ≤ 2^(e-4*M-22) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hE : 2^e = 2^(4*M+22) * 2^(e-4*M-22) := by rw [← pow_add]; congr 1; omega
  have hcw : 3^(M+4)*w + 1 = 2^(4*M+22) * 2^(e-4*M-22) := by rw [← hE, ← hw]
  have Rpos : 0 < 2^(e-4*M-22) := by positivity
  generalize 2^(e-4*M-22) = R at Rb hcw Rpos orbit
  have hc3 : 3^(M+4)*3^(2*M+8) ≤ 2^(5*M+20) := by
    calc 3^(M+4)*3^(2*M+8) = 27^M*531441 := by
          rw [← pow_add, show M+4+(2*M+8) = 3*M+12 by ring, pow_add, pow_mul]; norm_num
      _ ≤ 32^M*1048576 := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) M) (by norm_num)
      _ = 2^(5*M+20) := by rw [pow_add, pow_mul]; norm_num
  have hc4 : 3^(M+4)*4 ≤ 3^(M+4)*3^(2*M+8) := by
    apply Nat.mul_le_mul_left
    calc 4 ≤ 3^8 := by norm_num
      _ ≤ 3^(2*M+8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2M : 2^M*4 ≤ 2^(5*M+20) := by
    calc 2^M*4 = 2^(M+2) := by ring
      _ ≤ 2^(5*M+20) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : 2^M*(3^(M+4)*w) + 2^M = 4*(2^(5*M+20)*R) := by
    calc 2^M*(3^(M+4)*w) + 2^M = 2^M*(3^(M+4)*w + 1) := by ring
      _ = 2^M*(2^(4*M+22)*R) := by rw [hcw]
      _ = 4*(2^(5*M+20)*R) := by ring
  have big : 3^(2*M+8)*R + 3 ≤ 2^M*w := by
    by_contra hn
    have h : 2^M*w ≤ 3^(2*M+8)*R + 2 := by omega
    have f1 : 3^(M+4)*(2^M*w) ≤ 3^(M+4)*(3^(2*M+8)*R + 2) := Nat.mul_le_mul_left _ h
    have f2 : 3^(M+4)*(2^M*w) = 2^M*(3^(M+4)*w) := by ring
    have f3 : 3^(M+4)*(3^(2*M+8)*R + 2) = (3^(M+4)*3^(2*M+8))*R + 2*3^(M+4) := by ring
    have f4 : (3^(M+4)*3^(2*M+8))*R ≤ 2^(5*M+20)*R := Nat.mul_le_mul_right _ hc3
    have f5 : 2^(5*M+20) ≤ 2^(5*M+20)*R := Nat.le_mul_of_pos_right _ Rpos
    have Dpos : 0 < 2^(5*M+20) := by positivity
    omega
  have R3 : R ≤ 3^(2*M+8)*R := Nat.le_mul_of_pos_left _ (by positivity)
  have sz := sizeGe (show 2^(5*M+21) ≤ 2^M*w - 1 by omega)
  exact dropsTrue (by omega) (by rw [orbit]; omega) (by rw [orbit]; omega)

end Family

/-- The first special original row. -/
def rayOne : RequestRay := ⟨507903, 497664, 150490, 147456⟩
/-- The second special original row. -/
def rayTwo : RequestRay := ⟨561151, 497664, 1330138, 1179648⟩

/-- **Both special rows drop at every deep tower parent.** -/
theorem special_drops {L s e w k : ℕ} (hL : 78 ≤ L) (hs : 0 < s) (he : e = 2*3^(L+1)*s)
    (hw : 3^(L+2)*w+1 = 2^e) (hk : 243*k+17 = 2^L*w)
    {r : RequestRay} (hr : r = rayOne ∨ r = rayTwo) (u : ℕ) (hpar : parent r u = 10+144*k) :
    drops (source r u) (Nat.size (source r u)) (source r u) = true := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M+2 := ⟨L-2, by omega⟩
  have p3 : 2^(M+3)*w = 2*(2^(M+2)*w) := by ring
  have p0 : 2^(M+2)*w = 4*(2^M*w) := by ring
  rcases hr with rfl | rfl
  · have hsrc : source rayOne u = 2^(M+3)*w - 1 := by
      change 150490 + 147456*u = 10+144*k at hpar
      show 507903 + 497664*u = _
      omega
    rw [hsrc]; exact first hs he hw hk
  · have hsrc : source rayTwo u = 2^M*w - 1 := by
      change 1330138 + 1179648*u = 10+144*k at hpar
      show 561151 + 497664*u = _
      omega
    rw [hsrc]; exact second hs he hw hk

#print axioms special_drops
end CollatzConjecture.TriplingDeepMersenneSpecials
