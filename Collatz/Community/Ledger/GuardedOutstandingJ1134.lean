set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1134.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1134, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1134 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1134.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1134

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1134: u = 0 + 1134*2 = 2268, B = 1306450, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 1306450 = 1 ∧ iter 84 11758049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1306450 ↔ P 11758049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 2801. -/
theorem cell0_meet : iter 58 1306450 = iter 58 11758049 := by
  decide +kernel
/-- Cell 1 at j = 1134: u = 1 + 1134*4 = 4537, B = 2613394, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 2613394 = 1 ∧ iter 123 23520545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2613394 ↔ P 23520545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 3881. -/
theorem cell1_meet : iter 30 2613394 = iter 30 23520545 := by
  decide +kernel
/-- Cell 2 at j = 1134: u = 7 + 1134*8 = 9079, B = 5229586, arrivals 105/170. -/
theorem cell2_arrivals :
    iter 105 5229586 = 1 ∧ iter 170 47066273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5229586 ↔ P 47066273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5229586 ≠ iter k 47066273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1134: u = 11 + 1134*16 = 18155, B = 10457362, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 10457362 = 1 ∧ iter 125 94116257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10457362 ↔ P 94116257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 78608. -/
theorem cell3_meet : iter 34 10457362 = iter 34 94116257 := by
  decide +kernel
/-- Cell 4 at j = 1134: u = 19 + 1134*32 = 36307, B = 20912914, arrivals 118/172. -/
theorem cell4_arrivals :
    iter 118 20912914 = 1 ∧ iter 172 188216225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20912914 ↔ P 188216225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 20912914 = iter 171 188216225 := by
  decide +kernel
/-- Cell 5 at j = 1134: u = 3 + 1134*64 = 72579, B = 41805586, arrivals 219/219. -/
theorem cell5_arrivals :
    iter 219 41805586 = 1 ∧ iter 219 376250273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41805586 ↔ P 376250273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 7542011. -/
theorem cell5_meet : iter 31 41805586 = iter 31 376250273 := by
  decide +kernel
/-- Cell 6 at j = 1134: u = 99 + 1134*128 = 145251, B = 83664658, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 83664658 = 1 ∧ iter 185 752981921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83664658 ↔ P 752981921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 88, value 21566. -/
theorem cell6_meet : iter 88 83664658 = iter 88 752981921 := by
  decide +kernel
/-- Cell 7 at j = 1134: u = 35 + 1134*256 = 290339, B = 167235346, arrivals 113/121. -/
theorem cell7_arrivals :
    iter 113 167235346 = 1 ∧ iter 121 1505118113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167235346 ↔ P 1505118113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 167235346 = iter 120 1505118113 := by
  decide +kernel
/-- Cell 8 at j = 1134: u = 419 + 1134*512 = 581027, B = 334671634, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 334671634 = 1 ∧ iter 130 3012044705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334671634 ↔ P 3012044705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 37693073. -/
theorem cell8_meet : iter 19 334671634 = iter 19 3012044705 := by
  decide +kernel
/-- Cell 9 at j = 1134: u = 675 + 1134*1024 = 1161891, B = 669249298, arrivals 93/177. -/
theorem cell9_arrivals :
    iter 93 669249298 = 1 ∧ iter 177 6023243681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669249298 ↔ P 6023243681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 669249298 = iter 176 6023243681 := by
  decide +kernel
/-- Cell 10 at j = 1134: u = 163 + 1134*2048 = 2322595, B = 1337814802, arrivals 132/132. -/
theorem cell10_arrivals :
    iter 132 1337814802 = 1 ∧ iter 132 12040333217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1337814802 ↔ P 12040333217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 47. -/
theorem cell10_meet : iter 66 1337814802 = iter 66 12040333217 := by
  decide +kernel
/-- Cell 11 at j = 1134: u = 1187 + 1134*4096 = 4646051, B = 2676125458, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 2676125458 = 1 ∧ iter 144 24085129121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2676125458 ↔ P 24085129121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 2386847. -/
theorem cell11_meet : iter 45 2676125458 = iter 45 24085129121 := by
  decide +kernel
/-- Cell 12 at j = 1134: u = 7331 + 1134*8192 = 9297059, B = 5355106066, arrivals 134/115. -/
theorem cell12_arrivals :
    iter 134 5355106066 = 1 ∧ iter 115 48195954593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5355106066 ↔ P 48195954593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5355106066 ≠ iter k 48195954593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1134: u = 3235 + 1134*16384 = 18582691, B = 10703630098, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 10703630098 = 1 ∧ iter 181 96332670881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10703630098 ↔ P 96332670881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 122, value 20738. -/
theorem cell13_meet : iter 122 10703630098 = iter 122 96332670881 := by
  decide +kernel
/-- Cell 14 at j = 1134: u = 11427 + 1134*32768 = 37170339, B = 21410115346, arrivals 193/144. -/
theorem cell14_arrivals :
    iter 193 21410115346 = 1 ∧ iter 144 192691038113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21410115346 ↔ P 192691038113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21410115346 ≠ iter k 192691038113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1134: u = 27811 + 1134*131072 = 148663459, B = 85630152466, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 85630152466 = 1 ∧ iter 195 770671372193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85630152466 ↔ P 770671372193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 87, value 181649. -/
theorem cell16_meet : iter 87 85630152466 = iter 87 770671372193 := by
  decide +kernel
/-- Cell 17 at j = 1134: u = 224419 + 1134*262144 = 297495715, B = 171357531922, arrivals 139/177. -/
theorem cell17_arrivals :
    iter 139 171357531922 = 1 ∧ iter 177 1542217787297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171357531922 ↔ P 1542217787297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 171357531922 = iter 176 1542217787297 := by
  decide +kernel
/-- Cell 18 at j = 1134: u = 93347 + 1134*524288 = 594635939, B = 342510300946, arrivals 102/197. -/
theorem cell18_arrivals :
    iter 102 342510300946 = 1 ∧ iter 197 3082592708513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342510300946 ↔ P 3082592708513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 342510300946 ≠ iter k 3082592708513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1134: u = 409824419 + 1134*452984832 = 514094623907, B = 296118503370514, arrivals 351/191. -/
theorem cell28_arrivals :
    iter 351 296118503370514 = 1 ∧ iter 191 2665066530334625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296118503370514 ↔ P 2665066530334625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 350, value 2. -/
theorem cell28_meet : iter 350 296118503370514 = iter 350 2665066530334625 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1134: [2, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5229586 ≠ iter k 47066273 ∧
    iter k 5355106066 ≠ iter k 48195954593 ∧
    iter k 21410115346 ≠ iter k 192691038113 ∧
    iter k 342510300946 ≠ iter k 3082592708513 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1134
