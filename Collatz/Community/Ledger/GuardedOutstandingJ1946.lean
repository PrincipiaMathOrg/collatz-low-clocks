set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1946.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1946, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1946 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1946.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1946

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










/-- Cell 0 at j = 1946: u = 0 + 1946*2 = 3892, B = 2241874, arrivals 159/164. -/
theorem cell0_arrivals :
    iter 159 2241874 = 1 ∧ iter 164 20176865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2241874 ↔ P 20176865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2241874 ≠ iter k 20176865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1946: u = 1 + 1946*4 = 7785, B = 4484242, arrivals 184/119. -/
theorem cell1_arrivals :
    iter 184 4484242 = 1 ∧ iter 119 40358177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4484242 ↔ P 40358177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4484242 ≠ iter k 40358177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1946: u = 7 + 1946*8 = 15575, B = 8971282, arrivals 93/161. -/
theorem cell2_arrivals :
    iter 93 8971282 = 1 ∧ iter 161 80741537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8971282 ↔ P 80741537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 160, value 2. -/
theorem cell2_meet : iter 160 8971282 = iter 160 80741537 := by
  decide +kernel
/-- Cell 3 at j = 1946: u = 11 + 1946*16 = 31147, B = 17940754, arrivals 186/186. -/
theorem cell3_arrivals :
    iter 186 17940754 = 1 ∧ iter 186 161466785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17940754 ↔ P 161466785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 99, value 14816. -/
theorem cell3_meet : iter 99 17940754 = iter 99 161466785 := by
  decide +kernel
/-- Cell 4 at j = 1946: u = 19 + 1946*32 = 62291, B = 35879698, arrivals 141/206. -/
theorem cell4_arrivals :
    iter 141 35879698 = 1 ∧ iter 206 322917281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35879698 ↔ P 322917281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35879698 ≠ iter k 322917281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1946: u = 3 + 1946*64 = 124547, B = 71739154, arrivals 85/169. -/
theorem cell5_arrivals :
    iter 85 71739154 = 1 ∧ iter 169 645652385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71739154 ↔ P 645652385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 168, value 2. -/
theorem cell5_meet : iter 168 71739154 = iter 168 645652385 := by
  decide +kernel
/-- Cell 6 at j = 1946: u = 99 + 1946*128 = 249187, B = 143531794, arrivals 162/170. -/
theorem cell6_arrivals :
    iter 162 143531794 = 1 ∧ iter 170 1291786145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143531794 ↔ P 1291786145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 143531794 = iter 169 1291786145 := by
  decide +kernel
/-- Cell 7 at j = 1946: u = 35 + 1946*256 = 498211, B = 286969618, arrivals 198/98. -/
theorem cell7_arrivals :
    iter 198 286969618 = 1 ∧ iter 98 2582726561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286969618 ↔ P 2582726561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 197, value 2. -/
theorem cell7_meet : iter 197 286969618 = iter 197 2582726561 := by
  decide +kernel
/-- Cell 8 at j = 1946: u = 419 + 1946*512 = 996771, B = 574140178, arrivals 251/251. -/
theorem cell8_arrivals :
    iter 251 574140178 = 1 ∧ iter 251 5167261601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574140178 ↔ P 5167261601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 491040002. -/
theorem cell8_meet : iter 24 574140178 = iter 24 5167261601 := by
  decide +kernel
/-- Cell 9 at j = 1946: u = 675 + 1946*1024 = 1993379, B = 1148186386, arrivals 192/192. -/
theorem cell9_arrivals :
    iter 192 1148186386 = 1 ∧ iter 192 10333677473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148186386 ↔ P 10333677473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 61374977. -/
theorem cell9_meet : iter 28 1148186386 = iter 28 10333677473 := by
  decide +kernel
/-- Cell 10 at j = 1946: u = 163 + 1946*2048 = 3985571, B = 2295688978, arrivals 193/174. -/
theorem cell10_arrivals :
    iter 193 2295688978 = 1 ∧ iter 174 20661200801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2295688978 ↔ P 20661200801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2295688978 ≠ iter k 20661200801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1946: u = 1187 + 1946*4096 = 7972003, B = 4591873810, arrivals 194/121. -/
theorem cell11_arrivals :
    iter 194 4591873810 = 1 ∧ iter 121 41326864289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4591873810 ↔ P 41326864289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4591873810 ≠ iter k 41326864289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1946: u = 7331 + 1946*8192 = 15948963, B = 9186602770, arrivals 119/195. -/
theorem cell12_arrivals :
    iter 119 9186602770 = 1 ∧ iter 195 82679424929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9186602770 ↔ P 82679424929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 9186602770 = iter 194 82679424929 := by
  decide +kernel
/-- Cell 13 at j = 1946: u = 3235 + 1946*16384 = 31886499, B = 18366623506, arrivals 215/196. -/
theorem cell13_arrivals :
    iter 215 18366623506 = 1 ∧ iter 196 165299611553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18366623506 ↔ P 165299611553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18366623506 ≠ iter k 165299611553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1946: u = 11427 + 1946*32768 = 63777955, B = 36736102162, arrivals 121/216. -/
theorem cell14_arrivals :
    iter 121 36736102162 = 1 ∧ iter 216 330624919457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36736102162 ↔ P 330624919457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36736102162 ≠ iter k 330624919457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1946: u = 27811 + 1946*131072 = 255093923, B = 146934099730, arrivals 199/123. -/
theorem cell16_arrivals :
    iter 199 146934099730 = 1 ∧ iter 123 1322406897569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146934099730 ↔ P 1322406897569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 198, value 2. -/
theorem cell16_meet : iter 198 146934099730 = iter 198 1322406897569 := by
  decide +kernel
/-- Cell 17 at j = 1946: u = 224419 + 1946*262144 = 510356643, B = 293965426450, arrivals 116/238. -/
theorem cell17_arrivals :
    iter 116 293965426450 = 1 ∧ iter 238 2645688838049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293965426450 ↔ P 2645688838049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 293965426450 = iter 237 2645688838049 := by
  decide +kernel
/-- Cell 18 at j = 1946: u = 93347 + 1946*524288 = 1020357795, B = 587726090002, arrivals 125/177. -/
theorem cell18_arrivals :
    iter 125 587726090002 = 1 ∧ iter 177 5289534810017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587726090002 ↔ P 5289534810017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 176, value 2. -/
theorem cell18_meet : iter 176 587726090002 = iter 176 5289534810017 := by
  decide +kernel
/-- Cell 28 at j = 1946: u = 409824419 + 1946*452984832 = 881918307491, B = 507984945114898, arrivals 160/244. -/
theorem cell28_arrivals :
    iter 160 507984945114898 = 1 ∧ iter 244 4571864506034081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507984945114898 ↔ P 4571864506034081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 507984945114898 = iter 243 4571864506034081 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1946: [0, 1, 4, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2241874 ≠ iter k 20176865 ∧
    iter k 4484242 ≠ iter k 40358177 ∧
    iter k 35879698 ≠ iter k 322917281 ∧
    iter k 2295688978 ≠ iter k 20661200801 ∧
    iter k 4591873810 ≠ iter k 41326864289 ∧
    iter k 18366623506 ≠ iter k 165299611553 ∧
    iter k 36736102162 ≠ iter k 330624919457 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1946
