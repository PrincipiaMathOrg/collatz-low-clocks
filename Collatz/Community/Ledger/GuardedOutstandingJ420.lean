set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 420.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 420, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 420 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 420.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ420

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










/-- Cell 0 at j = 420: u = 0 + 420*2 = 840, B = 483922, arrivals 84/119. -/
theorem cell0_arrivals :
    iter 84 483922 = 1 ∧ iter 119 4355297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483922 ↔ P 4355297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 483922 ≠ iter k 4355297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 420: u = 1 + 420*4 = 1681, B = 968338, arrivals 63/85. -/
theorem cell1_arrivals :
    iter 63 968338 = 1 ∧ iter 85 8715041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968338 ↔ P 8715041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 2. -/
theorem cell1_meet : iter 84 968338 = iter 84 8715041 := by
  decide +kernel
/-- Cell 2 at j = 420: u = 7 + 420*8 = 3367, B = 1939474, arrivals 178/178. -/
theorem cell2_arrivals :
    iter 178 1939474 = 1 ∧ iter 178 17455265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1939474 ↔ P 17455265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 24, value 61436. -/
theorem cell2_meet : iter 24 1939474 = iter 24 17455265 := by
  decide +kernel
/-- Cell 3 at j = 420: u = 11 + 420*16 = 6731, B = 3877138, arrivals 179/122. -/
theorem cell3_arrivals :
    iter 179 3877138 = 1 ∧ iter 122 34894241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3877138 ↔ P 34894241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3877138 ≠ iter k 34894241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 420: u = 19 + 420*32 = 13459, B = 7752466, arrivals 77/69. -/
theorem cell4_arrivals :
    iter 77 7752466 = 1 ∧ iter 69 69772193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7752466 ↔ P 69772193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 2. -/
theorem cell4_meet : iter 76 7752466 = iter 76 69772193 := by
  decide +kernel
/-- Cell 5 at j = 420: u = 3 + 420*64 = 26883, B = 15484690, arrivals 124/89. -/
theorem cell5_arrivals :
    iter 124 15484690 = 1 ∧ iter 89 139362209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15484690 ↔ P 139362209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15484690 ≠ iter k 139362209 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 420: u = 99 + 420*128 = 53859, B = 31022866, arrivals 106/209. -/
theorem cell6_arrivals :
    iter 106 31022866 = 1 ∧ iter 209 279205793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31022866 ↔ P 279205793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 31022866 ≠ iter k 279205793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 420: u = 35 + 420*256 = 107555, B = 61951762, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 61951762 = 1 ∧ iter 137 557565857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61951762 ↔ P 557565857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6202172. -/
theorem cell7_meet : iter 16 61951762 = iter 16 557565857 := by
  decide +kernel
/-- Cell 8 at j = 420: u = 419 + 420*512 = 215459, B = 124104466, arrivals 108/119. -/
theorem cell8_arrivals :
    iter 108 124104466 = 1 ∧ iter 119 1116940193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124104466 ↔ P 1116940193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 124104466 ≠ iter k 1116940193 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 420: u = 675 + 420*1024 = 430755, B = 248114962, arrivals 212/231. -/
theorem cell9_arrivals :
    iter 212 248114962 = 1 ∧ iter 231 2233034657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248114962 ↔ P 2233034657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 248114962 ≠ iter k 2233034657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 420: u = 163 + 420*2048 = 860323, B = 495546130, arrivals 94/156. -/
theorem cell10_arrivals :
    iter 94 495546130 = 1 ∧ iter 156 4459915169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495546130 ↔ P 4459915169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 495546130 = iter 155 4459915169 := by
  decide +kernel
/-- Cell 11 at j = 420: u = 1187 + 420*4096 = 1721507, B = 991588114, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 991588114 = 1 ∧ iter 130 8924293025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991588114 ↔ P 8924293025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 15704948. -/
theorem cell11_meet : iter 25 991588114 = iter 25 8924293025 := by
  decide +kernel
/-- Cell 12 at j = 420: u = 7331 + 420*8192 = 3447971, B = 1986031378, arrivals 188/142. -/
theorem cell12_arrivals :
    iter 188 1986031378 = 1 ∧ iter 142 17874282401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1986031378 ↔ P 17874282401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 1986031378 = iter 187 17874282401 := by
  decide +kernel
/-- Cell 13 at j = 420: u = 3235 + 420*16384 = 6884515, B = 3965480722, arrivals 170/216. -/
theorem cell13_arrivals :
    iter 170 3965480722 = 1 ∧ iter 216 35689326497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3965480722 ↔ P 35689326497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 3965480722 = iter 215 35689326497 := by
  decide +kernel
/-- Cell 14 at j = 420: u = 11427 + 420*32768 = 13773987, B = 7933816594, arrivals 160/171. -/
theorem cell14_arrivals :
    iter 160 7933816594 = 1 ∧ iter 171 71404349345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7933816594 ↔ P 71404349345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7933816594 ≠ iter k 71404349345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 420: u = 27811 + 420*131072 = 55078051, B = 31724957458, arrivals 100/219. -/
theorem cell16_arrivals :
    iter 100 31724957458 = 1 ∧ iter 219 285524617121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31724957458 ↔ P 285524617121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 31724957458 ≠ iter k 285524617121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 420: u = 224419 + 420*262144 = 110324899, B = 63547141906, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 63547141906 = 1 ∧ iter 174 571924277153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63547141906 ↔ P 571924277153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 354638. -/
theorem cell17_meet : iter 65 63547141906 = iter 65 571924277153 := by
  decide +kernel
/-- Cell 18 at j = 420: u = 93347 + 420*524288 = 220294307, B = 126889520914, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 126889520914 = 1 ∧ iter 137 1142005688225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126889520914 ↔ P 1142005688225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 119, value 101. -/
theorem cell18_meet : iter 119 126889520914 = iter 119 1142005688225 := by
  decide +kernel
/-- Cell 28 at j = 420: u = 409824419 + 420*452984832 = 190663453859, B = 109822149422866, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 109822149422866 = 1 ∧ iter 245 988399344805793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109822149422866 ↔ P 988399344805793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 104, value 1295723. -/
theorem cell28_meet : iter 104 109822149422866 = iter 104 988399344805793 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 420: [0, 3, 5, 6, 8, 9, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 483922 ≠ iter k 4355297 ∧
    iter k 3877138 ≠ iter k 34894241 ∧
    iter k 15484690 ≠ iter k 139362209 ∧
    iter k 31022866 ≠ iter k 279205793 ∧
    iter k 124104466 ≠ iter k 1116940193 ∧
    iter k 248114962 ≠ iter k 2233034657 ∧
    iter k 7933816594 ≠ iter k 71404349345 ∧
    iter k 31724957458 ≠ iter k 285524617121 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ420
