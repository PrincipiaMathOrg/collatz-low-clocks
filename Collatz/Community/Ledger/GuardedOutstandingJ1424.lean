set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1424.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1424, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1424 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1424.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1424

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










/-- Cell 0 at j = 1424: u = 0 + 1424*2 = 2848, B = 1640530, arrivals 135/154. -/
theorem cell0_arrivals :
    iter 135 1640530 = 1 ∧ iter 154 14764769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1640530 ↔ P 14764769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1640530 ≠ iter k 14764769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1424: u = 1 + 1424*4 = 5697, B = 3281554, arrivals 117/136. -/
theorem cell1_arrivals :
    iter 117 3281554 = 1 ∧ iter 136 29533985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3281554 ↔ P 29533985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3281554 ≠ iter k 29533985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1424: u = 7 + 1424*8 = 11399, B = 6565906, arrivals 137/129. -/
theorem cell2_arrivals :
    iter 137 6565906 = 1 ∧ iter 129 59093153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6565906 ↔ P 59093153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 6565906 = iter 136 59093153 := by
  decide +kernel
/-- Cell 3 at j = 1424: u = 11 + 1424*16 = 22795, B = 13130002, arrivals 130/157. -/
theorem cell3_arrivals :
    iter 130 13130002 = 1 ∧ iter 157 118170017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13130002 ↔ P 118170017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13130002 ≠ iter k 118170017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1424: u = 19 + 1424*32 = 45587, B = 26258194, arrivals 158/112. -/
theorem cell4_arrivals :
    iter 158 26258194 = 1 ∧ iter 112 236323745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26258194 ↔ P 236323745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 26258194 = iter 157 236323745 := by
  decide +kernel
/-- Cell 5 at j = 1424: u = 3 + 1424*64 = 91139, B = 52496146, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 52496146 = 1 ∧ iter 94 472465313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52496146 ↔ P 472465313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 1662887. -/
theorem cell5_meet : iter 24 52496146 = iter 24 472465313 := by
  decide +kernel
/-- Cell 6 at j = 1424: u = 99 + 1424*128 = 182371, B = 105045778, arrivals 187/206. -/
theorem cell6_arrivals :
    iter 187 105045778 = 1 ∧ iter 206 945412001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105045778 ↔ P 945412001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 105045778 ≠ iter k 945412001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1424: u = 35 + 1424*256 = 364579, B = 209997586, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 209997586 = 1 ∧ iter 96 1889978273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209997586 ↔ P 1889978273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21023471. -/
theorem cell7_meet : iter 16 209997586 = iter 16 1889978273 := by
  decide +kernel
/-- Cell 8 at j = 1424: u = 419 + 1424*512 = 729507, B = 420196114, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 420196114 = 1 ∧ iter 119 3781765025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420196114 ↔ P 3781765025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 31550294. -/
theorem cell8_meet : iter 18 420196114 = iter 18 3781765025 := by
  decide +kernel
/-- Cell 9 at j = 1424: u = 675 + 1424*1024 = 1458851, B = 840298258, arrivals 106/136. -/
theorem cell9_arrivals :
    iter 106 840298258 = 1 ∧ iter 136 7562684321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840298258 ↔ P 7562684321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 840298258 = iter 135 7562684321 := by
  decide +kernel
/-- Cell 10 at j = 1424: u = 163 + 1424*2048 = 2916515, B = 1679912722, arrivals 145/221. -/
theorem cell10_arrivals :
    iter 145 1679912722 = 1 ∧ iter 221 15119214497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1679912722 ↔ P 15119214497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 220, value 2. -/
theorem cell10_meet : iter 220 1679912722 = iter 220 15119214497 := by
  decide +kernel
/-- Cell 11 at j = 1424: u = 1187 + 1424*4096 = 5833891, B = 3360321298, arrivals 127/122. -/
theorem cell11_arrivals :
    iter 127 3360321298 = 1 ∧ iter 122 30242891681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3360321298 ↔ P 30242891681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3360321298 ≠ iter k 30242891681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1424: u = 7331 + 1424*8192 = 11672739, B = 6723497746, arrivals 139/139. -/
theorem cell12_arrivals :
    iter 139 6723497746 = 1 ∧ iter 139 60511479713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6723497746 ↔ P 60511479713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 60, value 3602090. -/
theorem cell12_meet : iter 60 6723497746 = iter 60 60511479713 := by
  decide +kernel
/-- Cell 13 at j = 1424: u = 3235 + 1424*16384 = 23334051, B = 13440413458, arrivals 297/259. -/
theorem cell13_arrivals :
    iter 297 13440413458 = 1 ∧ iter 259 120963721121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13440413458 ↔ P 120963721121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 296, value 2. -/
theorem cell13_meet : iter 296 13440413458 = iter 296 120963721121 := by
  decide +kernel
/-- Cell 14 at j = 1424: u = 11427 + 1424*32768 = 46673059, B = 26883682066, arrivals 187/195. -/
theorem cell14_arrivals :
    iter 187 26883682066 = 1 ∧ iter 195 241953138593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26883682066 ↔ P 241953138593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 26883682066 = iter 194 241953138593 := by
  decide +kernel
/-- Cell 16 at j = 1424: u = 27811 + 1424*131072 = 186674339, B = 107524419346, arrivals 143/243. -/
theorem cell16_arrivals :
    iter 143 107524419346 = 1 ∧ iter 243 967719774113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107524419346 ↔ P 967719774113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 242, value 2. -/
theorem cell16_meet : iter 242 107524419346 = iter 242 967719774113 := by
  decide +kernel
/-- Cell 17 at j = 1424: u = 224419 + 1424*262144 = 373517475, B = 215146065682, arrivals 217/236. -/
theorem cell17_arrivals :
    iter 217 215146065682 = 1 ∧ iter 236 1936314591137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215146065682 ↔ P 1936314591137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 215146065682 ≠ iter k 1936314591137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1424: u = 93347 + 1424*524288 = 746679459, B = 430087368466, arrivals 107/237. -/
theorem cell18_arrivals :
    iter 107 430087368466 = 1 ∧ iter 237 3870786316193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430087368466 ↔ P 3870786316193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 430087368466 = iter 236 3870786316193 := by
  decide +kernel
/-- Cell 28 at j = 1424: u = 409824419 + 1424*452984832 = 645460225187, B = 371785089707794, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 371785089707794 = 1 ∧ iter 218 3346065807370145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371785089707794 ↔ P 3346065807370145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 165798184952. -/
theorem cell28_meet : iter 46 371785089707794 = iter 46 3346065807370145 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1424: [0, 1, 3, 6, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1640530 ≠ iter k 14764769 ∧
    iter k 3281554 ≠ iter k 29533985 ∧
    iter k 13130002 ≠ iter k 118170017 ∧
    iter k 105045778 ≠ iter k 945412001 ∧
    iter k 3360321298 ≠ iter k 30242891681 ∧
    iter k 215146065682 ≠ iter k 1936314591137 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1424
