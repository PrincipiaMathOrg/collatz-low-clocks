set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2299.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2299, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2299 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2299.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2299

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










/-- Cell 0 at j = 2299: u = 0 + 2299*2 = 4598, B = 2648530, arrivals 96/85. -/
theorem cell0_arrivals :
    iter 96 2648530 = 1 ∧ iter 85 23836769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2648530 ↔ P 23836769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2648530 ≠ iter k 23836769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2299: u = 1 + 2299*4 = 9197, B = 5297554, arrivals 143/105. -/
theorem cell1_arrivals :
    iter 143 5297554 = 1 ∧ iter 105 47677985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5297554 ↔ P 47677985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5297554 = iter 142 47677985 := by
  decide +kernel
/-- Cell 2 at j = 2299: u = 7 + 2299*8 = 18399, B = 10597906, arrivals 163/144. -/
theorem cell2_arrivals :
    iter 163 10597906 = 1 ∧ iter 144 95381153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10597906 ↔ P 95381153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10597906 ≠ iter k 95381153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2299: u = 11 + 2299*16 = 36795, B = 21194002, arrivals 115/145. -/
theorem cell3_arrivals :
    iter 115 21194002 = 1 ∧ iter 145 190746017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21194002 ↔ P 190746017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 21194002 = iter 144 190746017 := by
  decide +kernel
/-- Cell 4 at j = 2299: u = 19 + 2299*32 = 73587, B = 42386194, arrivals 146/146. -/
theorem cell4_arrivals :
    iter 146 42386194 = 1 ∧ iter 146 381475745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42386194 ↔ P 381475745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 1531082. -/
theorem cell4_meet : iter 46 42386194 = iter 46 381475745 := by
  decide +kernel
/-- Cell 5 at j = 2299: u = 3 + 2299*64 = 147139, B = 84752146, arrivals 193/128. -/
theorem cell5_arrivals :
    iter 193 84752146 = 1 ∧ iter 128 762769313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84752146 ↔ P 762769313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84752146 ≠ iter k 762769313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2299: u = 99 + 2299*128 = 294371, B = 169557778, arrivals 129/72. -/
theorem cell6_arrivals :
    iter 129 169557778 = 1 ∧ iter 72 1526020001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169557778 ↔ P 1526020001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 169557778 ≠ iter k 1526020001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2299: u = 35 + 2299*256 = 588579, B = 339021586, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 339021586 = 1 ∧ iter 92 3051194273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339021586 ↔ P 3051194273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 257735216. -/
theorem cell7_meet : iter 21 339021586 = iter 21 3051194273 := by
  decide +kernel
/-- Cell 8 at j = 2299: u = 419 + 2299*512 = 1177507, B = 678244114, arrivals 150/169. -/
theorem cell8_arrivals :
    iter 150 678244114 = 1 ∧ iter 169 6104197025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678244114 ↔ P 6104197025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 678244114 ≠ iter k 6104197025 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2299: u = 675 + 2299*1024 = 2354851, B = 1356394258, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1356394258 = 1 ∧ iter 132 12207548321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1356394258 ↔ P 12207548321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 1814663. -/
theorem cell9_meet : iter 46 1356394258 = iter 46 12207548321 := by
  decide +kernel
/-- Cell 10 at j = 2299: u = 163 + 2299*2048 = 4708515, B = 2712104722, arrivals 179/179. -/
theorem cell10_arrivals :
    iter 179 2712104722 = 1 ∧ iter 179 24408942497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2712104722 ↔ P 24408942497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 29, value 2684675. -/
theorem cell10_meet : iter 29 2712104722 = iter 29 24408942497 := by
  decide +kernel
/-- Cell 11 at j = 2299: u = 1187 + 2299*4096 = 9417891, B = 5424705298, arrivals 134/161. -/
theorem cell11_arrivals :
    iter 134 5424705298 = 1 ∧ iter 161 48822347681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5424705298 ↔ P 48822347681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5424705298 ≠ iter k 48822347681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2299: u = 7331 + 2299*8192 = 18840739, B = 10852265746, arrivals 100/173. -/
theorem cell12_arrivals :
    iter 100 10852265746 = 1 ∧ iter 173 97670391713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10852265746 ↔ P 97670391713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10852265746 ≠ iter k 97670391713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2299: u = 3235 + 2299*16384 = 37670051, B = 21697949458, arrivals 174/136. -/
theorem cell13_arrivals :
    iter 174 21697949458 = 1 ∧ iter 136 195281545121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21697949458 ↔ P 195281545121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 21697949458 = iter 173 195281545121 := by
  decide +kernel
/-- Cell 14 at j = 2299: u = 11427 + 2299*32768 = 75345059, B = 43398754066, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 43398754066 = 1 ∧ iter 164 390588786593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43398754066 ↔ P 390588786593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 3692. -/
theorem cell14_meet : iter 117 43398754066 = iter 117 390588786593 := by
  decide +kernel
/-- Cell 16 at j = 2299: u = 27811 + 2299*131072 = 301362339, B = 173584707346, arrivals 104/104. -/
theorem cell16_arrivals :
    iter 104 173584707346 = 1 ∧ iter 104 1562262366113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173584707346 ↔ P 1562262366113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 343658144. -/
theorem cell16_meet : iter 28 173584707346 = iter 28 1562262366113 := by
  decide +kernel
/-- Cell 17 at j = 2299: u = 224419 + 2299*262144 = 602893475, B = 347266641682, arrivals 186/178. -/
theorem cell17_arrivals :
    iter 186 347266641682 = 1 ∧ iter 178 3125399775137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347266641682 ↔ P 3125399775137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 347266641682 = iter 185 3125399775137 := by
  decide +kernel
/-- Cell 18 at j = 2299: u = 93347 + 2299*524288 = 1205431459, B = 694328520466, arrivals 103/206. -/
theorem cell18_arrivals :
    iter 103 694328520466 = 1 ∧ iter 206 6248956684193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694328520466 ↔ P 6248956684193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 694328520466 ≠ iter k 6248956684193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2299: u = 409824419 + 2299*452984832 = 1041821953187, B = 600089445035794, arrivals 173/249. -/
theorem cell28_arrivals :
    iter 173 600089445035794 = 1 ∧ iter 249 5400805005322145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600089445035794 ↔ P 5400805005322145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 600089445035794 = iter 248 5400805005322145 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2299: [0, 2, 5, 6, 8, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2648530 ≠ iter k 23836769 ∧
    iter k 10597906 ≠ iter k 95381153 ∧
    iter k 84752146 ≠ iter k 762769313 ∧
    iter k 169557778 ≠ iter k 1526020001 ∧
    iter k 678244114 ≠ iter k 6104197025 ∧
    iter k 5424705298 ≠ iter k 48822347681 ∧
    iter k 10852265746 ≠ iter k 97670391713 ∧
    iter k 694328520466 ≠ iter k 6248956684193 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2299
