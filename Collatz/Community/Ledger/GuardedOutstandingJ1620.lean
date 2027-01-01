set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1620.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1620, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1620 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1620.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1620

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










/-- Cell 0 at j = 1620: u = 0 + 1620*2 = 3240, B = 1866322, arrivals 151/178. -/
theorem cell0_arrivals :
    iter 151 1866322 = 1 ∧ iter 178 16796897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1866322 ↔ P 16796897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1866322 ≠ iter k 16796897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1620: u = 1 + 1620*4 = 6481, B = 3733138, arrivals 76/76. -/
theorem cell1_arrivals :
    iter 76 3733138 = 1 ∧ iter 76 33598241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3733138 ↔ P 33598241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 1316. -/
theorem cell1_meet : iter 40 3733138 = iter 40 33598241 := by
  decide +kernel
/-- Cell 2 at j = 1620: u = 7 + 1620*8 = 12967, B = 7469074, arrivals 96/107. -/
theorem cell2_arrivals :
    iter 96 7469074 = 1 ∧ iter 107 67221665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7469074 ↔ P 67221665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7469074 ≠ iter k 67221665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1620: u = 11 + 1620*16 = 25931, B = 14936338, arrivals 127/92. -/
theorem cell3_arrivals :
    iter 127 14936338 = 1 ∧ iter 92 134427041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14936338 ↔ P 134427041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14936338 ≠ iter k 134427041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1620: u = 19 + 1620*32 = 51859, B = 29870866, arrivals 71/125. -/
theorem cell4_arrivals :
    iter 71 29870866 = 1 ∧ iter 125 268837793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29870866 ↔ P 268837793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 29870866 = iter 124 268837793 := by
  decide +kernel
/-- Cell 5 at j = 1620: u = 3 + 1620*64 = 103683, B = 59721490, arrivals 183/126. -/
theorem cell5_arrivals :
    iter 183 59721490 = 1 ∧ iter 126 537493409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59721490 ↔ P 537493409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 59721490 ≠ iter k 537493409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1620: u = 99 + 1620*128 = 207459, B = 119496466, arrivals 73/165. -/
theorem cell6_arrivals :
    iter 73 119496466 = 1 ∧ iter 165 1075468193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119496466 ↔ P 1075468193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 119496466 = iter 164 1075468193 := by
  decide +kernel
/-- Cell 7 at j = 1620: u = 35 + 1620*256 = 414755, B = 238898962, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 238898962 = 1 ∧ iter 185 2150090657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238898962 ↔ P 2150090657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23916872. -/
theorem cell7_meet : iter 16 238898962 = iter 16 2150090657 := by
  decide +kernel
/-- Cell 8 at j = 1620: u = 419 + 1620*512 = 829859, B = 477998866, arrivals 97/121. -/
theorem cell8_arrivals :
    iter 97 477998866 = 1 ∧ iter 121 4301989793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477998866 ↔ P 4301989793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 120, value 2. -/
theorem cell8_meet : iter 120 477998866 = iter 120 4301989793 := by
  decide +kernel
/-- Cell 9 at j = 1620: u = 675 + 1620*1024 = 1659555, B = 955903762, arrivals 168/187. -/
theorem cell9_arrivals :
    iter 168 955903762 = 1 ∧ iter 187 8603133857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955903762 ↔ P 8603133857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 955903762 ≠ iter k 8603133857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1620: u = 163 + 1620*2048 = 3317923, B = 1911123730, arrivals 85/183. -/
theorem cell10_arrivals :
    iter 85 1911123730 = 1 ∧ iter 183 17200113569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1911123730 ↔ P 17200113569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1911123730 = iter 182 17200113569 := by
  decide +kernel
/-- Cell 11 at j = 1620: u = 1187 + 1620*4096 = 6636707, B = 3822743314, arrivals 105/208. -/
theorem cell11_arrivals :
    iter 105 3822743314 = 1 ∧ iter 208 34404689825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3822743314 ↔ P 34404689825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3822743314 ≠ iter k 34404689825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1620: u = 7331 + 1620*8192 = 13278371, B = 7648341778, arrivals 125/190. -/
theorem cell12_arrivals :
    iter 125 7648341778 = 1 ∧ iter 190 68835076001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7648341778 ↔ P 68835076001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7648341778 ≠ iter k 68835076001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1620: u = 3235 + 1620*16384 = 26545315, B = 15290101522, arrivals 210/186. -/
theorem cell13_arrivals :
    iter 210 15290101522 = 1 ∧ iter 186 137610913697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15290101522 ↔ P 137610913697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 209, value 2. -/
theorem cell13_meet : iter 209 15290101522 = iter 209 137610913697 := by
  decide +kernel
/-- Cell 14 at j = 1620: u = 11427 + 1620*32768 = 53095587, B = 30583058194, arrivals 165/165. -/
theorem cell14_arrivals :
    iter 165 30583058194 = 1 ∧ iter 165 275247523745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30583058194 ↔ P 275247523745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 182. -/
theorem cell14_meet : iter 105 30583058194 = iter 105 275247523745 := by
  decide +kernel
/-- Cell 16 at j = 1620: u = 27811 + 1620*131072 = 212364451, B = 122321923858, arrivals 232/221. -/
theorem cell16_arrivals :
    iter 232 122321923858 = 1 ∧ iter 221 1100897314721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122321923858 ↔ P 1100897314721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 122321923858 ≠ iter k 1100897314721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1620: u = 224419 + 1620*262144 = 424897699, B = 244741074706, arrivals 130/190. -/
theorem cell17_arrivals :
    iter 130 244741074706 = 1 ∧ iter 190 2202669672353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244741074706 ↔ P 2202669672353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 244741074706 = iter 189 2202669672353 := by
  decide +kernel
/-- Cell 18 at j = 1620: u = 93347 + 1620*524288 = 849439907, B = 489277386514, arrivals 169/234. -/
theorem cell18_arrivals :
    iter 169 489277386514 = 1 ∧ iter 234 4403496478625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489277386514 ↔ P 4403496478625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 489277386514 ≠ iter k 4403496478625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1620: u = 409824419 + 1620*452984832 = 734245252259, B = 422925265301266, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 422925265301266 = 1 ∧ iter 196 3806327387711393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422925265301266 ↔ P 3806327387711393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 565812696350. -/
theorem cell28_meet : iter 46 422925265301266 = iter 46 3806327387711393 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1620: [0, 2, 3, 5, 9, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1866322 ≠ iter k 16796897 ∧
    iter k 7469074 ≠ iter k 67221665 ∧
    iter k 14936338 ≠ iter k 134427041 ∧
    iter k 59721490 ≠ iter k 537493409 ∧
    iter k 955903762 ≠ iter k 8603133857 ∧
    iter k 3822743314 ≠ iter k 34404689825 ∧
    iter k 7648341778 ≠ iter k 68835076001 ∧
    iter k 122321923858 ≠ iter k 1100897314721 ∧
    iter k 489277386514 ≠ iter k 4403496478625 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1620
