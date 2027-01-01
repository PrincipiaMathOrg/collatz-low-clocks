set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2864.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2864, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2864 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2864.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2864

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










/-- Cell 0 at j = 2864: u = 0 + 2864*2 = 5728, B = 3299410, arrivals 117/155. -/
theorem cell0_arrivals :
    iter 117 3299410 = 1 ∧ iter 155 29694689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3299410 ↔ P 29694689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3299410 = iter 154 29694689 := by
  decide +kernel
/-- Cell 1 at j = 2864: u = 1 + 2864*4 = 11457, B = 6599314, arrivals 156/183. -/
theorem cell1_arrivals :
    iter 156 6599314 = 1 ∧ iter 183 59393825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6599314 ↔ P 59393825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6599314 ≠ iter k 59393825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2864: u = 7 + 2864*8 = 22919, B = 13201426, arrivals 127/84. -/
theorem cell2_arrivals :
    iter 127 13201426 = 1 ∧ iter 84 118812833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13201426 ↔ P 118812833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13201426 ≠ iter k 118812833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2864: u = 11 + 2864*16 = 45835, B = 26401042, arrivals 85/188. -/
theorem cell3_arrivals :
    iter 85 26401042 = 1 ∧ iter 188 237609377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26401042 ↔ P 237609377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26401042 ≠ iter k 237609377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2864: u = 19 + 2864*32 = 91667, B = 52800274, arrivals 205/129. -/
theorem cell4_arrivals :
    iter 205 52800274 = 1 ∧ iter 129 475202465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52800274 ↔ P 475202465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 52800274 = iter 204 475202465 := by
  decide +kernel
/-- Cell 5 at j = 2864: u = 3 + 2864*64 = 183299, B = 105580306, arrivals 206/206. -/
theorem cell5_arrivals :
    iter 206 105580306 = 1 ∧ iter 206 950222753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105580306 ↔ P 950222753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 389. -/
theorem cell5_meet : iter 129 105580306 = iter 129 950222753 := by
  decide +kernel
/-- Cell 6 at j = 2864: u = 99 + 2864*128 = 366691, B = 211214098, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 211214098 = 1 ∧ iter 161 1900926881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211214098 ↔ P 1900926881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 101, value 182. -/
theorem cell6_meet : iter 101 211214098 = iter 101 1900926881 := by
  decide +kernel
/-- Cell 7 at j = 2864: u = 35 + 2864*256 = 733219, B = 422334226, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 422334226 = 1 ∧ iter 132 3801008033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422334226 ↔ P 3801008033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42281111. -/
theorem cell7_meet : iter 16 422334226 = iter 16 3801008033 := by
  decide +kernel
/-- Cell 8 at j = 2864: u = 419 + 2864*512 = 1466787, B = 844869394, arrivals 201/201. -/
theorem cell8_arrivals :
    iter 201 844869394 = 1 ∧ iter 201 7603824545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844869394 ↔ P 7603824545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 63436754. -/
theorem cell8_meet : iter 18 844869394 = iter 18 7603824545 := by
  decide +kernel
/-- Cell 9 at j = 2864: u = 675 + 2864*1024 = 2933411, B = 1689644818, arrivals 72/137. -/
theorem cell9_arrivals :
    iter 72 1689644818 = 1 ∧ iter 137 15206803361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1689644818 ↔ P 15206803361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1689644818 ≠ iter k 15206803361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2864: u = 163 + 2864*2048 = 5865635, B = 3378605842, arrivals 89/230. -/
theorem cell10_arrivals :
    iter 89 3378605842 = 1 ∧ iter 230 30407452577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3378605842 ↔ P 30407452577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3378605842 ≠ iter k 30407452577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2864: u = 1187 + 2864*4096 = 11732131, B = 6757707538, arrivals 155/193. -/
theorem cell11_arrivals :
    iter 155 6757707538 = 1 ∧ iter 193 60819367841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6757707538 ↔ P 60819367841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6757707538 = iter 192 60819367841 := by
  decide +kernel
/-- Cell 12 at j = 2864: u = 7331 + 2864*8192 = 23469219, B = 13518270226, arrivals 175/137. -/
theorem cell12_arrivals :
    iter 175 13518270226 = 1 ∧ iter 137 121664432033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13518270226 ↔ P 121664432033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13518270226 = iter 174 121664432033 := by
  decide +kernel
/-- Cell 13 at j = 2864: u = 3235 + 2864*16384 = 46927011, B = 27029958418, arrivals 149/149. -/
theorem cell13_arrivals :
    iter 149 27029958418 = 1 ∧ iter 149 243269625761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27029958418 ↔ P 243269625761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 37712. -/
theorem cell13_meet : iter 67 27029958418 = iter 67 243269625761 := by
  decide +kernel
/-- Cell 14 at j = 2864: u = 11427 + 2864*32768 = 93858979, B = 54062771986, arrivals 142/215. -/
theorem cell14_arrivals :
    iter 142 54062771986 = 1 ∧ iter 215 486564947873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54062771986 ↔ P 486564947873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54062771986 ≠ iter k 486564947873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2864: u = 27811 + 2864*131072 = 375418019, B = 216240779026, arrivals 217/217. -/
theorem cell16_arrivals :
    iter 217 216240779026 = 1 ∧ iter 217 1946167011233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216240779026 ↔ P 1946167011233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 115, value 8174. -/
theorem cell16_meet : iter 115 216240779026 = iter 115 1946167011233 := by
  decide +kernel
/-- Cell 17 at j = 2864: u = 224419 + 2864*262144 = 751004835, B = 432578785042, arrivals 210/210. -/
theorem cell17_arrivals :
    iter 210 432578785042 = 1 ∧ iter 210 3893209065377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432578785042 ↔ P 3893209065377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 122, value 31043. -/
theorem cell17_meet : iter 122 432578785042 = iter 122 3893209065377 := by
  decide +kernel
/-- Cell 18 at j = 2864: u = 93347 + 2864*524288 = 1501654179, B = 864952807186, arrivals 219/276. -/
theorem cell18_arrivals :
    iter 219 864952807186 = 1 ∧ iter 276 7784575264673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864952807186 ↔ P 7784575264673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 864952807186 ≠ iter k 7784575264673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2864: u = 409824419 + 2864*452984832 = 1297758383267, B = 747508828761874, arrivals 224/216. -/
theorem cell28_arrivals :
    iter 224 747508828761874 = 1 ∧ iter 216 6727579458856865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747508828761874 ↔ P 6727579458856865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 747508828761874 = iter 223 6727579458856865 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2864: [1, 2, 3, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6599314 ≠ iter k 59393825 ∧
    iter k 13201426 ≠ iter k 118812833 ∧
    iter k 26401042 ≠ iter k 237609377 ∧
    iter k 1689644818 ≠ iter k 15206803361 ∧
    iter k 3378605842 ≠ iter k 30407452577 ∧
    iter k 54062771986 ≠ iter k 486564947873 ∧
    iter k 864952807186 ≠ iter k 7784575264673 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2864
