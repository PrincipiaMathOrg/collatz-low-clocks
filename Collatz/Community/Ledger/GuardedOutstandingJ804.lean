set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 804.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 804, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 804 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 804.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ804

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










/-- Cell 0 at j = 804: u = 0 + 804*2 = 1608, B = 926290, arrivals 77/107. -/
theorem cell0_arrivals :
    iter 77 926290 = 1 ∧ iter 107 8336609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926290 ↔ P 8336609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 926290 = iter 106 8336609 := by
  decide +kernel
/-- Cell 1 at j = 804: u = 1 + 804*4 = 3217, B = 1853074, arrivals 113/78. -/
theorem cell1_arrivals :
    iter 113 1853074 = 1 ∧ iter 78 16677665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1853074 ↔ P 16677665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1853074 ≠ iter k 16677665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 804: u = 7 + 804*8 = 6439, B = 3708946, arrivals 95/160. -/
theorem cell2_arrivals :
    iter 95 3708946 = 1 ∧ iter 160 33380513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3708946 ↔ P 33380513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3708946 ≠ iter k 33380513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 804: u = 11 + 804*16 = 12875, B = 7416082, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 7416082 = 1 ∧ iter 142 66744737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7416082 ↔ P 66744737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 692. -/
theorem cell3_meet : iter 118 7416082 = iter 118 66744737 := by
  decide +kernel
/-- Cell 4 at j = 804: u = 19 + 804*32 = 25747, B = 14830354, arrivals 81/97. -/
theorem cell4_arrivals :
    iter 81 14830354 = 1 ∧ iter 97 133473185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14830354 ↔ P 133473185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 2. -/
theorem cell4_meet : iter 96 14830354 = iter 96 133473185 := by
  decide +kernel
/-- Cell 5 at j = 804: u = 3 + 804*64 = 51459, B = 29640466, arrivals 82/128. -/
theorem cell5_arrivals :
    iter 82 29640466 = 1 ∧ iter 128 266764193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29640466 ↔ P 266764193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 29640466 = iter 127 266764193 := by
  decide +kernel
/-- Cell 6 at j = 804: u = 99 + 804*128 = 103011, B = 59334418, arrivals 99/210. -/
theorem cell6_arrivals :
    iter 99 59334418 = 1 ∧ iter 210 534009761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59334418 ↔ P 534009761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 59334418 ≠ iter k 534009761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 804: u = 35 + 804*256 = 205859, B = 118574866, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 118574866 = 1 ∧ iter 157 1067173793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118574866 ↔ P 1067173793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11870876. -/
theorem cell7_meet : iter 16 118574866 = iter 16 1067173793 := by
  decide +kernel
/-- Cell 8 at j = 804: u = 419 + 804*512 = 412067, B = 237350674, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 237350674 = 1 ∧ iter 128 2136156065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237350674 ↔ P 2136156065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 2114552. -/
theorem cell8_meet : iter 29 237350674 = iter 29 2136156065 := by
  decide +kernel
/-- Cell 9 at j = 804: u = 675 + 804*1024 = 823971, B = 474607378, arrivals 129/148. -/
theorem cell9_arrivals :
    iter 129 474607378 = 1 ∧ iter 148 4271466401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474607378 ↔ P 4271466401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 474607378 ≠ iter k 4271466401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 804: u = 163 + 804*2048 = 1646755, B = 948530962, arrivals 206/214. -/
theorem cell10_arrivals :
    iter 206 948530962 = 1 ∧ iter 214 8536778657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948530962 ↔ P 8536778657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 948530962 = iter 213 8536778657 := by
  decide +kernel
/-- Cell 11 at j = 804: u = 1187 + 804*4096 = 3294371, B = 1897557778, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 1897557778 = 1 ∧ iter 161 17078020001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1897557778 ↔ P 17078020001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 30053855. -/
theorem cell11_meet : iter 25 1897557778 = iter 25 17078020001 := by
  decide +kernel
/-- Cell 12 at j = 804: u = 7331 + 804*8192 = 6593699, B = 3797970706, arrivals 89/105. -/
theorem cell12_arrivals :
    iter 89 3797970706 = 1 ∧ iter 105 34181736353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3797970706 ↔ P 34181736353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 104, value 2. -/
theorem cell12_meet : iter 104 3797970706 = iter 104 34181736353 := by
  decide +kernel
/-- Cell 13 at j = 804: u = 3235 + 804*16384 = 13175971, B = 7589359378, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 7589359378 = 1 ∧ iter 152 68304234401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7589359378 ↔ P 68304234401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 38551430. -/
theorem cell13_meet : iter 52 7589359378 = iter 52 68304234401 := by
  decide +kernel
/-- Cell 14 at j = 804: u = 11427 + 804*32768 = 26356899, B = 15181573906, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 15181573906 = 1 ∧ iter 153 136634165153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15181573906 ↔ P 136634165153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 241265. -/
theorem cell14_meet : iter 73 15181573906 = iter 73 136634165153 := by
  decide +kernel
/-- Cell 16 at j = 804: u = 27811 + 804*131072 = 105409699, B = 60715986706, arrivals 231/177. -/
theorem cell16_arrivals :
    iter 231 60715986706 = 1 ∧ iter 177 546443880353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60715986706 ↔ P 546443880353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 60715986706 = iter 230 546443880353 := by
  decide +kernel
/-- Cell 17 at j = 804: u = 224419 + 804*262144 = 210988195, B = 121529200402, arrivals 148/186. -/
theorem cell17_arrivals :
    iter 148 121529200402 = 1 ∧ iter 186 1093762803617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121529200402 ↔ P 1093762803617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 121529200402 = iter 185 1093762803617 := by
  decide +kernel
/-- Cell 18 at j = 804: u = 93347 + 804*524288 = 421620899, B = 242853637906, arrivals 125/195. -/
theorem cell18_arrivals :
    iter 125 242853637906 = 1 ∧ iter 195 2185682741153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242853637906 ↔ P 2185682741153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 242853637906 = iter 194 2185682741153 := by
  decide +kernel
/-- Cell 28 at j = 804: u = 409824419 + 804*452984832 = 364609629347, B = 210015146503954, arrivals 322/200. -/
theorem cell28_arrivals :
    iter 322 210015146503954 = 1 ∧ iter 200 1890136318535585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210015146503954 ↔ P 1890136318535585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 321, value 2. -/
theorem cell28_meet : iter 321 210015146503954 = iter 321 1890136318535585 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 804: [1, 2, 6, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1853074 ≠ iter k 16677665 ∧
    iter k 3708946 ≠ iter k 33380513 ∧
    iter k 59334418 ≠ iter k 534009761 ∧
    iter k 474607378 ≠ iter k 4271466401 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ804
