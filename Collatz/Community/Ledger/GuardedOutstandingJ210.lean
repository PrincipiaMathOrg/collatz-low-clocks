set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 210.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 210, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 210 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 210.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ210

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










/-- Cell 0 at j = 210: u = 0 + 210*2 = 420, B = 242002, arrivals 80/64. -/
theorem cell0_arrivals :
    iter 80 242002 = 1 ∧ iter 64 2178017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242002 ↔ P 2178017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 79, value 2. -/
theorem cell0_meet : iter 79 242002 = iter 79 2178017 := by
  decide +kernel
/-- Cell 1 at j = 210: u = 1 + 210*4 = 841, B = 484498, arrivals 111/111. -/
theorem cell1_arrivals :
    iter 111 484498 = 1 ∧ iter 111 4360481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484498 ↔ P 4360481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 1460. -/
theorem cell1_meet : iter 48 484498 = iter 48 4360481 := by
  decide +kernel
/-- Cell 2 at j = 210: u = 7 + 210*8 = 1687, B = 971794, arrivals 120/185. -/
theorem cell2_arrivals :
    iter 120 971794 = 1 ∧ iter 185 8746145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971794 ↔ P 8746145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 971794 ≠ iter k 8746145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 210: u = 11 + 210*16 = 3371, B = 1941778, arrivals 102/94. -/
theorem cell3_arrivals :
    iter 102 1941778 = 1 ∧ iter 94 17476001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1941778 ↔ P 17476001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 2. -/
theorem cell3_meet : iter 101 1941778 = iter 101 17476001 := by
  decide +kernel
/-- Cell 4 at j = 210: u = 19 + 210*32 = 6739, B = 3881746, arrivals 57/95. -/
theorem cell4_arrivals :
    iter 57 3881746 = 1 ∧ iter 95 34935713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3881746 ↔ P 34935713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 94, value 2. -/
theorem cell4_meet : iter 94 3881746 = iter 94 34935713 := by
  decide +kernel
/-- Cell 5 at j = 210: u = 3 + 210*64 = 13443, B = 7743250, arrivals 88/226. -/
theorem cell5_arrivals :
    iter 88 7743250 = 1 ∧ iter 226 69689249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7743250 ↔ P 69689249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 225, value 2. -/
theorem cell5_meet : iter 225 7743250 = iter 225 69689249 := by
  decide +kernel
/-- Cell 6 at j = 210: u = 99 + 210*128 = 26979, B = 15539986, arrivals 143/143. -/
theorem cell6_arrivals :
    iter 143 15539986 = 1 ∧ iter 143 139859873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15539986 ↔ P 139859873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 587. -/
theorem cell6_meet : iter 67 15539986 = iter 67 139859873 := by
  decide +kernel
/-- Cell 7 at j = 210: u = 35 + 210*256 = 53795, B = 30986002, arrivals 90/71. -/
theorem cell7_arrivals :
    iter 90 30986002 = 1 ∧ iter 71 278874017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30986002 ↔ P 278874017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 30986002 ≠ iter k 278874017 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 210: u = 419 + 210*512 = 107939, B = 62172946, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 62172946 = 1 ∧ iter 145 559556513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62172946 ↔ P 559556513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 10503533. -/
theorem cell8_meet : iter 20 62172946 = iter 20 559556513 := by
  decide +kernel
/-- Cell 9 at j = 210: u = 675 + 210*1024 = 215715, B = 124251922, arrivals 100/146. -/
theorem cell9_arrivals :
    iter 100 124251922 = 1 ∧ iter 146 1118267297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124251922 ↔ P 1118267297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 145, value 2. -/
theorem cell9_meet : iter 145 124251922 = iter 145 1118267297 := by
  decide +kernel
/-- Cell 10 at j = 210: u = 163 + 210*2048 = 430243, B = 247820050, arrivals 147/128. -/
theorem cell10_arrivals :
    iter 147 247820050 = 1 ∧ iter 128 2230380449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247820050 ↔ P 2230380449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 247820050 ≠ iter k 2230380449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 210: u = 1187 + 210*4096 = 861347, B = 496135954, arrivals 129/186. -/
theorem cell11_arrivals :
    iter 129 496135954 = 1 ∧ iter 186 4465223585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496135954 ↔ P 4465223585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 496135954 ≠ iter k 4465223585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 210: u = 7331 + 210*8192 = 1727651, B = 995127058, arrivals 149/111. -/
theorem cell12_arrivals :
    iter 149 995127058 = 1 ∧ iter 111 8956143521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995127058 ↔ P 8956143521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 995127058 = iter 148 8956143521 := by
  decide +kernel
/-- Cell 13 at j = 210: u = 3235 + 210*16384 = 3443875, B = 1983672082, arrivals 150/131. -/
theorem cell13_arrivals :
    iter 150 1983672082 = 1 ∧ iter 131 17853048737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1983672082 ↔ P 17853048737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1983672082 ≠ iter k 17853048737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 210: u = 11427 + 210*32768 = 6892707, B = 3970199314, arrivals 132/189. -/
theorem cell14_arrivals :
    iter 132 3970199314 = 1 ∧ iter 189 35731793825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3970199314 ↔ P 35731793825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3970199314 ≠ iter k 35731793825 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 210: u = 27811 + 210*131072 = 27552931, B = 15870488338, arrivals 153/153. -/
theorem cell16_arrivals :
    iter 153 15870488338 = 1 ∧ iter 153 142834395041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15870488338 ↔ P 142834395041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 3359036. -/
theorem cell16_meet : iter 55 15870488338 = iter 55 142834395041 := by
  decide +kernel
/-- Cell 17 at j = 210: u = 224419 + 210*262144 = 55274659, B = 31838203666, arrivals 200/130. -/
theorem cell17_arrivals :
    iter 200 31838203666 = 1 ∧ iter 130 286543832993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31838203666 ↔ P 286543832993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 31838203666 = iter 199 286543832993 := by
  decide +kernel
/-- Cell 18 at j = 210: u = 93347 + 210*524288 = 110193827, B = 63471644434, arrivals 163/193. -/
theorem cell18_arrivals :
    iter 163 63471644434 = 1 ∧ iter 193 571244799905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63471644434 ↔ P 571244799905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 63471644434 = iter 192 571244799905 := by
  decide +kernel
/-- Cell 28 at j = 210: u = 409824419 + 210*452984832 = 95536639139, B = 55029104144146, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 55029104144146 = 1 ∧ iter 206 495261937297313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55029104144146 ↔ P 495261937297313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 95860631. -/
theorem cell28_meet : iter 54 55029104144146 = iter 54 495261937297313 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 210: [2, 7, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 971794 ≠ iter k 8746145 ∧
    iter k 30986002 ≠ iter k 278874017 ∧
    iter k 247820050 ≠ iter k 2230380449 ∧
    iter k 496135954 ≠ iter k 4465223585 ∧
    iter k 1983672082 ≠ iter k 17853048737 ∧
    iter k 3970199314 ≠ iter k 35731793825 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ210
