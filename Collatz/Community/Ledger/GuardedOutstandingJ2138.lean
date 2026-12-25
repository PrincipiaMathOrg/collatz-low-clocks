set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2138.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2138, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2138 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2138.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2138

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










/-- Cell 0 at j = 2138: u = 0 + 2138*2 = 4276, B = 2463058, arrivals 134/199. -/
theorem cell0_arrivals :
    iter 134 2463058 = 1 ∧ iter 199 22167521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2463058 ↔ P 22167521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2463058 ≠ iter k 22167521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2138: u = 1 + 2138*4 = 8553, B = 4926610, arrivals 62/154. -/
theorem cell1_arrivals :
    iter 62 4926610 = 1 ∧ iter 154 44339489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4926610 ↔ P 44339489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4926610 = iter 153 44339489 := by
  decide +kernel
/-- Cell 2 at j = 2138: u = 7 + 2138*8 = 17111, B = 9856018, arrivals 60/128. -/
theorem cell2_arrivals :
    iter 60 9856018 = 1 ∧ iter 128 88704161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9856018 ↔ P 88704161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 9856018 = iter 127 88704161 := by
  decide +kernel
/-- Cell 3 at j = 2138: u = 11 + 2138*16 = 34219, B = 19710226, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 19710226 = 1 ∧ iter 129 177392033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19710226 ↔ P 177392033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 5619134. -/
theorem cell3_meet : iter 24 19710226 = iter 24 177392033 := by
  decide +kernel
/-- Cell 4 at j = 2138: u = 19 + 2138*32 = 68435, B = 39418642, arrivals 138/138. -/
theorem cell4_arrivals :
    iter 138 39418642 = 1 ∧ iter 138 354767777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39418642 ↔ P 354767777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 47. -/
theorem cell4_meet : iter 72 39418642 = iter 72 354767777 := by
  decide +kernel
/-- Cell 5 at j = 2138: u = 3 + 2138*64 = 136835, B = 78817042, arrivals 139/204. -/
theorem cell5_arrivals :
    iter 139 78817042 = 1 ∧ iter 204 709353377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78817042 ↔ P 709353377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78817042 ≠ iter k 709353377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2138: u = 99 + 2138*128 = 273763, B = 157687570, arrivals 75/75. -/
theorem cell6_arrivals :
    iter 75 157687570 = 1 ∧ iter 75 1419188129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157687570 ↔ P 1419188129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 4214504. -/
theorem cell6_meet : iter 29 157687570 = iter 29 1419188129 := by
  decide +kernel
/-- Cell 7 at j = 2138: u = 35 + 2138*256 = 547363, B = 315281170, arrivals 206/206. -/
theorem cell7_arrivals :
    iter 206 315281170 = 1 ∧ iter 206 2837530529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315281170 ↔ P 2837530529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 105, value 4070. -/
theorem cell7_meet : iter 105 315281170 = iter 105 2837530529 := by
  decide +kernel
/-- Cell 8 at j = 2138: u = 419 + 2138*512 = 1095075, B = 630763282, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 630763282 = 1 ∧ iter 134 5676869537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630763282 ↔ P 5676869537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 359645042. -/
theorem cell8_meet : iter 23 630763282 = iter 23 5676869537 := by
  decide +kernel
/-- Cell 9 at j = 2138: u = 675 + 2138*1024 = 2189987, B = 1261432594, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 1261432594 = 1 ∧ iter 143 11352893345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1261432594 ↔ P 11352893345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 29666. -/
theorem cell9_meet : iter 55 1261432594 = iter 55 11352893345 := by
  decide +kernel
/-- Cell 10 at j = 2138: u = 163 + 2138*2048 = 4378787, B = 2522181394, arrivals 144/209. -/
theorem cell10_arrivals :
    iter 144 2522181394 = 1 ∧ iter 209 22699632545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2522181394 ↔ P 22699632545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2522181394 ≠ iter k 22699632545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2138: u = 1187 + 2138*4096 = 8758435, B = 5044858642, arrivals 210/145. -/
theorem cell11_arrivals :
    iter 210 5044858642 = 1 ∧ iter 145 45403727777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5044858642 ↔ P 45403727777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5044858642 ≠ iter k 45403727777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2138: u = 7331 + 2138*8192 = 17521827, B = 10092572434, arrivals 138/211. -/
theorem cell12_arrivals :
    iter 138 10092572434 = 1 ∧ iter 211 90833151905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10092572434 ↔ P 90833151905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10092572434 ≠ iter k 90833151905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2138: u = 3235 + 2138*16384 = 35032227, B = 20178562834, arrivals 212/158. -/
theorem cell13_arrivals :
    iter 212 20178562834 = 1 ∧ iter 158 181607065505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20178562834 ↔ P 181607065505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 20178562834 = iter 211 181607065505 := by
  decide +kernel
/-- Cell 14 at j = 2138: u = 11427 + 2138*32768 = 70069411, B = 40359980818, arrivals 213/224. -/
theorem cell14_arrivals :
    iter 213 40359980818 = 1 ∧ iter 224 363239827361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40359980818 ↔ P 363239827361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40359980818 ≠ iter k 363239827361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2138: u = 27811 + 2138*131072 = 280259747, B = 161429614354, arrivals 126/142. -/
theorem cell16_arrivals :
    iter 126 161429614354 = 1 ∧ iter 142 1452866529185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161429614354 ↔ P 1452866529185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 161429614354 = iter 141 1452866529185 := by
  decide +kernel
/-- Cell 17 at j = 2138: u = 224419 + 2138*262144 = 560688291, B = 322956455698, arrivals 132/132. -/
theorem cell17_arrivals :
    iter 132 322956455698 = 1 ∧ iter 132 2906608101281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322956455698 ↔ P 2906608101281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 47, value 24003830. -/
theorem cell17_meet : iter 47 322956455698 = iter 47 2906608101281 := by
  decide +kernel
/-- Cell 18 at j = 2138: u = 93347 + 2138*524288 = 1121021091, B = 645708148498, arrivals 171/217. -/
theorem cell18_arrivals :
    iter 171 645708148498 = 1 ∧ iter 217 5811373336481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645708148498 ↔ P 5811373336481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 645708148498 = iter 216 5811373336481 := by
  decide +kernel
/-- Cell 28 at j = 2138: u = 409824419 + 2138*452984832 = 968891395235, B = 558081443655442, arrivals 222/184. -/
theorem cell28_arrivals :
    iter 222 558081443655442 = 1 ∧ iter 184 5022732992898977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558081443655442 ↔ P 5022732992898977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 2. -/
theorem cell28_meet : iter 221 558081443655442 = iter 221 5022732992898977 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2138: [0, 5, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2463058 ≠ iter k 22167521 ∧
    iter k 78817042 ≠ iter k 709353377 ∧
    iter k 2522181394 ≠ iter k 22699632545 ∧
    iter k 5044858642 ≠ iter k 45403727777 ∧
    iter k 10092572434 ≠ iter k 90833151905 ∧
    iter k 40359980818 ≠ iter k 363239827361 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2138
