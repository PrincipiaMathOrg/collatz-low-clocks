set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3589.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3589, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3589 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3589.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3589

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










/-- Cell 0 at j = 3589: u = 0 + 3589*2 = 7178, B = 4134610, arrivals 111/76. -/
theorem cell0_arrivals :
    iter 111 4134610 = 1 ∧ iter 76 37211489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4134610 ↔ P 37211489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4134610 ≠ iter k 37211489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3589: u = 1 + 3589*4 = 14357, B = 8269714, arrivals 112/77. -/
theorem cell1_arrivals :
    iter 112 8269714 = 1 ∧ iter 77 74427425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8269714 ↔ P 74427425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8269714 ≠ iter k 74427425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3589: u = 7 + 3589*8 = 28719, B = 16542226, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 16542226 = 1 ∧ iter 113 148880033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16542226 ↔ P 148880033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 90, value 119. -/
theorem cell2_meet : iter 90 16542226 = iter 90 148880033 := by
  decide +kernel
/-- Cell 3 at j = 3589: u = 11 + 3589*16 = 57435, B = 33082642, arrivals 141/171. -/
theorem cell3_arrivals :
    iter 141 33082642 = 1 ∧ iter 171 297743777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33082642 ↔ P 297743777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 33082642 = iter 170 297743777 := by
  decide +kernel
/-- Cell 4 at j = 3589: u = 19 + 3589*32 = 114867, B = 66163474, arrivals 126/199. -/
theorem cell4_arrivals :
    iter 126 66163474 = 1 ∧ iter 199 595471265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66163474 ↔ P 595471265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66163474 ≠ iter k 595471265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3589: u = 3 + 3589*64 = 229699, B = 132306706, arrivals 154/81. -/
theorem cell5_arrivals :
    iter 154 132306706 = 1 ∧ iter 81 1190760353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132306706 ↔ P 1190760353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132306706 ≠ iter k 1190760353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3589: u = 99 + 3589*128 = 459491, B = 264666898, arrivals 144/258. -/
theorem cell6_arrivals :
    iter 144 264666898 = 1 ∧ iter 258 2382002081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264666898 ↔ P 2382002081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 257, value 2. -/
theorem cell6_meet : iter 257 264666898 = iter 257 2382002081 := by
  decide +kernel
/-- Cell 7 at j = 3589: u = 35 + 3589*256 = 918819, B = 529239826, arrivals 129/221. -/
theorem cell7_arrivals :
    iter 129 529239826 = 1 ∧ iter 221 4763158433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529239826 ↔ P 4763158433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 220, value 2. -/
theorem cell7_meet : iter 220 529239826 = iter 220 4763158433 := by
  decide +kernel
/-- Cell 8 at j = 3589: u = 419 + 3589*512 = 1837987, B = 1058680594, arrivals 119/203. -/
theorem cell8_arrivals :
    iter 119 1058680594 = 1 ∧ iter 203 9528125345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058680594 ↔ P 9528125345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 202, value 2. -/
theorem cell8_meet : iter 202 1058680594 = iter 202 9528125345 := by
  decide +kernel
/-- Cell 9 at j = 3589: u = 675 + 3589*1024 = 3675811, B = 2117267218, arrivals 120/177. -/
theorem cell9_arrivals :
    iter 120 2117267218 = 1 ∧ iter 177 19055404961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2117267218 ↔ P 19055404961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2117267218 ≠ iter k 19055404961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3589: u = 163 + 3589*2048 = 7350435, B = 4233850642, arrivals 121/186. -/
theorem cell10_arrivals :
    iter 121 4233850642 = 1 ∧ iter 186 38104655777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4233850642 ↔ P 38104655777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4233850642 ≠ iter k 38104655777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3589: u = 1187 + 3589*4096 = 14701731, B = 8468197138, arrivals 87/263. -/
theorem cell11_arrivals :
    iter 87 8468197138 = 1 ∧ iter 263 76213774241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8468197138 ↔ P 76213774241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 262, value 2. -/
theorem cell11_meet : iter 262 8468197138 = iter 262 76213774241 := by
  decide +kernel
/-- Cell 12 at j = 3589: u = 7331 + 3589*8192 = 29408419, B = 16939249426, arrivals 142/226. -/
theorem cell12_arrivals :
    iter 142 16939249426 = 1 ∧ iter 226 152453244833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16939249426 ↔ P 152453244833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 16939249426 = iter 225 152453244833 := by
  decide +kernel
/-- Cell 13 at j = 3589: u = 3235 + 3589*16384 = 58805411, B = 33871916818, arrivals 124/151. -/
theorem cell13_arrivals :
    iter 124 33871916818 = 1 ∧ iter 151 304847251361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33871916818 ↔ P 304847251361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33871916818 ≠ iter k 304847251361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3589: u = 11427 + 3589*32768 = 117615779, B = 67746688786, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 67746688786 = 1 ∧ iter 125 609720199073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67746688786 ↔ P 609720199073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 60423500. -/
theorem cell14_meet : iter 45 67746688786 = iter 45 609720199073 := by
  decide +kernel
/-- Cell 16 at j = 3589: u = 27811 + 3589*131072 = 470445219, B = 270976446226, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 270976446226 = 1 ∧ iter 127 2438788016033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270976446226 ↔ P 2438788016033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 84, value 56774. -/
theorem cell16_meet : iter 84 270976446226 = iter 84 2438788016033 := by
  decide +kernel
/-- Cell 17 at j = 3589: u = 224419 + 3589*262144 = 941059235, B = 542050119442, arrivals 128/185. -/
theorem cell17_arrivals :
    iter 128 542050119442 = 1 ∧ iter 185 4878451074977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542050119442 ↔ P 4878451074977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 542050119442 ≠ iter k 4878451074977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3589: u = 93347 + 3589*524288 = 1881762979, B = 1083895475986, arrivals 129/232. -/
theorem cell18_arrivals :
    iter 129 1083895475986 = 1 ∧ iter 232 9755059283873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083895475986 ↔ P 9755059283873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1083895475986 ≠ iter k 9755059283873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3589: u = 409824419 + 3589*452984832 = 1626172386467, B = 936675294605074, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 936675294605074 = 1 ∧ iter 191 8430077651445665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936675294605074 ↔ P 8430077651445665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 55007331059. -/
theorem cell28_meet : iter 41 936675294605074 = iter 41 8430077651445665 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3589: [0, 1, 4, 5, 9, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4134610 ≠ iter k 37211489 ∧
    iter k 8269714 ≠ iter k 74427425 ∧
    iter k 66163474 ≠ iter k 595471265 ∧
    iter k 132306706 ≠ iter k 1190760353 ∧
    iter k 2117267218 ≠ iter k 19055404961 ∧
    iter k 4233850642 ≠ iter k 38104655777 ∧
    iter k 33871916818 ≠ iter k 304847251361 ∧
    iter k 542050119442 ≠ iter k 4878451074977 ∧
    iter k 1083895475986 ≠ iter k 9755059283873 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3589
