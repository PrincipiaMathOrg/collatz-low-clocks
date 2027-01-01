set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 833.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 833, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 833 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 833.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ833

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










/-- Cell 0 at j = 833: u = 0 + 833*2 = 1666, B = 959698, arrivals 66/177. -/
theorem cell0_arrivals :
    iter 66 959698 = 1 ∧ iter 177 8637281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959698 ↔ P 8637281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 959698 ≠ iter k 8637281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 833: u = 1 + 833*4 = 3333, B = 1919890, arrivals 51/178. -/
theorem cell1_arrivals :
    iter 51 1919890 = 1 ∧ iter 178 17279009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1919890 ↔ P 17279009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1919890 ≠ iter k 17279009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 833: u = 7 + 833*8 = 6671, B = 3842578, arrivals 76/95. -/
theorem cell2_arrivals :
    iter 76 3842578 = 1 ∧ iter 95 34583201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3842578 ↔ P 34583201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3842578 ≠ iter k 34583201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 833: u = 11 + 833*16 = 13339, B = 7683346, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 7683346 = 1 ∧ iter 142 69150113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7683346 ↔ P 69150113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 9758. -/
theorem cell3_meet : iter 54 7683346 = iter 54 69150113 := by
  decide +kernel
/-- Cell 4 at j = 833: u = 19 + 833*32 = 26675, B = 15364882, arrivals 143/208. -/
theorem cell4_arrivals :
    iter 143 15364882 = 1 ∧ iter 208 138283937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15364882 ↔ P 138283937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15364882 ≠ iter k 138283937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 833: u = 3 + 833*64 = 53315, B = 30709522, arrivals 163/90. -/
theorem cell5_arrivals :
    iter 163 30709522 = 1 ∧ iter 90 276385697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30709522 ↔ P 276385697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30709522 ≠ iter k 276385697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 833: u = 99 + 833*128 = 106723, B = 61472530, arrivals 72/72. -/
theorem cell6_arrivals :
    iter 72 61472530 = 1 ∧ iter 72 553252769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61472530 ↔ P 553252769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 346565. -/
theorem cell6_meet : iter 36 61472530 = iter 36 553252769 := by
  decide +kernel
/-- Cell 7 at j = 833: u = 35 + 833*256 = 213283, B = 122851090, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 122851090 = 1 ∧ iter 81 1105659809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122851090 ↔ P 1105659809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 18448472. -/
theorem cell7_meet : iter 17 122851090 = iter 17 1105659809 := by
  decide +kernel
/-- Cell 8 at j = 833: u = 419 + 833*512 = 426915, B = 245903122, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 245903122 = 1 ∧ iter 147 2213128097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245903122 ↔ P 2213128097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 46735886. -/
theorem cell8_meet : iter 23 245903122 = iter 23 2213128097 := by
  decide +kernel
/-- Cell 9 at j = 833: u = 675 + 833*1024 = 853667, B = 491712274, arrivals 148/159. -/
theorem cell9_arrivals :
    iter 148 491712274 = 1 ∧ iter 159 4425410465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491712274 ↔ P 4425410465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 491712274 ≠ iter k 4425410465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 833: u = 163 + 833*2048 = 1706147, B = 982740754, arrivals 187/214. -/
theorem cell10_arrivals :
    iter 187 982740754 = 1 ∧ iter 214 8844666785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982740754 ↔ P 8844666785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 982740754 ≠ iter k 8844666785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 833: u = 1187 + 833*4096 = 3413155, B = 1965977362, arrivals 234/234. -/
theorem cell11_arrivals :
    iter 234 1965977362 = 1 ∧ iter 234 17693796257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1965977362 ↔ P 17693796257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 73, value 10415. -/
theorem cell11_meet : iter 73 1965977362 = iter 73 17693796257 := by
  decide +kernel
/-- Cell 12 at j = 833: u = 7331 + 833*8192 = 6831267, B = 3934809874, arrivals 86/162. -/
theorem cell12_arrivals :
    iter 86 3934809874 = 1 ∧ iter 162 35413288865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3934809874 ↔ P 35413288865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 3934809874 = iter 161 35413288865 := by
  decide +kernel
/-- Cell 13 at j = 833: u = 3235 + 833*16384 = 13651107, B = 7863037714, arrivals 247/163. -/
theorem cell13_arrivals :
    iter 247 7863037714 = 1 ∧ iter 163 70767339425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7863037714 ↔ P 70767339425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 246, value 2. -/
theorem cell13_meet : iter 246 7863037714 = iter 246 70767339425 := by
  decide +kernel
/-- Cell 14 at j = 833: u = 11427 + 833*32768 = 27307171, B = 15728930578, arrivals 164/237. -/
theorem cell14_arrivals :
    iter 164 15728930578 = 1 ∧ iter 237 141560375201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15728930578 ↔ P 141560375201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15728930578 ≠ iter k 141560375201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 833: u = 27811 + 833*131072 = 109210787, B = 62905413394, arrivals 174/220. -/
theorem cell16_arrivals :
    iter 174 62905413394 = 1 ∧ iter 220 566148720545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62905413394 ↔ P 566148720545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 219, value 2. -/
theorem cell16_meet : iter 219 62905413394 = iter 219 566148720545 := by
  decide +kernel
/-- Cell 17 at j = 833: u = 224419 + 833*262144 = 218590371, B = 125908053778, arrivals 148/221. -/
theorem cell17_arrivals :
    iter 148 125908053778 = 1 ∧ iter 221 1133172484001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125908053778 ↔ P 1133172484001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 125908053778 ≠ iter k 1133172484001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 833: u = 93347 + 833*524288 = 436825251, B = 251611344658, arrivals 260/176. -/
theorem cell18_arrivals :
    iter 260 251611344658 = 1 ∧ iter 176 2264502101921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251611344658 ↔ P 2264502101921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 259, value 2. -/
theorem cell18_meet : iter 259 251611344658 = iter 259 2264502101921 := by
  decide +kernel
/-- Cell 28 at j = 833: u = 409824419 + 833*452984832 = 377746189475, B = 217581805137682, arrivals 273/143. -/
theorem cell28_arrivals :
    iter 273 217581805137682 = 1 ∧ iter 143 1958236246239137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217581805137682 ↔ P 1958236246239137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 217581805137682 = iter 272 1958236246239137 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 833: [0, 1, 2, 4, 5, 9, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 959698 ≠ iter k 8637281 ∧
    iter k 1919890 ≠ iter k 17279009 ∧
    iter k 3842578 ≠ iter k 34583201 ∧
    iter k 15364882 ≠ iter k 138283937 ∧
    iter k 30709522 ≠ iter k 276385697 ∧
    iter k 491712274 ≠ iter k 4425410465 ∧
    iter k 982740754 ≠ iter k 8844666785 ∧
    iter k 15728930578 ≠ iter k 141560375201 ∧
    iter k 125908053778 ≠ iter k 1133172484001 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ833
