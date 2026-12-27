set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2092.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2092, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2092 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2092.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2092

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










/-- Cell 0 at j = 2092: u = 0 + 2092*2 = 4184, B = 2410066, arrivals 172/153. -/
theorem cell0_arrivals :
    iter 172 2410066 = 1 ∧ iter 153 21690593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2410066 ↔ P 21690593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2410066 ≠ iter k 21690593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2092: u = 1 + 2092*4 = 8369, B = 4820626, arrivals 81/192. -/
theorem cell1_arrivals :
    iter 81 4820626 = 1 ∧ iter 192 43385633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4820626 ↔ P 43385633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4820626 ≠ iter k 43385633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2092: u = 7 + 2092*8 = 16743, B = 9644050, arrivals 174/174. -/
theorem cell2_arrivals :
    iter 174 9644050 = 1 ∧ iter 174 86796449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9644050 ↔ P 86796449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 65, value 13079. -/
theorem cell2_meet : iter 65 9644050 = iter 65 86796449 := by
  decide +kernel
/-- Cell 3 at j = 2092: u = 11 + 2092*16 = 33483, B = 19286290, arrivals 175/137. -/
theorem cell3_arrivals :
    iter 175 19286290 = 1 ∧ iter 137 173576609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19286290 ↔ P 173576609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 19286290 = iter 174 173576609 := by
  decide +kernel
/-- Cell 4 at j = 2092: u = 19 + 2092*32 = 66963, B = 38570770, arrivals 68/100. -/
theorem cell4_arrivals :
    iter 68 38570770 = 1 ∧ iter 100 347136929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38570770 ↔ P 347136929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 38570770 = iter 99 347136929 := by
  decide +kernel
/-- Cell 5 at j = 2092: u = 3 + 2092*64 = 133891, B = 77121298, arrivals 139/93. -/
theorem cell5_arrivals :
    iter 139 77121298 = 1 ∧ iter 93 694091681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77121298 ↔ P 694091681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 77121298 = iter 138 694091681 := by
  decide +kernel
/-- Cell 6 at j = 2092: u = 99 + 2092*128 = 267875, B = 154296082, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 154296082 = 1 ∧ iter 178 1388664737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154296082 ↔ P 1388664737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 13033433. -/
theorem cell6_meet : iter 21 154296082 = iter 21 1388664737 := by
  decide +kernel
/-- Cell 7 at j = 2092: u = 35 + 2092*256 = 535587, B = 308498194, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 308498194 = 1 ∧ iter 171 2776483745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308498194 ↔ P 2776483745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30884654. -/
theorem cell7_meet : iter 16 308498194 = iter 16 2776483745 := by
  decide +kernel
/-- Cell 8 at j = 2092: u = 419 + 2092*512 = 1071523, B = 617197330, arrivals 264/96. -/
theorem cell8_arrivals :
    iter 264 617197330 = 1 ∧ iter 96 5554775969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617197330 ↔ P 5554775969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 263, value 2. -/
theorem cell8_meet : iter 263 617197330 = iter 263 5554775969 := by
  decide +kernel
/-- Cell 9 at j = 2092: u = 675 + 2092*1024 = 2142883, B = 1234300690, arrivals 105/143. -/
theorem cell9_arrivals :
    iter 105 1234300690 = 1 ∧ iter 143 11108706209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234300690 ↔ P 11108706209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 1234300690 = iter 142 11108706209 := by
  decide +kernel
/-- Cell 10 at j = 2092: u = 163 + 2092*2048 = 4284579, B = 2467917586, arrivals 106/174. -/
theorem cell10_arrivals :
    iter 106 2467917586 = 1 ∧ iter 174 22211258273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2467917586 ↔ P 22211258273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2467917586 = iter 173 22211258273 := by
  decide +kernel
/-- Cell 11 at j = 2092: u = 1187 + 2092*4096 = 8570019, B = 4936331026, arrivals 202/107. -/
theorem cell11_arrivals :
    iter 202 4936331026 = 1 ∧ iter 107 44426979233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4936331026 ↔ P 44426979233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4936331026 ≠ iter k 44426979233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2092: u = 7331 + 2092*8192 = 17144995, B = 9875517202, arrivals 146/195. -/
theorem cell12_arrivals :
    iter 146 9875517202 = 1 ∧ iter 195 88879654817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9875517202 ↔ P 88879654817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9875517202 ≠ iter k 88879654817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2092: u = 3235 + 2092*16384 = 34278563, B = 19744452370, arrivals 250/296. -/
theorem cell13_arrivals :
    iter 250 19744452370 = 1 ∧ iter 296 177700071329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19744452370 ↔ P 177700071329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 295, value 2. -/
theorem cell13_meet : iter 295 19744452370 = iter 295 177700071329 := by
  decide +kernel
/-- Cell 14 at j = 2092: u = 11427 + 2092*32768 = 68562083, B = 39491759890, arrivals 186/186. -/
theorem cell14_arrivals :
    iter 186 39491759890 = 1 ∧ iter 186 355425839009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39491759890 ↔ P 355425839009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 296857460. -/
theorem cell14_meet : iter 34 39491759890 = iter 34 355425839009 := by
  decide +kernel
/-- Cell 16 at j = 2092: u = 27811 + 2092*131072 = 274230435, B = 157956730642, arrivals 104/150. -/
theorem cell16_arrivals :
    iter 104 157956730642 = 1 ∧ iter 150 1421610575777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157956730642 ↔ P 1421610575777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 157956730642 = iter 149 1421610575777 := by
  decide +kernel
/-- Cell 17 at j = 2092: u = 224419 + 2092*262144 = 548629667, B = 316010688274, arrivals 170/165. -/
theorem cell17_arrivals :
    iter 170 316010688274 = 1 ∧ iter 165 2844096194465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316010688274 ↔ P 2844096194465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 316010688274 ≠ iter k 2844096194465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2092: u = 93347 + 2092*524288 = 1096903843, B = 631816613650, arrivals 114/255. -/
theorem cell18_arrivals :
    iter 114 631816613650 = 1 ∧ iter 255 5686349522849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631816613650 ↔ P 5686349522849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 631816613650 ≠ iter k 5686349522849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2092: u = 409824419 + 2092*452984832 = 948054092963, B = 546079157546770, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 546079157546770 = 1 ∧ iter 206 4914712417920929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546079157546770 ↔ P 4914712417920929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 610187951. -/
theorem cell28_meet : iter 80 546079157546770 = iter 80 4914712417920929 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2092: [0, 1, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2410066 ≠ iter k 21690593 ∧
    iter k 4820626 ≠ iter k 43385633 ∧
    iter k 4936331026 ≠ iter k 44426979233 ∧
    iter k 9875517202 ≠ iter k 88879654817 ∧
    iter k 316010688274 ≠ iter k 2844096194465 ∧
    iter k 631816613650 ≠ iter k 5686349522849 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2092
