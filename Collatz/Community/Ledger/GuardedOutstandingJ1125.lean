set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1125.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1125, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1125 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1125.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1125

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










/-- Cell 0 at j = 1125: u = 0 + 1125*2 = 2250, B = 1296082, arrivals 160/68. -/
theorem cell0_arrivals :
    iter 160 1296082 = 1 ∧ iter 68 11664737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1296082 ↔ P 11664737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 1296082 = iter 159 11664737 := by
  decide +kernel
/-- Cell 1 at j = 1125: u = 1 + 1125*4 = 4501, B = 2592658, arrivals 69/253. -/
theorem cell1_arrivals :
    iter 69 2592658 = 1 ∧ iter 253 23333921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2592658 ↔ P 23333921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 252, value 2. -/
theorem cell1_meet : iter 252 2592658 = iter 252 23333921 := by
  decide +kernel
/-- Cell 2 at j = 1125: u = 7 + 1125*8 = 9007, B = 5188114, arrivals 70/119. -/
theorem cell2_arrivals :
    iter 70 5188114 = 1 ∧ iter 119 46693025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5188114 ↔ P 46693025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5188114 ≠ iter k 46693025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1125: u = 11 + 1125*16 = 18011, B = 10374418, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 10374418 = 1 ∧ iter 125 93369761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10374418 ↔ P 93369761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 686. -/
theorem cell3_meet : iter 44 10374418 = iter 44 93369761 := by
  decide +kernel
/-- Cell 4 at j = 1125: u = 19 + 1125*32 = 36019, B = 20747026, arrivals 107/121. -/
theorem cell4_arrivals :
    iter 107 20747026 = 1 ∧ iter 121 186723233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20747026 ↔ P 186723233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 20747026 = iter 120 186723233 := by
  decide +kernel
/-- Cell 5 at j = 1125: u = 3 + 1125*64 = 72003, B = 41473810, arrivals 192/192. -/
theorem cell5_arrivals :
    iter 192 41473810 = 1 ∧ iter 192 373264289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41473810 ↔ P 373264289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 4433870. -/
theorem cell5_meet : iter 27 41473810 = iter 27 373264289 := by
  decide +kernel
/-- Cell 6 at j = 1125: u = 99 + 1125*128 = 144099, B = 83001106, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 83001106 = 1 ∧ iter 109 747009953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83001106 ↔ P 747009953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 4991321. -/
theorem cell6_meet : iter 31 83001106 = iter 31 747009953 := by
  decide +kernel
/-- Cell 7 at j = 1125: u = 35 + 1125*256 = 288035, B = 165908242, arrivals 124/148. -/
theorem cell7_arrivals :
    iter 124 165908242 = 1 ∧ iter 148 1493174177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165908242 ↔ P 1493174177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 165908242 = iter 147 1493174177 := by
  decide +kernel
/-- Cell 8 at j = 1125: u = 419 + 1125*512 = 576419, B = 332017426, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 332017426 = 1 ∧ iter 141 2988156833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332017426 ↔ P 2988156833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 4436903. -/
theorem cell8_meet : iter 30 332017426 = iter 30 2988156833 := by
  decide +kernel
/-- Cell 9 at j = 1125: u = 675 + 1125*1024 = 1152675, B = 663940882, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 663940882 = 1 ∧ iter 126 5975467937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663940882 ↔ P 5975467937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 15773420. -/
theorem cell9_meet : iter 26 663940882 = iter 26 5975467937 := by
  decide +kernel
/-- Cell 10 at j = 1125: u = 163 + 1125*2048 = 2304163, B = 1327197970, arrivals 78/170. -/
theorem cell10_arrivals :
    iter 78 1327197970 = 1 ∧ iter 170 11944781729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1327197970 ↔ P 11944781729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 1327197970 = iter 169 11944781729 := by
  decide +kernel
/-- Cell 11 at j = 1125: u = 1187 + 1125*4096 = 4609187, B = 2654891794, arrivals 128/263. -/
theorem cell11_arrivals :
    iter 128 2654891794 = 1 ∧ iter 263 23894026145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2654891794 ↔ P 23894026145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2654891794 ≠ iter k 23894026145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1125: u = 7331 + 1125*8192 = 9223331, B = 5312638738, arrivals 172/199. -/
theorem cell12_arrivals :
    iter 172 5312638738 = 1 ∧ iter 199 47813748641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5312638738 ↔ P 47813748641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5312638738 ≠ iter k 47813748641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1125: u = 3235 + 1125*16384 = 18435235, B = 10618695442, arrivals 154/214. -/
theorem cell13_arrivals :
    iter 154 10618695442 = 1 ∧ iter 214 95568258977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10618695442 ↔ P 95568258977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 10618695442 = iter 213 95568258977 := by
  decide +kernel
/-- Cell 14 at j = 1125: u = 11427 + 1125*32768 = 36875427, B = 21240246034, arrivals 131/166. -/
theorem cell14_arrivals :
    iter 131 21240246034 = 1 ∧ iter 166 191162214305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21240246034 ↔ P 191162214305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21240246034 ≠ iter k 191162214305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1125: u = 27811 + 1125*131072 = 147483811, B = 84950675218, arrivals 241/222. -/
theorem cell16_arrivals :
    iter 241 84950675218 = 1 ∧ iter 222 764556076961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84950675218 ↔ P 764556076961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 84950675218 ≠ iter k 764556076961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1125: u = 224419 + 1125*262144 = 295136419, B = 169998577426, arrivals 158/204. -/
theorem cell17_arrivals :
    iter 158 169998577426 = 1 ∧ iter 204 1529987196833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169998577426 ↔ P 1529987196833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 169998577426 = iter 203 1529987196833 := by
  decide +kernel
/-- Cell 18 at j = 1125: u = 93347 + 1125*524288 = 589917347, B = 339792391954, arrivals 159/205. -/
theorem cell18_arrivals :
    iter 159 339792391954 = 1 ∧ iter 205 3058131527585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339792391954 ↔ P 3058131527585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 339792391954 = iter 204 3058131527585 := by
  decide +kernel
/-- Cell 28 at j = 1125: u = 409824419 + 1125*452984832 = 510017760419, B = 293770230001426, arrivals 145/210. -/
theorem cell28_arrivals :
    iter 145 293770230001426 = 1 ∧ iter 210 2643932070012833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293770230001426 ↔ P 2643932070012833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 293770230001426 ≠ iter k 2643932070012833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1125: [2, 11, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5188114 ≠ iter k 46693025 ∧
    iter k 2654891794 ≠ iter k 23894026145 ∧
    iter k 5312638738 ≠ iter k 47813748641 ∧
    iter k 21240246034 ≠ iter k 191162214305 ∧
    iter k 84950675218 ≠ iter k 764556076961 ∧
    iter k 293770230001426 ≠ iter k 2643932070012833 :=
  ⟨cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1125
