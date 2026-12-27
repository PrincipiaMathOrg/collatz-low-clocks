set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1596.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1596, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1596 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1596.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1596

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










/-- Cell 0 at j = 1596: u = 0 + 1596*2 = 3192, B = 1838674, arrivals 132/140. -/
theorem cell0_arrivals :
    iter 132 1838674 = 1 ∧ iter 140 16548065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1838674 ↔ P 16548065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 1838674 = iter 139 16548065 := by
  decide +kernel
/-- Cell 1 at j = 1596: u = 1 + 1596*4 = 6385, B = 3677842, arrivals 133/133. -/
theorem cell1_arrivals :
    iter 133 3677842 = 1 ∧ iter 133 33100577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3677842 ↔ P 33100577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 14204. -/
theorem cell1_meet : iter 73 3677842 = iter 73 33100577 := by
  decide +kernel
/-- Cell 2 at j = 1596: u = 7 + 1596*8 = 12775, B = 7358482, arrivals 115/107. -/
theorem cell2_arrivals :
    iter 115 7358482 = 1 ∧ iter 107 66226337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7358482 ↔ P 66226337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 7358482 = iter 114 66226337 := by
  decide +kernel
/-- Cell 3 at j = 1596: u = 11 + 1596*16 = 25547, B = 14715154, arrivals 173/97. -/
theorem cell3_arrivals :
    iter 173 14715154 = 1 ∧ iter 97 132436385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14715154 ↔ P 132436385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 14715154 = iter 172 132436385 := by
  decide +kernel
/-- Cell 4 at j = 1596: u = 19 + 1596*32 = 51091, B = 29428498, arrivals 117/136. -/
theorem cell4_arrivals :
    iter 117 29428498 = 1 ∧ iter 136 264856481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29428498 ↔ P 264856481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29428498 ≠ iter k 264856481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1596: u = 3 + 1596*64 = 102147, B = 58836754, arrivals 145/145. -/
theorem cell5_arrivals :
    iter 145 58836754 = 1 ∧ iter 145 529530785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58836754 ↔ P 529530785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 43193. -/
theorem cell5_meet : iter 96 58836754 = iter 96 529530785 := by
  decide +kernel
/-- Cell 6 at j = 1596: u = 99 + 1596*128 = 204387, B = 117726994, arrivals 138/222. -/
theorem cell6_arrivals :
    iter 138 117726994 = 1 ∧ iter 222 1059542945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117726994 ↔ P 1059542945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 221, value 2. -/
theorem cell6_meet : iter 221 117726994 = iter 221 1059542945 := by
  decide +kernel
/-- Cell 7 at j = 1596: u = 35 + 1596*256 = 408611, B = 235360018, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 235360018 = 1 ∧ iter 158 2118240161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235360018 ↔ P 2118240161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23562578. -/
theorem cell7_meet : iter 16 235360018 = iter 16 2118240161 := by
  decide +kernel
/-- Cell 8 at j = 1596: u = 419 + 1596*512 = 817571, B = 470920978, arrivals 102/75. -/
theorem cell8_arrivals :
    iter 102 470920978 = 1 ∧ iter 75 4238288801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470920978 ↔ P 4238288801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 470920978 ≠ iter k 4238288801 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1596: u = 675 + 1596*1024 = 1634979, B = 941747986, arrivals 141/141. -/
theorem cell9_arrivals :
    iter 141 941747986 = 1 ∧ iter 141 8475731873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941747986 ↔ P 8475731873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 95, value 5690. -/
theorem cell9_meet : iter 95 941747986 = iter 95 8475731873 := by
  decide +kernel
/-- Cell 10 at j = 1596: u = 163 + 1596*2048 = 3268771, B = 1882812178, arrivals 142/150. -/
theorem cell10_arrivals :
    iter 142 1882812178 = 1 ∧ iter 150 16945309601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1882812178 ↔ P 16945309601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 149, value 2. -/
theorem cell10_meet : iter 149 1882812178 = iter 149 16945309601 := by
  decide +kernel
/-- Cell 11 at j = 1596: u = 1187 + 1596*4096 = 6538403, B = 3766120210, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 3766120210 = 1 ∧ iter 143 33895081889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3766120210 ↔ P 33895081889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 29824238. -/
theorem cell11_meet : iter 26 3766120210 = iter 26 33895081889 := by
  decide +kernel
/-- Cell 12 at j = 1596: u = 7331 + 1596*8192 = 13081763, B = 7535095570, arrivals 90/182. -/
theorem cell12_arrivals :
    iter 90 7535095570 = 1 ∧ iter 182 67815860129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7535095570 ↔ P 67815860129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7535095570 = iter 181 67815860129 := by
  decide +kernel
/-- Cell 13 at j = 1596: u = 3235 + 1596*16384 = 26152099, B = 15063609106, arrivals 183/183. -/
theorem cell13_arrivals :
    iter 183 15063609106 = 1 ∧ iter 183 135572481953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15063609106 ↔ P 135572481953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 114777209. -/
theorem cell13_meet : iter 53 15063609106 = iter 53 135572481953 := by
  decide +kernel
/-- Cell 14 at j = 1596: u = 11427 + 1596*32768 = 52309155, B = 30130073362, arrivals 146/146. -/
theorem cell14_arrivals :
    iter 146 30130073362 = 1 ∧ iter 146 271170660257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30130073362 ↔ P 271170660257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 301981547. -/
theorem cell14_meet : iter 32 30130073362 = iter 32 271170660257 := by
  decide +kernel
/-- Cell 16 at j = 1596: u = 27811 + 1596*131072 = 209218723, B = 120509984530, arrivals 167/167. -/
theorem cell16_arrivals :
    iter 167 120509984530 = 1 ∧ iter 167 1084589860769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120509984530 ↔ P 1084589860769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 8867. -/
theorem cell16_meet : iter 76 120509984530 = iter 76 1084589860769 := by
  decide +kernel
/-- Cell 17 at j = 1596: u = 224419 + 1596*262144 = 418606243, B = 241117196050, arrivals 130/168. -/
theorem cell17_arrivals :
    iter 130 241117196050 = 1 ∧ iter 168 2170054764449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241117196050 ↔ P 2170054764449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 241117196050 = iter 167 2170054764449 := by
  decide +kernel
/-- Cell 18 at j = 1596: u = 93347 + 1596*524288 = 836856995, B = 482029629202, arrivals 188/210. -/
theorem cell18_arrivals :
    iter 188 482029629202 = 1 ∧ iter 210 4338266662817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482029629202 ↔ P 4338266662817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 482029629202 = iter 209 4338266662817 := by
  decide +kernel
/-- Cell 28 at j = 1596: u = 409824419 + 1596*452984832 = 723373616291, B = 416663202983698, arrivals 193/193. -/
theorem cell28_arrivals :
    iter 193 416663202983698 = 1 ∧ iter 193 3749968826853281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416663202983698 ↔ P 3749968826853281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 187, value 20. -/
theorem cell28_meet : iter 187 416663202983698 = iter 187 3749968826853281 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1596: [4, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29428498 ≠ iter k 264856481 ∧
    iter k 470920978 ≠ iter k 4238288801 :=
  ⟨cell4_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ1596
