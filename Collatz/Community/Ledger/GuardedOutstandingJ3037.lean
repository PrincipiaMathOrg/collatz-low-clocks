set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3037.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3037, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3037 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3037.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3037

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










/-- Cell 0 at j = 3037: u = 0 + 3037*2 = 6074, B = 3498706, arrivals 125/79. -/
theorem cell0_arrivals :
    iter 125 3498706 = 1 ∧ iter 79 31488353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3498706 ↔ P 31488353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3498706 = iter 124 31488353 := by
  decide +kernel
/-- Cell 1 at j = 3037: u = 1 + 3037*4 = 12149, B = 6997906, arrivals 88/80. -/
theorem cell1_arrivals :
    iter 88 6997906 = 1 ∧ iter 80 62981153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6997906 ↔ P 62981153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 6997906 = iter 87 62981153 := by
  decide +kernel
/-- Cell 2 at j = 3037: u = 7 + 3037*8 = 24303, B = 13998610, arrivals 173/119. -/
theorem cell2_arrivals :
    iter 173 13998610 = 1 ∧ iter 119 125987489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13998610 ↔ P 125987489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 13998610 = iter 172 125987489 := by
  decide +kernel
/-- Cell 3 at j = 3037: u = 11 + 3037*16 = 48603, B = 27995410, arrivals 90/104. -/
theorem cell3_arrivals :
    iter 90 27995410 = 1 ∧ iter 104 251958689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27995410 ↔ P 251958689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2. -/
theorem cell3_meet : iter 103 27995410 = iter 103 251958689 := by
  decide +kernel
/-- Cell 4 at j = 3037: u = 19 + 3037*32 = 97203, B = 55989010, arrivals 278/105. -/
theorem cell4_arrivals :
    iter 278 55989010 = 1 ∧ iter 105 503901089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55989010 ↔ P 503901089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55989010 ≠ iter k 503901089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3037: u = 3 + 3037*64 = 194371, B = 111957778, arrivals 214/176. -/
theorem cell5_arrivals :
    iter 214 111957778 = 1 ∧ iter 176 1007620001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111957778 ↔ P 1007620001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 111957778 = iter 213 1007620001 := by
  decide +kernel
/-- Cell 6 at j = 3037: u = 99 + 3037*128 = 388835, B = 223969042, arrivals 85/234. -/
theorem cell6_arrivals :
    iter 85 223969042 = 1 ∧ iter 234 2015721377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223969042 ↔ P 2015721377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 223969042 ≠ iter k 2015721377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3037: u = 35 + 3037*256 = 777507, B = 447844114, arrivals 170/124. -/
theorem cell7_arrivals :
    iter 170 447844114 = 1 ∧ iter 124 4030597025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447844114 ↔ P 4030597025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 447844114 = iter 169 4030597025 := by
  decide +kernel
/-- Cell 8 at j = 3037: u = 419 + 3037*512 = 1555363, B = 895889170, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 895889170 = 1 ∧ iter 125 8063002529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895889170 ↔ P 8063002529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 7981454. -/
theorem cell8_meet : iter 29 895889170 = iter 29 8063002529 := by
  decide +kernel
/-- Cell 9 at j = 3037: u = 675 + 3037*1024 = 3110563, B = 1791684370, arrivals 191/199. -/
theorem cell9_arrivals :
    iter 191 1791684370 = 1 ∧ iter 199 16125159329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1791684370 ↔ P 16125159329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 1791684370 = iter 198 16125159329 := by
  decide +kernel
/-- Cell 10 at j = 3037: u = 163 + 3037*2048 = 6219939, B = 3582684946, arrivals 265/173. -/
theorem cell10_arrivals :
    iter 265 3582684946 = 1 ∧ iter 173 32244164513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3582684946 ↔ P 32244164513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 264, value 2. -/
theorem cell10_meet : iter 264 3582684946 = iter 264 32244164513 := by
  decide +kernel
/-- Cell 11 at j = 3037: u = 1187 + 3037*4096 = 12440739, B = 7165865746, arrivals 239/136. -/
theorem cell11_arrivals :
    iter 239 7165865746 = 1 ∧ iter 136 64492791713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7165865746 ↔ P 64492791713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7165865746 ≠ iter k 64492791713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3037: u = 7331 + 3037*8192 = 24886435, B = 14334586642, arrivals 113/91. -/
theorem cell12_arrivals :
    iter 113 14334586642 = 1 ∧ iter 91 129011279777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14334586642 ↔ P 129011279777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 112, value 2. -/
theorem cell12_meet : iter 112 14334586642 = iter 112 129011279777 := by
  decide +kernel
/-- Cell 13 at j = 3037: u = 3235 + 3037*16384 = 49761443, B = 28662591250, arrivals 241/241. -/
theorem cell13_arrivals :
    iter 241 28662591250 = 1 ∧ iter 241 257963321249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28662591250 ↔ P 257963321249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 4318841. -/
theorem cell13_meet : iter 65 28662591250 = iter 65 257963321249 := by
  decide +kernel
/-- Cell 14 at j = 3037: u = 11427 + 3037*32768 = 99527843, B = 57328037650, arrivals 215/204. -/
theorem cell14_arrivals :
    iter 215 57328037650 = 1 ∧ iter 204 515952338849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57328037650 ↔ P 515952338849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57328037650 ≠ iter k 515952338849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3037: u = 27811 + 3037*131072 = 398093475, B = 229301841682, arrivals 198/133. -/
theorem cell16_arrivals :
    iter 198 229301841682 = 1 ∧ iter 133 2063716575137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229301841682 ↔ P 2063716575137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 229301841682 ≠ iter k 2063716575137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3037: u = 224419 + 3037*262144 = 796355747, B = 458700910354, arrivals 96/226. -/
theorem cell17_arrivals :
    iter 96 458700910354 = 1 ∧ iter 226 4128308193185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458700910354 ↔ P 4128308193185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 458700910354 = iter 225 4128308193185 := by
  decide +kernel
/-- Cell 18 at j = 3037: u = 93347 + 3037*524288 = 1592356003, B = 917197057810, arrivals 143/246. -/
theorem cell18_arrivals :
    iter 143 917197057810 = 1 ∧ iter 246 8254773520289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917197057810 ↔ P 8254773520289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 917197057810 ≠ iter k 8254773520289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3037: u = 409824419 + 3037*452984832 = 1376124759203, B = 792647861301010, arrivals 297/297. -/
theorem cell28_arrivals :
    iter 297 792647861301010 = 1 ∧ iter 297 7133830751709089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792647861301010 ↔ P 7133830751709089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 17455933064. -/
theorem cell28_meet : iter 44 792647861301010 = iter 44 7133830751709089 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3037: [4, 6, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 55989010 ≠ iter k 503901089 ∧
    iter k 223969042 ≠ iter k 2015721377 ∧
    iter k 7165865746 ≠ iter k 64492791713 ∧
    iter k 57328037650 ≠ iter k 515952338849 ∧
    iter k 229301841682 ≠ iter k 2063716575137 ∧
    iter k 917197057810 ≠ iter k 8254773520289 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3037
