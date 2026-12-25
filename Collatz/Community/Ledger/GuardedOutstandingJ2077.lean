set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2077.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2077, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2077 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2077.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2077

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










/-- Cell 0 at j = 2077: u = 0 + 2077*2 = 4154, B = 2392786, arrivals 69/69. -/
theorem cell0_arrivals :
    iter 69 2392786 = 1 ∧ iter 69 21535073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2392786 ↔ P 21535073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 2249. -/
theorem cell0_meet : iter 37 2392786 = iter 37 21535073 := by
  decide +kernel
/-- Cell 1 at j = 2077: u = 1 + 2077*4 = 8309, B = 4786066, arrivals 70/219. -/
theorem cell1_arrivals :
    iter 70 4786066 = 1 ∧ iter 219 43074593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4786066 ↔ P 43074593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4786066 ≠ iter k 43074593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2077: u = 7 + 2077*8 = 16623, B = 9574930, arrivals 90/212. -/
theorem cell2_arrivals :
    iter 90 9574930 = 1 ∧ iter 212 86174369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9574930 ↔ P 86174369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 211, value 2. -/
theorem cell2_meet : iter 211 9574930 = iter 211 86174369 := by
  decide +kernel
/-- Cell 3 at j = 2077: u = 11 + 2077*16 = 33243, B = 19148050, arrivals 156/102. -/
theorem cell3_arrivals :
    iter 156 19148050 = 1 ∧ iter 102 172332449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19148050 ↔ P 172332449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 19148050 = iter 155 172332449 := by
  decide +kernel
/-- Cell 4 at j = 2077: u = 19 + 2077*32 = 66483, B = 38294290, arrivals 73/138. -/
theorem cell4_arrivals :
    iter 73 38294290 = 1 ∧ iter 138 344648609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38294290 ↔ P 344648609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38294290 ≠ iter k 344648609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2077: u = 3 + 2077*64 = 132931, B = 76568338, arrivals 169/139. -/
theorem cell5_arrivals :
    iter 169 76568338 = 1 ∧ iter 139 689115041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76568338 ↔ P 689115041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 168, value 2. -/
theorem cell5_meet : iter 168 76568338 = iter 168 689115041 := by
  decide +kernel
/-- Cell 6 at j = 2077: u = 99 + 2077*128 = 265955, B = 153190162, arrivals 140/140. -/
theorem cell6_arrivals :
    iter 140 153190162 = 1 ∧ iter 140 1378711457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153190162 ↔ P 1378711457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 2334467. -/
theorem cell6_meet : iter 52 153190162 = iter 52 1378711457 := by
  decide +kernel
/-- Cell 7 at j = 2077: u = 35 + 2077*256 = 531747, B = 306286354, arrivals 179/160. -/
theorem cell7_arrivals :
    iter 179 306286354 = 1 ∧ iter 160 2756577185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306286354 ↔ P 2756577185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 306286354 ≠ iter k 2756577185 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2077: u = 419 + 2077*512 = 1063843, B = 612773650, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 612773650 = 1 ∧ iter 161 5514962849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612773650 ↔ P 5514962849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 12283166. -/
theorem cell8_meet : iter 31 612773650 = iter 31 5514962849 := by
  decide +kernel
/-- Cell 9 at j = 2077: u = 675 + 2077*1024 = 2127523, B = 1225453330, arrivals 219/162. -/
theorem cell9_arrivals :
    iter 219 1225453330 = 1 ∧ iter 162 11029079969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225453330 ↔ P 11029079969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1225453330 ≠ iter k 11029079969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2077: u = 163 + 2077*2048 = 4253859, B = 2450222866, arrivals 144/144. -/
theorem cell10_arrivals :
    iter 144 2450222866 = 1 ∧ iter 144 22052005793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2450222866 ↔ P 22052005793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 209. -/
theorem cell10_meet : iter 117 2450222866 = iter 117 22052005793 := by
  decide +kernel
/-- Cell 11 at j = 2077: u = 1187 + 2077*4096 = 8508579, B = 4900941586, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 4900941586 = 1 ∧ iter 183 44108474273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4900941586 ↔ P 44108474273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 88516118. -/
theorem cell11_meet : iter 47 4900941586 = iter 47 44108474273 := by
  decide +kernel
/-- Cell 12 at j = 2077: u = 7331 + 2077*8192 = 17022115, B = 9804738322, arrivals 100/165. -/
theorem cell12_arrivals :
    iter 100 9804738322 = 1 ∧ iter 165 88242644897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9804738322 ↔ P 88242644897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9804738322 ≠ iter k 88242644897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2077: u = 3235 + 2077*16384 = 34032803, B = 19602894610, arrivals 101/185. -/
theorem cell13_arrivals :
    iter 101 19602894610 = 1 ∧ iter 185 176426051489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19602894610 ↔ P 176426051489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 19602894610 = iter 184 176426051489 := by
  decide +kernel
/-- Cell 14 at j = 2077: u = 11427 + 2077*32768 = 68070563, B = 39208644370, arrivals 186/186. -/
theorem cell14_arrivals :
    iter 186 39208644370 = 1 ∧ iter 186 352877799329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39208644370 ↔ P 352877799329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 442093943. -/
theorem cell14_meet : iter 35 39208644370 = iter 35 352877799329 := by
  decide +kernel
/-- Cell 16 at j = 2077: u = 27811 + 2077*131072 = 272264355, B = 156824268562, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 156824268562 = 1 ∧ iter 115 1411418417057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156824268562 ↔ P 1411418417057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 92306. -/
theorem cell16_meet : iter 73 156824268562 = iter 73 1411418417057 := by
  decide +kernel
/-- Cell 17 at j = 2077: u = 224419 + 2077*262144 = 544697507, B = 313745764114, arrivals 197/189. -/
theorem cell17_arrivals :
    iter 197 313745764114 = 1 ∧ iter 189 2823711877025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313745764114 ↔ P 2823711877025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 313745764114 = iter 196 2823711877025 := by
  decide +kernel
/-- Cell 18 at j = 2077: u = 93347 + 2077*524288 = 1089039523, B = 627286765330, arrivals 152/152. -/
theorem cell18_arrivals :
    iter 152 627286765330 = 1 ∧ iter 152 5645580887969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627286765330 ↔ P 5645580887969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 209. -/
theorem cell18_meet : iter 125 627286765330 = iter 125 5645580887969 := by
  decide +kernel
/-- Cell 28 at j = 2077: u = 409824419 + 2077*452984832 = 941259320483, B = 542165368598290, arrivals 241/203. -/
theorem cell28_arrivals :
    iter 241 542165368598290 = 1 ∧ iter 203 4879488317384609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542165368598290 ↔ P 4879488317384609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 542165368598290 = iter 240 4879488317384609 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2077: [1, 4, 7, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4786066 ≠ iter k 43074593 ∧
    iter k 38294290 ≠ iter k 344648609 ∧
    iter k 306286354 ≠ iter k 2756577185 ∧
    iter k 1225453330 ≠ iter k 11029079969 ∧
    iter k 9804738322 ≠ iter k 88242644897 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2077
