set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 528.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 528, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 528 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 528.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ528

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










/-- Cell 0 at j = 528: u = 0 + 528*2 = 1056, B = 608338, arrivals 113/216. -/
theorem cell0_arrivals :
    iter 113 608338 = 1 ∧ iter 216 5475041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608338 ↔ P 5475041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 608338 ≠ iter k 5475041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 528: u = 1 + 528*4 = 2113, B = 1217170, arrivals 152/152. -/
theorem cell1_arrivals :
    iter 152 1217170 = 1 ∧ iter 152 10954529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217170 ↔ P 10954529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 375617. -/
theorem cell1_meet : iter 54 1217170 = iter 54 10954529 := by
  decide +kernel
/-- Cell 2 at j = 528: u = 7 + 528*8 = 4231, B = 2437138, arrivals 69/115. -/
theorem cell2_arrivals :
    iter 69 2437138 = 1 ∧ iter 115 21934241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2437138 ↔ P 21934241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 2437138 = iter 114 21934241 := by
  decide +kernel
/-- Cell 3 at j = 528: u = 11 + 528*16 = 8459, B = 4872466, arrivals 81/81. -/
theorem cell3_arrivals :
    iter 81 4872466 = 1 ∧ iter 81 43852193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4872466 ↔ P 43852193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 60, value 2612. -/
theorem cell3_meet : iter 60 4872466 = iter 60 43852193 := by
  decide +kernel
/-- Cell 4 at j = 528: u = 19 + 528*32 = 16915, B = 9743122, arrivals 136/136. -/
theorem cell4_arrivals :
    iter 136 9743122 = 1 ∧ iter 136 87688097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9743122 ↔ P 87688097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 47. -/
theorem cell4_meet : iter 70 9743122 = iter 70 87688097 := by
  decide +kernel
/-- Cell 5 at j = 528: u = 3 + 528*64 = 33795, B = 19466002, arrivals 83/99. -/
theorem cell5_arrivals :
    iter 83 19466002 = 1 ∧ iter 99 175194017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19466002 ↔ P 175194017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 98, value 2. -/
theorem cell5_meet : iter 98 19466002 = iter 98 175194017 := by
  decide +kernel
/-- Cell 6 at j = 528: u = 99 + 528*128 = 67683, B = 38985490, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 38985490 = 1 ∧ iter 111 350869409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38985490 ↔ P 350869409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 2083925. -/
theorem cell6_meet : iter 28 38985490 = iter 28 350869409 := by
  decide +kernel
/-- Cell 7 at j = 528: u = 35 + 528*256 = 135203, B = 77877010, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 77877010 = 1 ∧ iter 82 700893089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77877010 ↔ P 700893089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7796495. -/
theorem cell7_meet : iter 16 77877010 = iter 16 700893089 := by
  decide +kernel
/-- Cell 8 at j = 528: u = 419 + 528*512 = 270755, B = 155954962, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 155954962 = 1 ∧ iter 105 1403594657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155954962 ↔ P 1403594657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 11709830. -/
theorem cell8_meet : iter 18 155954962 = iter 18 1403594657 := by
  decide +kernel
/-- Cell 9 at j = 528: u = 675 + 528*1024 = 541347, B = 311815954, arrivals 152/136. -/
theorem cell9_arrivals :
    iter 152 311815954 = 1 ∧ iter 136 2806343585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311815954 ↔ P 2806343585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 311815954 = iter 151 2806343585 := by
  decide +kernel
/-- Cell 10 at j = 528: u = 163 + 528*2048 = 1081507, B = 622948114, arrivals 88/123. -/
theorem cell10_arrivals :
    iter 88 622948114 = 1 ∧ iter 123 5606533025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622948114 ↔ P 5606533025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 622948114 ≠ iter k 5606533025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 528: u = 1187 + 528*4096 = 2163875, B = 1246392082, arrivals 124/124. -/
theorem cell11_arrivals :
    iter 124 1246392082 = 1 ∧ iter 124 11217528737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246392082 ↔ P 11217528737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 41735. -/
theorem cell11_meet : iter 64 1246392082 = iter 64 11217528737 := by
  decide +kernel
/-- Cell 12 at j = 528: u = 7331 + 528*8192 = 4332707, B = 2495639314, arrivals 155/109. -/
theorem cell12_arrivals :
    iter 155 2495639314 = 1 ∧ iter 109 22460753825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2495639314 ↔ P 22460753825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 154, value 2. -/
theorem cell12_meet : iter 154 2495639314 = iter 154 22460753825 := by
  decide +kernel
/-- Cell 13 at j = 528: u = 3235 + 528*16384 = 8653987, B = 4984696594, arrivals 229/191. -/
theorem cell13_arrivals :
    iter 229 4984696594 = 1 ∧ iter 191 44862269345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4984696594 ↔ P 44862269345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 228, value 2. -/
theorem cell13_meet : iter 228 4984696594 = iter 228 44862269345 := by
  decide +kernel
/-- Cell 14 at j = 528: u = 11427 + 528*32768 = 17312931, B = 9972248338, arrivals 173/108. -/
theorem cell14_arrivals :
    iter 173 9972248338 = 1 ∧ iter 108 89750235041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9972248338 ↔ P 89750235041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9972248338 ≠ iter k 89750235041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 528: u = 27811 + 528*131072 = 69233827, B = 39878684434, arrivals 159/194. -/
theorem cell16_arrivals :
    iter 159 39878684434 = 1 ∧ iter 194 358908159905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39878684434 ↔ P 358908159905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 39878684434 ≠ iter k 358908159905 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 528: u = 224419 + 528*262144 = 138636451, B = 79854595858, arrivals 111/160. -/
theorem cell17_arrivals :
    iter 111 79854595858 = 1 ∧ iter 160 718691362721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79854595858 ↔ P 718691362721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 79854595858 ≠ iter k 718691362721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 528: u = 93347 + 528*524288 = 276917411, B = 159504428818, arrivals 96/131. -/
theorem cell18_arrivals :
    iter 96 159504428818 = 1 ∧ iter 131 1435539859361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159504428818 ↔ P 1435539859361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 159504428818 ≠ iter k 1435539859361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 528: u = 409824419 + 528*452984832 = 239585815715, B = 138001429851922, arrivals 166/166. -/
theorem cell28_arrivals :
    iter 166 138001429851922 = 1 ∧ iter 166 1242012868667297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138001429851922 ↔ P 1242012868667297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 72938630324. -/
theorem cell28_meet : iter 41 138001429851922 = iter 41 1242012868667297 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 528: [0, 10, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 608338 ≠ iter k 5475041 ∧
    iter k 622948114 ≠ iter k 5606533025 ∧
    iter k 9972248338 ≠ iter k 89750235041 ∧
    iter k 39878684434 ≠ iter k 358908159905 ∧
    iter k 79854595858 ≠ iter k 718691362721 ∧
    iter k 159504428818 ≠ iter k 1435539859361 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ528
