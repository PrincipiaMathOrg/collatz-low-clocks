set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1528.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1528, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1528 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1528.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1528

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










/-- Cell 0 at j = 1528: u = 0 + 1528*2 = 3056, B = 1760338, arrivals 86/181. -/
theorem cell0_arrivals :
    iter 86 1760338 = 1 ∧ iter 181 15843041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1760338 ↔ P 15843041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1760338 ≠ iter k 15843041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1528: u = 1 + 1528*4 = 6113, B = 3521170, arrivals 68/68. -/
theorem cell1_arrivals :
    iter 68 3521170 = 1 ∧ iter 68 31690529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3521170 ↔ P 31690529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 62741. -/
theorem cell1_meet : iter 28 3521170 = iter 28 31690529 := by
  decide +kernel
/-- Cell 2 at j = 1528: u = 7 + 1528*8 = 12231, B = 7045138, arrivals 126/191. -/
theorem cell2_arrivals :
    iter 126 7045138 = 1 ∧ iter 191 63406241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7045138 ↔ P 63406241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7045138 ≠ iter k 63406241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1528: u = 11 + 1528*16 = 24459, B = 14088466, arrivals 135/135. -/
theorem cell3_arrivals :
    iter 135 14088466 = 1 ∧ iter 135 126796193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14088466 ↔ P 126796193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 2144522. -/
theorem cell3_meet : iter 36 14088466 = iter 36 126796193 := by
  decide +kernel
/-- Cell 4 at j = 1528: u = 19 + 1528*32 = 48915, B = 28175122, arrivals 136/71. -/
theorem cell4_arrivals :
    iter 136 28175122 = 1 ∧ iter 71 253576097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28175122 ↔ P 253576097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28175122 ≠ iter k 253576097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1528: u = 3 + 1528*64 = 97795, B = 56330002, arrivals 232/118. -/
theorem cell5_arrivals :
    iter 232 56330002 = 1 ∧ iter 118 506970017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56330002 ↔ P 506970017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 231, value 2. -/
theorem cell5_meet : iter 231 56330002 = iter 231 506970017 := by
  decide +kernel
/-- Cell 6 at j = 1528: u = 99 + 1528*128 = 195683, B = 112713490, arrivals 130/92. -/
theorem cell6_arrivals :
    iter 130 112713490 = 1 ∧ iter 92 1014421409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112713490 ↔ P 1014421409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 129, value 2. -/
theorem cell6_meet : iter 129 112713490 = iter 129 1014421409 := by
  decide +kernel
/-- Cell 7 at j = 1528: u = 35 + 1528*256 = 391203, B = 225333010, arrivals 93/93. -/
theorem cell7_arrivals :
    iter 93 225333010 = 1 ∧ iter 93 2027997089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225333010 ↔ P 2027997089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22558745. -/
theorem cell7_meet : iter 16 225333010 = iter 16 2027997089 := by
  decide +kernel
/-- Cell 8 at j = 1528: u = 419 + 1528*512 = 782755, B = 450866962, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 450866962 = 1 ∧ iter 151 4057802657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450866962 ↔ P 4057802657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 33853205. -/
theorem cell8_meet : iter 18 450866962 = iter 18 4057802657 := by
  decide +kernel
/-- Cell 9 at j = 1528: u = 675 + 1528*1024 = 1565347, B = 901639954, arrivals 133/141. -/
theorem cell9_arrivals :
    iter 133 901639954 = 1 ∧ iter 141 8114759585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901639954 ↔ P 8114759585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 901639954 = iter 140 8114759585 := by
  decide +kernel
/-- Cell 10 at j = 1528: u = 163 + 1528*2048 = 3129507, B = 1802596114, arrivals 80/142. -/
theorem cell10_arrivals :
    iter 80 1802596114 = 1 ∧ iter 142 16223365025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1802596114 ↔ P 16223365025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 1802596114 = iter 141 16223365025 := by
  decide +kernel
/-- Cell 11 at j = 1528: u = 1187 + 1528*4096 = 6259875, B = 3605688082, arrivals 162/135. -/
theorem cell11_arrivals :
    iter 162 3605688082 = 1 ∧ iter 135 32451192737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3605688082 ↔ P 32451192737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3605688082 ≠ iter k 32451192737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1528: u = 7331 + 1528*8192 = 12524707, B = 7214231314, arrivals 201/293. -/
theorem cell12_arrivals :
    iter 201 7214231314 = 1 ∧ iter 293 64928081825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7214231314 ↔ P 64928081825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 292, value 2. -/
theorem cell12_meet : iter 292 7214231314 = iter 292 64928081825 := by
  decide +kernel
/-- Cell 13 at j = 1528: u = 3235 + 1528*16384 = 25037987, B = 14421880594, arrivals 118/183. -/
theorem cell13_arrivals :
    iter 118 14421880594 = 1 ∧ iter 183 129796925345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14421880594 ↔ P 129796925345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14421880594 ≠ iter k 129796925345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1528: u = 11427 + 1528*32768 = 50080931, B = 28846616338, arrivals 119/222. -/
theorem cell14_arrivals :
    iter 119 28846616338 = 1 ∧ iter 222 259619547041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28846616338 ↔ P 259619547041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28846616338 ≠ iter k 259619547041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1528: u = 27811 + 1528*131072 = 200305827, B = 115376156434, arrivals 121/121. -/
theorem cell16_arrivals :
    iter 121 115376156434 = 1 ∧ iter 121 1038385407905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115376156434 ↔ P 1038385407905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 12089. -/
theorem cell16_meet : iter 85 115376156434 = iter 85 1038385407905 := by
  decide +kernel
/-- Cell 17 at j = 1528: u = 224419 + 1528*262144 = 400780451, B = 230849539858, arrivals 149/149. -/
theorem cell17_arrivals :
    iter 149 230849539858 = 1 ∧ iter 149 2077645858721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230849539858 ↔ P 2077645858721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 125, value 692. -/
theorem cell17_meet : iter 125 230849539858 = iter 125 2077645858721 := by
  decide +kernel
/-- Cell 18 at j = 1528: u = 93347 + 1528*524288 = 801205411, B = 461494316818, arrivals 169/199. -/
theorem cell18_arrivals :
    iter 169 461494316818 = 1 ∧ iter 199 4153448851361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461494316818 ↔ P 4153448851361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 461494316818 = iter 198 4153448851361 := by
  decide +kernel
/-- Cell 28 at j = 1528: u = 409824419 + 1528*452984832 = 692570647715, B = 398920693083922, arrivals 155/193. -/
theorem cell28_arrivals :
    iter 155 398920693083922 = 1 ∧ iter 193 3590286237755297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398920693083922 ↔ P 3590286237755297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 192, value 2. -/
theorem cell28_meet : iter 192 398920693083922 = iter 192 3590286237755297 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1528: [0, 2, 4, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1760338 ≠ iter k 15843041 ∧
    iter k 7045138 ≠ iter k 63406241 ∧
    iter k 28175122 ≠ iter k 253576097 ∧
    iter k 3605688082 ≠ iter k 32451192737 ∧
    iter k 14421880594 ≠ iter k 129796925345 ∧
    iter k 28846616338 ≠ iter k 259619547041 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1528
