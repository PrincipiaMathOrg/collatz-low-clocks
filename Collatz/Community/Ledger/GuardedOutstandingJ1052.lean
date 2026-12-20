set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1052.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1052, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1052 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1052.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1052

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










/-- Cell 0 at j = 1052: u = 0 + 1052*2 = 2104, B = 1211986, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 1211986 = 1 ∧ iter 79 10907873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211986 ↔ P 10907873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 11531. -/
theorem cell0_meet : iter 40 1211986 = iter 40 10907873 := by
  decide +kernel
/-- Cell 1 at j = 1052: u = 1 + 1052*4 = 4209, B = 2424466, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 2424466 = 1 ∧ iter 107 21820193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2424466 ↔ P 21820193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 20. -/
theorem cell1_meet : iter 101 2424466 = iter 101 21820193 := by
  decide +kernel
/-- Cell 2 at j = 1052: u = 7 + 1052*8 = 8423, B = 4851730, arrivals 135/192. -/
theorem cell2_arrivals :
    iter 135 4851730 = 1 ∧ iter 192 43665569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4851730 ↔ P 43665569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4851730 ≠ iter k 43665569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1052: u = 11 + 1052*16 = 16843, B = 9701650, arrivals 117/136. -/
theorem cell3_arrivals :
    iter 117 9701650 = 1 ∧ iter 136 87314849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9701650 ↔ P 87314849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9701650 ≠ iter k 87314849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1052: u = 19 + 1052*32 = 33683, B = 19401490, arrivals 83/83. -/
theorem cell4_arrivals :
    iter 83 19401490 = 1 ∧ iter 83 174613409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19401490 ↔ P 174613409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 578. -/
theorem cell4_meet : iter 61 19401490 = iter 61 174613409 := by
  decide +kernel
/-- Cell 5 at j = 1052: u = 3 + 1052*64 = 67331, B = 38782738, arrivals 138/84. -/
theorem cell5_arrivals :
    iter 138 38782738 = 1 ∧ iter 84 349044641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38782738 ↔ P 349044641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 38782738 = iter 137 349044641 := by
  decide +kernel
/-- Cell 6 at j = 1052: u = 99 + 1052*128 = 134755, B = 77618962, arrivals 85/120. -/
theorem cell6_arrivals :
    iter 85 77618962 = 1 ∧ iter 120 698570657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77618962 ↔ P 698570657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 77618962 ≠ iter k 698570657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1052: u = 35 + 1052*256 = 269347, B = 155143954, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 155143954 = 1 ∧ iter 83 1396295585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155143954 ↔ P 1396295585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15531914. -/
theorem cell7_meet : iter 16 155143954 = iter 16 1396295585 := by
  decide +kernel
/-- Cell 8 at j = 1052: u = 419 + 1052*512 = 539043, B = 310488850, arrivals 87/206. -/
theorem cell8_arrivals :
    iter 87 310488850 = 1 ∧ iter 206 2794399649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310488850 ↔ P 2794399649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 310488850 ≠ iter k 2794399649 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1052: u = 675 + 1052*1024 = 1077923, B = 620883730, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 620883730 = 1 ∧ iter 142 5587953569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620883730 ↔ P 5587953569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 7375250. -/
theorem cell9_meet : iter 27 620883730 = iter 27 5587953569 := by
  decide +kernel
/-- Cell 10 at j = 1052: u = 163 + 1052*2048 = 2154659, B = 1241083666, arrivals 143/135. -/
theorem cell10_arrivals :
    iter 143 1241083666 = 1 ∧ iter 135 11169752993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241083666 ↔ P 11169752993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 1241083666 = iter 142 11169752993 := by
  decide +kernel
/-- Cell 11 at j = 1052: u = 1187 + 1052*4096 = 4310179, B = 2482663186, arrivals 117/125. -/
theorem cell11_arrivals :
    iter 117 2482663186 = 1 ∧ iter 125 22343968673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2482663186 ↔ P 22343968673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 2. -/
theorem cell11_meet : iter 124 2482663186 = iter 124 22343968673 := by
  decide +kernel
/-- Cell 12 at j = 1052: u = 7331 + 1052*8192 = 8625315, B = 4968181522, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 4968181522 = 1 ∧ iter 164 44713633697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4968181522 ↔ P 44713633697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 88, value 587. -/
theorem cell12_meet : iter 88 4968181522 = iter 88 44713633697 := by
  decide +kernel
/-- Cell 13 at j = 1052: u = 3235 + 1052*16384 = 17239203, B = 9929781010, arrivals 92/119. -/
theorem cell13_arrivals :
    iter 92 9929781010 = 1 ∧ iter 119 89368029089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9929781010 ↔ P 89368029089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9929781010 ≠ iter k 89368029089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1052: u = 11427 + 1052*32768 = 34483363, B = 19862417170, arrivals 128/120. -/
theorem cell14_arrivals :
    iter 128 19862417170 = 1 ∧ iter 120 178761754529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19862417170 ↔ P 178761754529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 2. -/
theorem cell14_meet : iter 127 19862417170 = iter 127 178761754529 := by
  decide +kernel
/-- Cell 16 at j = 1052: u = 27811 + 1052*131072 = 137915555, B = 79439359762, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 79439359762 = 1 ∧ iter 160 714954237857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79439359762 ↔ P 714954237857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 132698099. -/
theorem cell16_meet : iter 33 79439359762 = iter 33 714954237857 := by
  decide +kernel
/-- Cell 17 at j = 1052: u = 224419 + 1052*262144 = 275999907, B = 158975946514, arrivals 169/207. -/
theorem cell17_arrivals :
    iter 169 158975946514 = 1 ∧ iter 207 1430783518625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158975946514 ↔ P 1430783518625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 158975946514 = iter 206 1430783518625 := by
  decide +kernel
/-- Cell 18 at j = 1052: u = 93347 + 1052*524288 = 551644323, B = 317747130130, arrivals 208/208. -/
theorem cell18_arrivals :
    iter 208 317747130130 = 1 ∧ iter 208 2859724171169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317747130130 ↔ P 2859724171169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 179948. -/
theorem cell18_meet : iter 100 317747130130 = iter 100 2859724171169 := by
  decide +kernel
/-- Cell 28 at j = 1052: u = 409824419 + 1052*452984832 = 476949867683, B = 274723123785490, arrivals 251/175. -/
theorem cell28_arrivals :
    iter 251 274723123785490 = 1 ∧ iter 175 2472508114069409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274723123785490 ↔ P 2472508114069409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 274723123785490 = iter 250 2472508114069409 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1052: [2, 3, 6, 8, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4851730 ≠ iter k 43665569 ∧
    iter k 9701650 ≠ iter k 87314849 ∧
    iter k 77618962 ≠ iter k 698570657 ∧
    iter k 310488850 ≠ iter k 2794399649 ∧
    iter k 9929781010 ≠ iter k 89368029089 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1052
