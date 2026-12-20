set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 456.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 456, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 456 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 456.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ456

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










/-- Cell 0 at j = 456: u = 0 + 456*2 = 912, B = 525394, arrivals 62/89. -/
theorem cell0_arrivals :
    iter 62 525394 = 1 ∧ iter 89 4728545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525394 ↔ P 4728545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 525394 ≠ iter k 4728545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 456: u = 1 + 456*4 = 1825, B = 1051282, arrivals 109/90. -/
theorem cell1_arrivals :
    iter 109 1051282 = 1 ∧ iter 90 9461537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051282 ↔ P 9461537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1051282 ≠ iter k 9461537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 456: u = 7 + 456*8 = 3655, B = 2105362, arrivals 129/156. -/
theorem cell2_arrivals :
    iter 129 2105362 = 1 ∧ iter 156 18948257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2105362 ↔ P 18948257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2105362 ≠ iter k 18948257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 456: u = 11 + 456*16 = 7307, B = 4208914, arrivals 119/149. -/
theorem cell3_arrivals :
    iter 119 4208914 = 1 ∧ iter 149 37880225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4208914 ↔ P 37880225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 4208914 = iter 148 37880225 := by
  decide +kernel
/-- Cell 4 at j = 456: u = 19 + 456*32 = 14611, B = 8416018, arrivals 112/123. -/
theorem cell4_arrivals :
    iter 112 8416018 = 1 ∧ iter 123 75744161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8416018 ↔ P 75744161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8416018 ≠ iter k 75744161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 456: u = 3 + 456*64 = 29187, B = 16811794, arrivals 67/67. -/
theorem cell5_arrivals :
    iter 67 16811794 = 1 ∧ iter 67 151306145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16811794 ↔ P 151306145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 1597610. -/
theorem cell5_meet : iter 24 16811794 = iter 24 151306145 := by
  decide +kernel
/-- Cell 6 at j = 456: u = 99 + 456*128 = 58467, B = 33677074, arrivals 106/114. -/
theorem cell6_arrivals :
    iter 106 33677074 = 1 ∧ iter 114 303093665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33677074 ↔ P 303093665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 33677074 = iter 113 303093665 := by
  decide +kernel
/-- Cell 7 at j = 456: u = 35 + 456*256 = 116771, B = 67260178, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 67260178 = 1 ∧ iter 77 605341601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67260178 ↔ P 605341601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6733613. -/
theorem cell7_meet : iter 16 67260178 = iter 16 605341601 := by
  decide +kernel
/-- Cell 8 at j = 456: u = 419 + 456*512 = 233891, B = 134721298, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 134721298 = 1 ∧ iter 92 1212491681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134721298 ↔ P 1212491681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 10115507. -/
theorem cell8_meet : iter 18 134721298 = iter 18 1212491681 := by
  decide +kernel
/-- Cell 9 at j = 456: u = 675 + 456*1024 = 467619, B = 269348626, arrivals 93/136. -/
theorem cell9_arrivals :
    iter 93 269348626 = 1 ∧ iter 136 2424137633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269348626 ↔ P 2424137633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 269348626 ≠ iter k 2424137633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 456: u = 163 + 456*2048 = 934051, B = 538013458, arrivals 156/175. -/
theorem cell10_arrivals :
    iter 156 538013458 = 1 ∧ iter 175 4842121121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538013458 ↔ P 4842121121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 538013458 ≠ iter k 4842121121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 456: u = 1187 + 456*4096 = 1868963, B = 1076522770, arrivals 138/184. -/
theorem cell11_arrivals :
    iter 138 1076522770 = 1 ∧ iter 184 9688704929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076522770 ↔ P 9688704929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 1076522770 = iter 183 9688704929 := by
  decide +kernel
/-- Cell 12 at j = 456: u = 7331 + 456*8192 = 3742883, B = 2155900690, arrivals 112/166. -/
theorem cell12_arrivals :
    iter 112 2155900690 = 1 ∧ iter 166 19403106209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2155900690 ↔ P 19403106209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 2155900690 = iter 165 19403106209 := by
  decide +kernel
/-- Cell 13 at j = 456: u = 3235 + 456*16384 = 7474339, B = 4305219346, arrivals 129/178. -/
theorem cell13_arrivals :
    iter 129 4305219346 = 1 ∧ iter 178 38746974113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4305219346 ↔ P 38746974113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4305219346 ≠ iter k 38746974113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 456: u = 11427 + 456*32768 = 14953635, B = 8613293842, arrivals 114/98. -/
theorem cell14_arrivals :
    iter 114 8613293842 = 1 ∧ iter 98 77519644577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8613293842 ↔ P 77519644577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 113, value 2. -/
theorem cell14_meet : iter 113 8613293842 = iter 113 77519644577 := by
  decide +kernel
/-- Cell 16 at j = 456: u = 27811 + 456*131072 = 59796643, B = 34442866450, arrivals 116/181. -/
theorem cell16_arrivals :
    iter 116 34442866450 = 1 ∧ iter 181 309985798049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34442866450 ↔ P 309985798049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 34442866450 ≠ iter k 309985798049 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 456: u = 224419 + 456*262144 = 119762083, B = 68982959890, arrivals 152/171. -/
theorem cell17_arrivals :
    iter 152 68982959890 = 1 ∧ iter 171 620846639009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68982959890 ↔ P 620846639009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 68982959890 ≠ iter k 620846639009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 456: u = 93347 + 456*524288 = 239168675, B = 137761156882, arrivals 118/126. -/
theorem cell18_arrivals :
    iter 118 137761156882 = 1 ∧ iter 126 1239850411937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137761156882 ↔ P 1239850411937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 2. -/
theorem cell18_meet : iter 125 137761156882 = iter 125 1239850411937 := by
  decide +kernel
/-- Cell 28 at j = 456: u = 409824419 + 456*452984832 = 206970907811, B = 119215242899218, arrivals 223/223. -/
theorem cell28_arrivals :
    iter 223 119215242899218 = 1 ∧ iter 223 1072937186092961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119215242899218 ↔ P 1072937186092961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 37338943367. -/
theorem cell28_meet : iter 37 119215242899218 = iter 37 1072937186092961 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 456: [0, 1, 2, 4, 9, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 525394 ≠ iter k 4728545 ∧
    iter k 1051282 ≠ iter k 9461537 ∧
    iter k 2105362 ≠ iter k 18948257 ∧
    iter k 8416018 ≠ iter k 75744161 ∧
    iter k 269348626 ≠ iter k 2424137633 ∧
    iter k 538013458 ≠ iter k 4842121121 ∧
    iter k 4305219346 ≠ iter k 38746974113 ∧
    iter k 34442866450 ≠ iter k 309985798049 ∧
    iter k 68982959890 ≠ iter k 620846639009 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ456
