set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 142.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 142, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 142 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 142.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ142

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










/-- Cell 0 at j = 142: u = 0 + 142*2 = 284, B = 163666, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 163666 = 1 ∧ iter 81 1472993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163666 ↔ P 1472993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 20738. -/
theorem cell0_meet : iter 22 163666 = iter 22 1472993 := by
  decide +kernel
/-- Cell 1 at j = 142: u = 1 + 142*4 = 569, B = 327826, arrivals 74/120. -/
theorem cell1_arrivals :
    iter 74 327826 = 1 ∧ iter 120 2950433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327826 ↔ P 2950433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 327826 = iter 119 2950433 := by
  decide +kernel
/-- Cell 2 at j = 142: u = 7 + 142*8 = 1143, B = 658450, arrivals 113/121. -/
theorem cell2_arrivals :
    iter 113 658450 = 1 ∧ iter 121 5926049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658450 ↔ P 5926049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 658450 = iter 120 5926049 := by
  decide +kernel
/-- Cell 3 at j = 142: u = 11 + 142*16 = 2283, B = 1315090, arrivals 122/114. -/
theorem cell3_arrivals :
    iter 122 1315090 = 1 ∧ iter 114 11835809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1315090 ↔ P 11835809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 1315090 = iter 121 11835809 := by
  decide +kernel
/-- Cell 4 at j = 142: u = 19 + 142*32 = 4563, B = 2628370, arrivals 142/99. -/
theorem cell4_arrivals :
    iter 142 2628370 = 1 ∧ iter 99 23655329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2628370 ↔ P 23655329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2628370 ≠ iter k 23655329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 142: u = 3 + 142*64 = 9091, B = 5236498, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 5236498 = 1 ∧ iter 124 47128481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5236498 ↔ P 47128481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 47, value 31529. -/
theorem cell5_meet : iter 47 5236498 = iter 47 47128481 := by
  decide +kernel
/-- Cell 6 at j = 142: u = 99 + 142*128 = 18275, B = 10526482, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 10526482 = 1 ∧ iter 117 94738337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10526482 ↔ P 94738337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 88, value 911. -/
theorem cell6_meet : iter 88 10526482 = iter 88 94738337 := by
  decide +kernel
/-- Cell 7 at j = 142: u = 35 + 142*256 = 36387, B = 20958994, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 20958994 = 1 ∧ iter 88 188630945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20958994 ↔ P 188630945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 442604. -/
theorem cell7_meet : iter 23 20958994 = iter 23 188630945 := by
  decide +kernel
/-- Cell 8 at j = 142: u = 419 + 142*512 = 73123, B = 42118930, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 42118930 = 1 ∧ iter 89 379070369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42118930 ↔ P 379070369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 4743731. -/
theorem cell8_meet : iter 19 42118930 = iter 19 379070369 := by
  decide +kernel
/-- Cell 9 at j = 142: u = 675 + 142*1024 = 146083, B = 84143890, arrivals 147/104. -/
theorem cell9_arrivals :
    iter 147 84143890 = 1 ∧ iter 104 757295009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84143890 ↔ P 757295009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 84143890 ≠ iter k 757295009 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 142: u = 163 + 142*2048 = 290979, B = 167603986, arrivals 91/140. -/
theorem cell10_arrivals :
    iter 91 167603986 = 1 ∧ iter 140 1508435873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167603986 ↔ P 1508435873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 167603986 ≠ iter k 1508435873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 142: u = 1187 + 142*4096 = 582819, B = 335703826, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 335703826 = 1 ∧ iter 176 3021334433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335703826 ↔ P 3021334433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 1347374. -/
theorem cell11_meet : iter 46 335703826 = iter 46 3021334433 := by
  decide +kernel
/-- Cell 12 at j = 142: u = 7331 + 142*8192 = 1170595, B = 674262802, arrivals 123/107. -/
theorem cell12_arrivals :
    iter 123 674262802 = 1 ∧ iter 107 6068365217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674262802 ↔ P 6068365217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 674262802 = iter 122 6068365217 := by
  decide +kernel
/-- Cell 13 at j = 142: u = 3235 + 142*16384 = 2329763, B = 1341943570, arrivals 197/94. -/
theorem cell13_arrivals :
    iter 197 1341943570 = 1 ∧ iter 94 12077492129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1341943570 ↔ P 12077492129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1341943570 ≠ iter k 12077492129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 142: u = 11427 + 142*32768 = 4664483, B = 2686742290, arrivals 109/144. -/
theorem cell14_arrivals :
    iter 109 2686742290 = 1 ∧ iter 144 24180680609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2686742290 ↔ P 24180680609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2686742290 ≠ iter k 24180680609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 142: u = 27811 + 142*131072 = 18640035, B = 10736660242, arrivals 116/127. -/
theorem cell16_arrivals :
    iter 116 10736660242 = 1 ∧ iter 127 96629942177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10736660242 ↔ P 96629942177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 10736660242 ≠ iter k 96629942177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 142: u = 224419 + 142*262144 = 37448867, B = 21570547474, arrivals 109/128. -/
theorem cell17_arrivals :
    iter 109 21570547474 = 1 ∧ iter 128 194134927265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21570547474 ↔ P 194134927265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 21570547474 ≠ iter k 194134927265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 142: u = 93347 + 142*524288 = 74542243, B = 42936332050, arrivals 156/83. -/
theorem cell18_arrivals :
    iter 156 42936332050 = 1 ∧ iter 83 386426988449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42936332050 ↔ P 386426988449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 42936332050 ≠ iter k 386426988449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 142: u = 409824419 + 142*452984832 = 64733670563, B = 37286594244370, arrivals 218/302. -/
theorem cell28_arrivals :
    iter 218 37286594244370 = 1 ∧ iter 302 335579348199329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37286594244370 ↔ P 335579348199329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 301, value 2. -/
theorem cell28_meet : iter 301 37286594244370 = iter 301 335579348199329 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 142: [4, 9, 10, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2628370 ≠ iter k 23655329 ∧
    iter k 84143890 ≠ iter k 757295009 ∧
    iter k 167603986 ≠ iter k 1508435873 ∧
    iter k 1341943570 ≠ iter k 12077492129 ∧
    iter k 2686742290 ≠ iter k 24180680609 ∧
    iter k 10736660242 ≠ iter k 96629942177 ∧
    iter k 21570547474 ≠ iter k 194134927265 ∧
    iter k 42936332050 ≠ iter k 386426988449 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ142
