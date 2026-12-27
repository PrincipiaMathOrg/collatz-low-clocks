set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1086.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1086, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1086 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1086.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1086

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










/-- Cell 0 at j = 1086: u = 0 + 1086*2 = 2172, B = 1251154, arrivals 76/76. -/
theorem cell0_arrivals :
    iter 76 1251154 = 1 ∧ iter 76 11260385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251154 ↔ P 11260385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 11. -/
theorem cell0_meet : iter 66 1251154 = iter 66 11260385 := by
  decide +kernel
/-- Cell 1 at j = 1086: u = 1 + 1086*4 = 4345, B = 2502802, arrivals 123/77. -/
theorem cell1_arrivals :
    iter 123 2502802 = 1 ∧ iter 77 22525217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2502802 ↔ P 22525217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 2502802 = iter 122 22525217 := by
  decide +kernel
/-- Cell 2 at j = 1086: u = 7 + 1086*8 = 8695, B = 5008402, arrivals 124/219. -/
theorem cell2_arrivals :
    iter 124 5008402 = 1 ∧ iter 219 45075617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5008402 ↔ P 45075617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5008402 ≠ iter k 45075617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1086: u = 11 + 1086*16 = 17387, B = 10014994, arrivals 109/136. -/
theorem cell3_arrivals :
    iter 109 10014994 = 1 ∧ iter 136 90134945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10014994 ↔ P 90134945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10014994 ≠ iter k 90134945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1086: u = 19 + 1086*32 = 34771, B = 20028178, arrivals 64/118. -/
theorem cell4_arrivals :
    iter 64 20028178 = 1 ∧ iter 118 180253601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20028178 ↔ P 180253601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 20028178 = iter 117 180253601 := by
  decide +kernel
/-- Cell 5 at j = 1086: u = 3 + 1086*64 = 69507, B = 40036114, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 40036114 = 1 ∧ iter 127 360325025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40036114 ↔ P 360325025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 2140085. -/
theorem cell5_meet : iter 28 40036114 = iter 28 360325025 := by
  decide +kernel
/-- Cell 6 at j = 1086: u = 99 + 1086*128 = 139107, B = 80125714, arrivals 112/128. -/
theorem cell6_arrivals :
    iter 112 80125714 = 1 ∧ iter 128 721131425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80125714 ↔ P 721131425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 80125714 = iter 127 721131425 := by
  decide +kernel
/-- Cell 7 at j = 1086: u = 35 + 1086*256 = 278051, B = 160157458, arrivals 113/83. -/
theorem cell7_arrivals :
    iter 113 160157458 = 1 ∧ iter 83 1441417121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160157458 ↔ P 1441417121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 112, value 2. -/
theorem cell7_meet : iter 112 160157458 = iter 112 1441417121 := by
  decide +kernel
/-- Cell 8 at j = 1086: u = 419 + 1086*512 = 556451, B = 320515858, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 320515858 = 1 ∧ iter 84 2884642721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320515858 ↔ P 2884642721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 36098750. -/
theorem cell8_meet : iter 19 320515858 = iter 19 2884642721 := by
  decide +kernel
/-- Cell 9 at j = 1086: u = 675 + 1086*1024 = 1112739, B = 640937746, arrivals 115/134. -/
theorem cell9_arrivals :
    iter 115 640937746 = 1 ∧ iter 134 5768439713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640937746 ↔ P 5768439713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 640937746 ≠ iter k 5768439713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1086: u = 163 + 1086*2048 = 2224291, B = 1281191698, arrivals 86/216. -/
theorem cell10_arrivals :
    iter 86 1281191698 = 1 ∧ iter 216 11530725281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1281191698 ↔ P 11530725281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 1281191698 = iter 215 11530725281 := by
  decide +kernel
/-- Cell 11 at j = 1086: u = 1187 + 1086*4096 = 4449443, B = 2562879250, arrivals 228/228. -/
theorem cell11_arrivals :
    iter 228 2562879250 = 1 ∧ iter 228 23065913249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2562879250 ↔ P 23065913249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 11416313. -/
theorem cell11_meet : iter 30 2562879250 = iter 30 23065913249 := by
  decide +kernel
/-- Cell 12 at j = 1086: u = 7331 + 1086*8192 = 8903843, B = 5128613650, arrivals 191/102. -/
theorem cell12_arrivals :
    iter 191 5128613650 = 1 ∧ iter 102 46157522849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5128613650 ↔ P 46157522849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5128613650 ≠ iter k 46157522849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1086: u = 3235 + 1086*16384 = 17796259, B = 10250645266, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 10250645266 = 1 ∧ iter 135 92255807393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10250645266 ↔ P 92255807393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 97, value 1721. -/
theorem cell13_meet : iter 97 10250645266 = iter 97 92255807393 := by
  decide +kernel
/-- Cell 14 at j = 1086: u = 11427 + 1086*32768 = 35597475, B = 20504145682, arrivals 120/120. -/
theorem cell14_arrivals :
    iter 120 20504145682 = 1 ∧ iter 120 184537311137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20504145682 ↔ P 184537311137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 911. -/
theorem cell14_meet : iter 91 20504145682 = iter 91 184537311137 := by
  decide +kernel
/-- Cell 16 at j = 1086: u = 27811 + 1086*131072 = 142372003, B = 82006273810, arrivals 176/195. -/
theorem cell16_arrivals :
    iter 176 82006273810 = 1 ∧ iter 195 738056464289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82006273810 ↔ P 738056464289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 82006273810 ≠ iter k 738056464289 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1086: u = 224419 + 1086*262144 = 284912803, B = 164109774610, arrivals 107/139. -/
theorem cell17_arrivals :
    iter 107 164109774610 = 1 ∧ iter 139 1476987971489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164109774610 ↔ P 1476987971489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 164109774610 = iter 138 1476987971489 := by
  decide +kernel
/-- Cell 18 at j = 1086: u = 93347 + 1086*524288 = 569470115, B = 328014786322, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 328014786322 = 1 ∧ iter 205 2952133076897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328014786322 ↔ P 2952133076897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 39051713. -/
theorem cell18_meet : iter 59 328014786322 = iter 59 2952133076897 := by
  decide +kernel
/-- Cell 28 at j = 1086: u = 409824419 + 1086*452984832 = 492351351971, B = 283594378735378, arrivals 113/164. -/
theorem cell28_arrivals :
    iter 113 283594378735378 = 1 ∧ iter 164 2552349408618401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283594378735378 ↔ P 2552349408618401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 283594378735378 ≠ iter k 2552349408618401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1086: [2, 3, 9, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5008402 ≠ iter k 45075617 ∧
    iter k 10014994 ≠ iter k 90134945 ∧
    iter k 640937746 ≠ iter k 5768439713 ∧
    iter k 5128613650 ≠ iter k 46157522849 ∧
    iter k 82006273810 ≠ iter k 738056464289 ∧
    iter k 283594378735378 ≠ iter k 2552349408618401 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1086
