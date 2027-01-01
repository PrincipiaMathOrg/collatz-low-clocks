set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 811.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 811, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 811 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 811.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ811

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










/-- Cell 0 at j = 811: u = 0 + 811*2 = 1622, B = 934354, arrivals 158/150. -/
theorem cell0_arrivals :
    iter 158 934354 = 1 ∧ iter 150 8409185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934354 ↔ P 8409185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 934354 = iter 157 8409185 := by
  decide +kernel
/-- Cell 1 at j = 811: u = 1 + 811*4 = 3245, B = 1869202, arrivals 113/151. -/
theorem cell1_arrivals :
    iter 113 1869202 = 1 ∧ iter 151 16822817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1869202 ↔ P 16822817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 1869202 = iter 150 16822817 := by
  decide +kernel
/-- Cell 2 at j = 811: u = 7 + 811*8 = 6495, B = 3741202, arrivals 114/133. -/
theorem cell2_arrivals :
    iter 114 3741202 = 1 ∧ iter 133 33670817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3741202 ↔ P 33670817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3741202 ≠ iter k 33670817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 811: u = 11 + 811*16 = 12987, B = 7480594, arrivals 161/126. -/
theorem cell3_arrivals :
    iter 161 7480594 = 1 ∧ iter 126 67325345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7480594 ↔ P 67325345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7480594 ≠ iter k 67325345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 811: u = 19 + 811*32 = 25971, B = 14959378, arrivals 92/124. -/
theorem cell4_arrivals :
    iter 92 14959378 = 1 ∧ iter 124 134634401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14959378 ↔ P 134634401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 14959378 = iter 123 134634401 := by
  decide +kernel
/-- Cell 5 at j = 811: u = 3 + 811*64 = 51907, B = 29898514, arrivals 93/93. -/
theorem cell5_arrivals :
    iter 93 29898514 = 1 ∧ iter 93 269086625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29898514 ↔ P 269086625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 64, value 81092. -/
theorem cell5_meet : iter 64 29898514 = iter 64 269086625 := by
  decide +kernel
/-- Cell 6 at j = 811: u = 99 + 811*128 = 103907, B = 59850514, arrivals 156/72. -/
theorem cell6_arrivals :
    iter 156 59850514 = 1 ∧ iter 72 538654625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59850514 ↔ P 538654625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 59850514 = iter 155 538654625 := by
  decide +kernel
/-- Cell 7 at j = 811: u = 35 + 811*256 = 207651, B = 119607058, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 119607058 = 1 ∧ iter 138 1076463521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119607058 ↔ P 1076463521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 60619448. -/
theorem cell7_meet : iter 20 119607058 = iter 20 1076463521 := by
  decide +kernel
/-- Cell 8 at j = 811: u = 419 + 811*512 = 415651, B = 239415058, arrivals 96/269. -/
theorem cell8_arrivals :
    iter 96 239415058 = 1 ∧ iter 269 2154735521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239415058 ↔ P 2154735521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 239415058 ≠ iter k 2154735521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 811: u = 675 + 811*1024 = 831139, B = 478736146, arrivals 97/97. -/
theorem cell9_arrivals :
    iter 97 478736146 = 1 ∧ iter 97 4308625313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478736146 ↔ P 4308625313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 71165. -/
theorem cell9_meet : iter 46 478736146 = iter 46 4308625313 := by
  decide +kernel
/-- Cell 10 at j = 811: u = 163 + 811*2048 = 1661091, B = 956788498, arrivals 84/98. -/
theorem cell10_arrivals :
    iter 84 956788498 = 1 ∧ iter 98 8611096481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956788498 ↔ P 8611096481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 97, value 2. -/
theorem cell10_meet : iter 97 956788498 = iter 97 8611096481 := by
  decide +kernel
/-- Cell 11 at j = 811: u = 1187 + 811*4096 = 3323043, B = 1914072850, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 1914072850 = 1 ∧ iter 115 17226655649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1914072850 ↔ P 17226655649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 9104897. -/
theorem cell11_meet : iter 41 1914072850 = iter 41 17226655649 := by
  decide +kernel
/-- Cell 12 at j = 811: u = 7331 + 811*8192 = 6651043, B = 3831000850, arrivals 143/100. -/
theorem cell12_arrivals :
    iter 143 3831000850 = 1 ∧ iter 100 34479007649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3831000850 ↔ P 34479007649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3831000850 ≠ iter k 34479007649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 811: u = 3235 + 811*16384 = 13290659, B = 7655419666, arrivals 101/133. -/
theorem cell13_arrivals :
    iter 101 7655419666 = 1 ∧ iter 133 68898776993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7655419666 ↔ P 68898776993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 132, value 2. -/
theorem cell13_meet : iter 132 7655419666 = iter 132 68898776993 := by
  decide +kernel
/-- Cell 14 at j = 811: u = 11427 + 811*32768 = 26586275, B = 15313694482, arrivals 118/134. -/
theorem cell14_arrivals :
    iter 118 15313694482 = 1 ∧ iter 134 137823250337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15313694482 ↔ P 137823250337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 2. -/
theorem cell14_meet : iter 133 15313694482 = iter 133 137823250337 := by
  decide +kernel
/-- Cell 16 at j = 811: u = 27811 + 811*131072 = 106327203, B = 61244469010, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 61244469010 = 1 ∧ iter 136 551200221089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61244469010 ↔ P 551200221089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 19182143. -/
theorem cell16_meet : iter 37 61244469010 = iter 37 551200221089 := by
  decide +kernel
/-- Cell 17 at j = 811: u = 224419 + 811*262144 = 212823203, B = 122586165010, arrivals 167/178. -/
theorem cell17_arrivals :
    iter 167 122586165010 = 1 ∧ iter 178 1103275485089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122586165010 ↔ P 1103275485089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 122586165010 ≠ iter k 1103275485089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 811: u = 93347 + 811*524288 = 425290915, B = 244967567122, arrivals 190/195. -/
theorem cell18_arrivals :
    iter 190 244967567122 = 1 ∧ iter 195 2204708104097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244967567122 ↔ P 2204708104097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 244967567122 ≠ iter k 2204708104097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 811: u = 409824419 + 811*452984832 = 367780523171, B = 211841581346578, arrivals 284/111. -/
theorem cell28_arrivals :
    iter 284 211841581346578 = 1 ∧ iter 111 1906574232119201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211841581346578 ↔ P 1906574232119201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 211841581346578 ≠ iter k 1906574232119201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 811: [2, 3, 8, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3741202 ≠ iter k 33670817 ∧
    iter k 7480594 ≠ iter k 67325345 ∧
    iter k 239415058 ≠ iter k 2154735521 ∧
    iter k 3831000850 ≠ iter k 34479007649 ∧
    iter k 122586165010 ≠ iter k 1103275485089 ∧
    iter k 244967567122 ≠ iter k 2204708104097 ∧
    iter k 211841581346578 ≠ iter k 1906574232119201 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ811
