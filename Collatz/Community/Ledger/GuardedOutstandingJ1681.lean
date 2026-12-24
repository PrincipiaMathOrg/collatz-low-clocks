set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1681.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1681, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1681 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1681.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1681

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










/-- Cell 0 at j = 1681: u = 0 + 1681*2 = 3362, B = 1936594, arrivals 148/121. -/
theorem cell0_arrivals :
    iter 148 1936594 = 1 ∧ iter 121 17429345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1936594 ↔ P 17429345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1936594 ≠ iter k 17429345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1681: u = 1 + 1681*4 = 6725, B = 3873682, arrivals 114/179. -/
theorem cell1_arrivals :
    iter 114 3873682 = 1 ∧ iter 179 34863137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3873682 ↔ P 34863137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3873682 ≠ iter k 34863137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1681: u = 7 + 1681*8 = 13455, B = 7750162, arrivals 77/77. -/
theorem cell2_arrivals :
    iter 77 7750162 = 1 ∧ iter 77 69751457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7750162 ↔ P 69751457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 56, value 821. -/
theorem cell2_meet : iter 56 7750162 = iter 56 69751457 := by
  decide +kernel
/-- Cell 3 at j = 1681: u = 11 + 1681*16 = 26907, B = 15498514, arrivals 143/181. -/
theorem cell3_arrivals :
    iter 143 15498514 = 1 ∧ iter 181 139486625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15498514 ↔ P 139486625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 15498514 = iter 180 139486625 := by
  decide +kernel
/-- Cell 4 at j = 1681: u = 19 + 1681*32 = 53811, B = 30995218, arrivals 117/201. -/
theorem cell4_arrivals :
    iter 117 30995218 = 1 ∧ iter 201 278956961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30995218 ↔ P 278956961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 200, value 2. -/
theorem cell4_meet : iter 200 30995218 = iter 200 278956961 := by
  decide +kernel
/-- Cell 5 at j = 1681: u = 3 + 1681*64 = 107587, B = 61970194, arrivals 126/126. -/
theorem cell5_arrivals :
    iter 126 61970194 = 1 ∧ iter 126 557731745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61970194 ↔ P 557731745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 12577322. -/
theorem cell5_meet : iter 34 61970194 = iter 34 557731745 := by
  decide +kernel
/-- Cell 6 at j = 1681: u = 99 + 1681*128 = 215267, B = 123993874, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 123993874 = 1 ∧ iter 127 1115944865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123993874 ↔ P 1115944865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 10473797. -/
theorem cell6_meet : iter 21 123993874 = iter 21 1115944865 := by
  decide +kernel
/-- Cell 7 at j = 1681: u = 35 + 1681*256 = 430371, B = 247893778, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 247893778 = 1 ∧ iter 74 2231044001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247893778 ↔ P 2231044001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 37226054. -/
theorem cell7_meet : iter 17 247893778 = iter 17 2231044001 := by
  decide +kernel
/-- Cell 8 at j = 1681: u = 419 + 1681*512 = 861091, B = 495988498, arrivals 129/121. -/
theorem cell8_arrivals :
    iter 129 495988498 = 1 ∧ iter 121 4463896481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495988498 ↔ P 4463896481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 2. -/
theorem cell8_meet : iter 128 495988498 = iter 128 4463896481 := by
  decide +kernel
/-- Cell 9 at j = 1681: u = 675 + 1681*1024 = 1722019, B = 991883026, arrivals 233/60. -/
theorem cell9_arrivals :
    iter 233 991883026 = 1 ∧ iter 60 8926947233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991883026 ↔ P 8926947233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 991883026 ≠ iter k 8926947233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1681: u = 163 + 1681*2048 = 3442851, B = 1983082258, arrivals 131/150. -/
theorem cell10_arrivals :
    iter 131 1983082258 = 1 ∧ iter 150 17847740321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1983082258 ↔ P 17847740321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1983082258 ≠ iter k 17847740321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1681: u = 1187 + 1681*4096 = 6886563, B = 3966660370, arrivals 197/197. -/
theorem cell11_arrivals :
    iter 197 3966660370 = 1 ∧ iter 197 35699943329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3966660370 ↔ P 35699943329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 70677749. -/
theorem cell11_meet : iter 28 3966660370 = iter 28 35699943329 := by
  decide +kernel
/-- Cell 12 at j = 1681: u = 7331 + 1681*8192 = 13778083, B = 7936175890, arrivals 152/133. -/
theorem cell12_arrivals :
    iter 152 7936175890 = 1 ∧ iter 133 71425583009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7936175890 ↔ P 71425583009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7936175890 ≠ iter k 71425583009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1681: u = 3235 + 1681*16384 = 27544739, B = 15865769746, arrivals 99/218. -/
theorem cell13_arrivals :
    iter 99 15865769746 = 1 ∧ iter 218 142791927713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15865769746 ↔ P 142791927713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15865769746 ≠ iter k 142791927713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1681: u = 11427 + 1681*32768 = 55094435, B = 31734394642, arrivals 173/154. -/
theorem cell14_arrivals :
    iter 173 31734394642 = 1 ∧ iter 154 285609551777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31734394642 ↔ P 285609551777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31734394642 ≠ iter k 285609551777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1681: u = 27811 + 1681*131072 = 220359843, B = 126927269650, arrivals 164/221. -/
theorem cell16_arrivals :
    iter 164 126927269650 = 1 ∧ iter 221 1142345426849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126927269650 ↔ P 1142345426849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 126927269650 ≠ iter k 1142345426849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1681: u = 224419 + 1681*262144 = 440888483, B = 253951766290, arrivals 157/279. -/
theorem cell17_arrivals :
    iter 157 253951766290 = 1 ∧ iter 279 2285565896609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253951766290 ↔ P 2285565896609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 278, value 2. -/
theorem cell17_meet : iter 278 253951766290 = iter 278 2285565896609 := by
  decide +kernel
/-- Cell 18 at j = 1681: u = 93347 + 1681*524288 = 881421475, B = 507698769682, arrivals 104/104. -/
theorem cell18_arrivals :
    iter 104 507698769682 = 1 ∧ iter 104 4569288927137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507698769682 ↔ P 4569288927137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 12578285. -/
theorem cell18_meet : iter 47 507698769682 = iter 47 4569288927137 := by
  decide +kernel
/-- Cell 28 at j = 1681: u = 409824419 + 1681*452984832 = 761877327011, B = 438841340358418, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 438841340358418 = 1 ∧ iter 220 3949572063225761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438841340358418 ↔ P 3949572063225761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 51542922143. -/
theorem cell28_meet : iter 40 438841340358418 = iter 40 3949572063225761 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1681: [0, 1, 9, 10, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1936594 ≠ iter k 17429345 ∧
    iter k 3873682 ≠ iter k 34863137 ∧
    iter k 991883026 ≠ iter k 8926947233 ∧
    iter k 1983082258 ≠ iter k 17847740321 ∧
    iter k 7936175890 ≠ iter k 71425583009 ∧
    iter k 15865769746 ≠ iter k 142791927713 ∧
    iter k 31734394642 ≠ iter k 285609551777 ∧
    iter k 126927269650 ≠ iter k 1142345426849 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1681
