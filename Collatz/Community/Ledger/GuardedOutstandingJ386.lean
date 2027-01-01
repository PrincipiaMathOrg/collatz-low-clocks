set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 386.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 386, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 386 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 386.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ386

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










/-- Cell 0 at j = 386: u = 0 + 386*2 = 772, B = 444754, arrivals 168/68. -/
theorem cell0_arrivals :
    iter 168 444754 = 1 ∧ iter 68 4002785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444754 ↔ P 4002785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 444754 = iter 167 4002785 := by
  decide +kernel
/-- Cell 1 at j = 386: u = 1 + 386*4 = 1545, B = 890002, arrivals 123/80. -/
theorem cell1_arrivals :
    iter 123 890002 = 1 ∧ iter 80 8010017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890002 ↔ P 8010017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 890002 ≠ iter k 8010017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 386: u = 7 + 386*8 = 3095, B = 1782802, arrivals 67/113. -/
theorem cell2_arrivals :
    iter 67 1782802 = 1 ∧ iter 113 16045217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1782802 ↔ P 16045217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 1782802 = iter 112 16045217 := by
  decide +kernel
/-- Cell 3 at j = 386: u = 11 + 386*16 = 6187, B = 3563794, arrivals 98/171. -/
theorem cell3_arrivals :
    iter 98 3563794 = 1 ∧ iter 171 32074145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3563794 ↔ P 32074145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3563794 ≠ iter k 32074145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 386: u = 19 + 386*32 = 12371, B = 7125778, arrivals 50/191. -/
theorem cell4_arrivals :
    iter 50 7125778 = 1 ∧ iter 191 64132001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7125778 ↔ P 64132001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7125778 ≠ iter k 64132001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 386: u = 3 + 386*64 = 24707, B = 14231314, arrivals 70/211. -/
theorem cell5_arrivals :
    iter 70 14231314 = 1 ∧ iter 211 128081825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14231314 ↔ P 128081825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14231314 ≠ iter k 128081825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 386: u = 99 + 386*128 = 49507, B = 28516114, arrivals 193/85. -/
theorem cell6_arrivals :
    iter 193 28516114 = 1 ∧ iter 85 256645025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28516114 ↔ P 256645025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 28516114 = iter 192 256645025 := by
  decide +kernel
/-- Cell 7 at j = 386: u = 35 + 386*256 = 98851, B = 56938258, arrivals 75/102. -/
theorem cell7_arrivals :
    iter 75 56938258 = 1 ∧ iter 102 512444321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56938258 ↔ P 512444321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 56938258 ≠ iter k 512444321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 386: u = 419 + 386*512 = 198051, B = 114077458, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 114077458 = 1 ∧ iter 87 1026697121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114077458 ↔ P 1026697121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 80, value 128. -/
theorem cell8_meet : iter 80 114077458 = iter 80 1026697121 := by
  decide +kernel
/-- Cell 9 at j = 386: u = 675 + 386*1024 = 395939, B = 228060946, arrivals 177/158. -/
theorem cell9_arrivals :
    iter 177 228060946 = 1 ∧ iter 158 2052548513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228060946 ↔ P 2052548513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 228060946 ≠ iter k 2052548513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 386: u = 163 + 386*2048 = 790691, B = 455438098, arrivals 121/178. -/
theorem cell10_arrivals :
    iter 121 455438098 = 1 ∧ iter 178 4098942881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455438098 ↔ P 4098942881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 455438098 ≠ iter k 4098942881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 386: u = 1187 + 386*4096 = 1582243, B = 911372050, arrivals 79/206. -/
theorem cell11_arrivals :
    iter 79 911372050 = 1 ∧ iter 206 8202348449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911372050 ↔ P 8202348449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 911372050 ≠ iter k 8202348449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 386: u = 7331 + 386*8192 = 3169443, B = 1825599250, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 1825599250 = 1 ∧ iter 123 16430393249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1825599250 ↔ P 16430393249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 101, value 173. -/
theorem cell12_meet : iter 101 1825599250 = iter 101 16430393249 := by
  decide +kernel
/-- Cell 13 at j = 386: u = 3235 + 386*16384 = 6327459, B = 3644616466, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 3644616466 = 1 ∧ iter 181 32801548193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3644616466 ↔ P 32801548193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 65162. -/
theorem cell13_meet : iter 76 3644616466 = iter 76 32801548193 := by
  decide +kernel
/-- Cell 14 at j = 386: u = 11427 + 386*32768 = 12659875, B = 7292088082, arrivals 125/201. -/
theorem cell14_arrivals :
    iter 125 7292088082 = 1 ∧ iter 201 65628792737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7292088082 ↔ P 65628792737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 7292088082 = iter 200 65628792737 := by
  decide +kernel
/-- Cell 16 at j = 386: u = 27811 + 386*131072 = 50621603, B = 29158043410, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 29158043410 = 1 ∧ iter 184 262422390689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29158043410 ↔ P 262422390689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 43294709. -/
theorem cell16_meet : iter 30 29158043410 = iter 30 262422390689 := by
  decide +kernel
/-- Cell 17 at j = 386: u = 224419 + 386*262144 = 101412003, B = 58413313810, arrivals 131/150. -/
theorem cell17_arrivals :
    iter 131 58413313810 = 1 ∧ iter 150 525719824289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58413313810 ↔ P 525719824289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 58413313810 ≠ iter k 525719824289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 386: u = 93347 + 386*524288 = 202468515, B = 116621864722, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 116621864722 = 1 ∧ iter 151 1049596782497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116621864722 ↔ P 1049596782497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 123, value 37658. -/
theorem cell18_meet : iter 123 116621864722 = iter 123 1049596782497 := by
  decide +kernel
/-- Cell 28 at j = 386: u = 409824419 + 386*452984832 = 175261969571, B = 100950894472978, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 100950894472978 = 1 ∧ iter 172 908558050256801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100950894472978 ↔ P 908558050256801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 1406850653. -/
theorem cell28_meet : iter 51 100950894472978 = iter 51 908558050256801 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 386: [1, 3, 4, 5, 7, 9, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 890002 ≠ iter k 8010017 ∧
    iter k 3563794 ≠ iter k 32074145 ∧
    iter k 7125778 ≠ iter k 64132001 ∧
    iter k 14231314 ≠ iter k 128081825 ∧
    iter k 56938258 ≠ iter k 512444321 ∧
    iter k 228060946 ≠ iter k 2052548513 ∧
    iter k 455438098 ≠ iter k 4098942881 ∧
    iter k 911372050 ≠ iter k 8202348449 ∧
    iter k 58413313810 ≠ iter k 525719824289 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ386
