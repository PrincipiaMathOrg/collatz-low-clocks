set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1826.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1826, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1826 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1826.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1826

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










/-- Cell 0 at j = 1826: u = 0 + 1826*2 = 3652, B = 2103634, arrivals 102/137. -/
theorem cell0_arrivals :
    iter 102 2103634 = 1 ∧ iter 137 18932705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2103634 ↔ P 18932705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2103634 ≠ iter k 18932705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1826: u = 1 + 1826*4 = 7305, B = 4207762, arrivals 157/119. -/
theorem cell1_arrivals :
    iter 157 4207762 = 1 ∧ iter 119 37869857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4207762 ↔ P 37869857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4207762 = iter 156 37869857 := by
  decide +kernel
/-- Cell 2 at j = 1826: u = 7 + 1826*8 = 14615, B = 8418322, arrivals 112/88. -/
theorem cell2_arrivals :
    iter 112 8418322 = 1 ∧ iter 88 75764897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8418322 ↔ P 75764897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 8418322 = iter 111 75764897 := by
  decide +kernel
/-- Cell 3 at j = 1826: u = 11 + 1826*16 = 29227, B = 16834834, arrivals 89/151. -/
theorem cell3_arrivals :
    iter 89 16834834 = 1 ∧ iter 151 151513505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16834834 ↔ P 151513505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 150, value 2. -/
theorem cell3_meet : iter 150 16834834 = iter 150 151513505 := by
  decide +kernel
/-- Cell 4 at j = 1826: u = 19 + 1826*32 = 58451, B = 33667858, arrivals 90/122. -/
theorem cell4_arrivals :
    iter 90 33667858 = 1 ∧ iter 122 303010721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33667858 ↔ P 303010721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 121, value 2. -/
theorem cell4_meet : iter 121 33667858 = iter 121 303010721 := by
  decide +kernel
/-- Cell 5 at j = 1826: u = 3 + 1826*64 = 116867, B = 67315474, arrivals 153/153. -/
theorem cell5_arrivals :
    iter 153 67315474 = 1 ∧ iter 153 605839265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67315474 ↔ P 605839265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 5686157. -/
theorem cell5_meet : iter 21 67315474 = iter 21 605839265 := by
  decide +kernel
/-- Cell 6 at j = 1826: u = 99 + 1826*128 = 233827, B = 134684434, arrivals 92/124. -/
theorem cell6_arrivals :
    iter 92 134684434 = 1 ∧ iter 124 1212159905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134684434 ↔ P 1212159905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 134684434 = iter 123 1212159905 := by
  decide +kernel
/-- Cell 7 at j = 1826: u = 35 + 1826*256 = 467491, B = 269274898, arrivals 98/136. -/
theorem cell7_arrivals :
    iter 98 269274898 = 1 ∧ iter 136 2423474081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269274898 ↔ P 2423474081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 135, value 2. -/
theorem cell7_meet : iter 135 269274898 = iter 135 2423474081 := by
  decide +kernel
/-- Cell 8 at j = 1826: u = 419 + 1826*512 = 935331, B = 538750738, arrivals 137/156. -/
theorem cell8_arrivals :
    iter 137 538750738 = 1 ∧ iter 156 4848756641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538750738 ↔ P 4848756641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 538750738 ≠ iter k 4848756641 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1826: u = 675 + 1826*1024 = 1870499, B = 1077407506, arrivals 73/138. -/
theorem cell9_arrivals :
    iter 73 1077407506 = 1 ∧ iter 138 9696667553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077407506 ↔ P 9696667553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1077407506 ≠ iter k 9696667553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1826: u = 163 + 1826*2048 = 3739811, B = 2154131218, arrivals 180/120. -/
theorem cell10_arrivals :
    iter 180 2154131218 = 1 ∧ iter 120 19387180961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2154131218 ↔ P 19387180961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 2154131218 = iter 179 19387180961 := by
  decide +kernel
/-- Cell 11 at j = 1826: u = 1187 + 1826*4096 = 7480483, B = 4308758290, arrivals 129/297. -/
theorem cell11_arrivals :
    iter 129 4308758290 = 1 ∧ iter 297 38778824609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4308758290 ↔ P 38778824609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 296, value 2. -/
theorem cell11_meet : iter 296 4308758290 = iter 296 38778824609 := by
  decide +kernel
/-- Cell 12 at j = 1826: u = 7331 + 1826*8192 = 14965923, B = 8620371730, arrivals 160/171. -/
theorem cell12_arrivals :
    iter 160 8620371730 = 1 ∧ iter 171 77583345569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8620371730 ↔ P 77583345569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8620371730 ≠ iter k 77583345569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1826: u = 3235 + 1826*16384 = 29920419, B = 17234161426, arrivals 199/199. -/
theorem cell13_arrivals :
    iter 199 17234161426 = 1 ∧ iter 199 155107452833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17234161426 ↔ P 155107452833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 108, value 27794. -/
theorem cell13_meet : iter 108 17234161426 = iter 108 155107452833 := by
  decide +kernel
/-- Cell 14 at j = 1826: u = 11427 + 1826*32768 = 59845795, B = 34471178002, arrivals 132/135. -/
theorem cell14_arrivals :
    iter 132 34471178002 = 1 ∧ iter 135 310240602017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34471178002 ↔ P 310240602017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34471178002 ≠ iter k 310240602017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1826: u = 27811 + 1826*131072 = 239365283, B = 137874403090, arrivals 102/102. -/
theorem cell16_arrivals :
    iter 102 137874403090 = 1 ∧ iter 102 1240869627809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137874403090 ↔ P 1240869627809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 460619804. -/
theorem cell16_meet : iter 32 137874403090 = iter 32 1240869627809 := by
  decide +kernel
/-- Cell 17 at j = 1826: u = 224419 + 1826*262144 = 478899363, B = 275846033170, arrivals 187/176. -/
theorem cell17_arrivals :
    iter 187 275846033170 = 1 ∧ iter 176 2482614298529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275846033170 ↔ P 2482614298529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 275846033170 ≠ iter k 2482614298529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1826: u = 93347 + 1826*524288 = 957443235, B = 551487303442, arrivals 242/155. -/
theorem cell18_arrivals :
    iter 242 551487303442 = 1 ∧ iter 155 4963385730977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551487303442 ↔ P 4963385730977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 551487303442 ≠ iter k 4963385730977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1826: u = 409824419 + 1826*452984832 = 827560127651, B = 476674633527058, arrivals 217/225. -/
theorem cell28_arrivals :
    iter 217 476674633527058 = 1 ∧ iter 225 4290071701743521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476674633527058 ↔ P 4290071701743521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 2. -/
theorem cell28_meet : iter 224 476674633527058 = iter 224 4290071701743521 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1826: [0, 8, 9, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2103634 ≠ iter k 18932705 ∧
    iter k 538750738 ≠ iter k 4848756641 ∧
    iter k 1077407506 ≠ iter k 9696667553 ∧
    iter k 8620371730 ≠ iter k 77583345569 ∧
    iter k 34471178002 ≠ iter k 310240602017 ∧
    iter k 275846033170 ≠ iter k 2482614298529 ∧
    iter k 551487303442 ≠ iter k 4963385730977 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1826
