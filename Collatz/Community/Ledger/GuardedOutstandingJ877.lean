set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 877.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 877, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 877 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 877.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ877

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










/-- Cell 0 at j = 877: u = 0 + 877*2 = 1754, B = 1010386, arrivals 58/82. -/
theorem cell0_arrivals :
    iter 58 1010386 = 1 ∧ iter 82 9093473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010386 ↔ P 9093473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 2. -/
theorem cell0_meet : iter 81 1010386 = iter 81 9093473 := by
  decide +kernel
/-- Cell 1 at j = 877: u = 1 + 877*4 = 3509, B = 2021266, arrivals 148/140. -/
theorem cell1_arrivals :
    iter 148 2021266 = 1 ∧ iter 140 18191393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2021266 ↔ P 18191393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 2021266 = iter 147 18191393 := by
  decide +kernel
/-- Cell 2 at j = 877: u = 7 + 877*8 = 7023, B = 4045330, arrivals 92/60. -/
theorem cell2_arrivals :
    iter 92 4045330 = 1 ∧ iter 60 36407969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4045330 ↔ P 36407969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 2. -/
theorem cell2_meet : iter 91 4045330 = iter 91 36407969 := by
  decide +kernel
/-- Cell 3 at j = 877: u = 11 + 877*16 = 14043, B = 8088850, arrivals 142/77. -/
theorem cell3_arrivals :
    iter 142 8088850 = 1 ∧ iter 77 72799649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8088850 ↔ P 72799649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8088850 ≠ iter k 72799649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 877: u = 19 + 877*32 = 28083, B = 16175890, arrivals 86/170. -/
theorem cell4_arrivals :
    iter 86 16175890 = 1 ∧ iter 170 145583009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16175890 ↔ P 145583009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 16175890 = iter 169 145583009 := by
  decide +kernel
/-- Cell 5 at j = 877: u = 3 + 877*64 = 56131, B = 32331538, arrivals 144/190. -/
theorem cell5_arrivals :
    iter 144 32331538 = 1 ∧ iter 190 290983841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32331538 ↔ P 290983841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 32331538 = iter 189 290983841 := by
  decide +kernel
/-- Cell 6 at j = 877: u = 99 + 877*128 = 112355, B = 64716562, arrivals 145/96. -/
theorem cell6_arrivals :
    iter 145 64716562 = 1 ∧ iter 96 582449057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64716562 ↔ P 582449057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 64716562 ≠ iter k 582449057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 877: u = 35 + 877*256 = 224547, B = 129339154, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 129339154 = 1 ∧ iter 100 1164052385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129339154 ↔ P 1164052385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 103943. -/
theorem cell7_meet : iter 61 129339154 = iter 61 1164052385 := by
  decide +kernel
/-- Cell 8 at j = 877: u = 419 + 877*512 = 449443, B = 258879250, arrivals 66/166. -/
theorem cell8_arrivals :
    iter 66 258879250 = 1 ∧ iter 166 2329913249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258879250 ↔ P 2329913249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 258879250 = iter 165 2329913249 := by
  decide +kernel
/-- Cell 9 at j = 877: u = 675 + 877*1024 = 898723, B = 517664530, arrivals 83/91. -/
theorem cell9_arrivals :
    iter 83 517664530 = 1 ∧ iter 91 4658980769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517664530 ↔ P 4658980769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 90, value 2. -/
theorem cell9_meet : iter 90 517664530 = iter 90 4658980769 := by
  decide +kernel
/-- Cell 10 at j = 877: u = 163 + 877*2048 = 1796259, B = 1034645266, arrivals 176/176. -/
theorem cell10_arrivals :
    iter 176 1034645266 = 1 ∧ iter 176 9311807393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034645266 ↔ P 9311807393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 69, value 789239. -/
theorem cell10_meet : iter 69 1034645266 = iter 69 9311807393 := by
  decide +kernel
/-- Cell 11 at j = 877: u = 1187 + 877*4096 = 3593379, B = 2069786386, arrivals 158/153. -/
theorem cell11_arrivals :
    iter 158 2069786386 = 1 ∧ iter 153 18628077473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2069786386 ↔ P 18628077473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2069786386 ≠ iter k 18628077473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 877: u = 7331 + 877*8192 = 7191715, B = 4142427922, arrivals 243/154. -/
theorem cell12_arrivals :
    iter 243 4142427922 = 1 ∧ iter 154 37281851297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4142427922 ↔ P 37281851297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4142427922 ≠ iter k 37281851297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 877: u = 3235 + 877*16384 = 14372003, B = 8278273810, arrivals 155/160. -/
theorem cell13_arrivals :
    iter 155 8278273810 = 1 ∧ iter 160 74504464289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8278273810 ↔ P 74504464289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8278273810 ≠ iter k 74504464289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 877: u = 11427 + 877*32768 = 28748963, B = 16559402770, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 16559402770 = 1 ∧ iter 172 149034624929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16559402770 ↔ P 149034624929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 730883. -/
theorem cell14_meet : iter 127 16559402770 = iter 127 149034624929 := by
  decide +kernel
/-- Cell 16 at j = 877: u = 27811 + 877*131072 = 114977955, B = 66227302162, arrivals 174/163. -/
theorem cell16_arrivals :
    iter 174 66227302162 = 1 ∧ iter 163 596045719457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66227302162 ↔ P 596045719457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 66227302162 ≠ iter k 596045719457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 877: u = 224419 + 877*262144 = 230124707, B = 132551831314, arrivals 183/164. -/
theorem cell17_arrivals :
    iter 183 132551831314 = 1 ∧ iter 164 1192966481825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132551831314 ↔ P 1192966481825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 132551831314 ≠ iter k 1192966481825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 877: u = 93347 + 877*524288 = 459893923, B = 264898899730, arrivals 176/195. -/
theorem cell18_arrivals :
    iter 176 264898899730 = 1 ∧ iter 195 2384090097569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264898899730 ↔ P 2384090097569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 264898899730 ≠ iter k 2384090097569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 877: u = 409824419 + 877*452984832 = 397677522083, B = 229062252719890, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 229062252719890 = 1 ∧ iter 235 2061560274479009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229062252719890 ↔ P 2061560274479009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 119, value 1623368. -/
theorem cell28_meet : iter 119 229062252719890 = iter 119 2061560274479009 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 877: [3, 6, 11, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8088850 ≠ iter k 72799649 ∧
    iter k 64716562 ≠ iter k 582449057 ∧
    iter k 2069786386 ≠ iter k 18628077473 ∧
    iter k 4142427922 ≠ iter k 37281851297 ∧
    iter k 8278273810 ≠ iter k 74504464289 ∧
    iter k 66227302162 ≠ iter k 596045719457 ∧
    iter k 132551831314 ≠ iter k 1192966481825 ∧
    iter k 264898899730 ≠ iter k 2384090097569 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ877
