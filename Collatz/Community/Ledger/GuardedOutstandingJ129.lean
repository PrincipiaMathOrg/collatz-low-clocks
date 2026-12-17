set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 129.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 129, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 129 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 129.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ129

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










/-- Cell 0 at j = 129: u = 0 + 129*2 = 258, B = 148690, arrivals 92/130. -/
theorem cell0_arrivals :
    iter 92 148690 = 1 ∧ iter 130 1338209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148690 ↔ P 1338209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 148690 = iter 129 1338209 := by
  decide +kernel
/-- Cell 1 at j = 129: u = 1 + 129*4 = 517, B = 297874, arrivals 66/123. -/
theorem cell1_arrivals :
    iter 66 297874 = 1 ∧ iter 123 2680865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297874 ↔ P 2680865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 297874 ≠ iter k 2680865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 129: u = 7 + 129*8 = 1039, B = 598546, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 598546 = 1 ∧ iter 151 5386913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598546 ↔ P 5386913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 3422. -/
theorem cell2_meet : iter 55 598546 = iter 55 5386913 := by
  decide +kernel
/-- Cell 3 at j = 129: u = 11 + 129*16 = 2075, B = 1195282, arrivals 68/95. -/
theorem cell3_arrivals :
    iter 68 1195282 = 1 ∧ iter 95 10757537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195282 ↔ P 10757537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1195282 ≠ iter k 10757537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 129: u = 19 + 129*32 = 4147, B = 2388754, arrivals 134/96. -/
theorem cell4_arrivals :
    iter 134 2388754 = 1 ∧ iter 96 21498785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2388754 ↔ P 21498785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 2388754 = iter 133 21498785 := by
  decide +kernel
/-- Cell 5 at j = 129: u = 3 + 129*64 = 8259, B = 4757266, arrivals 70/116. -/
theorem cell5_arrivals :
    iter 70 4757266 = 1 ∧ iter 116 42815393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4757266 ↔ P 42815393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 4757266 = iter 115 42815393 := by
  decide +kernel
/-- Cell 6 at j = 129: u = 99 + 129*128 = 16611, B = 9568018, arrivals 128/155. -/
theorem cell6_arrivals :
    iter 128 9568018 = 1 ∧ iter 155 86112161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9568018 ↔ P 86112161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 9568018 ≠ iter k 86112161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 129: u = 35 + 129*256 = 33059, B = 19042066, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 19042066 = 1 ∧ iter 102 171378593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19042066 ↔ P 171378593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 2859536. -/
theorem cell7_meet : iter 17 19042066 = iter 17 171378593 := by
  decide +kernel
/-- Cell 8 at j = 129: u = 419 + 129*512 = 66467, B = 38285074, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 38285074 = 1 ∧ iter 138 344565665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38285074 ↔ P 344565665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 15752522. -/
theorem cell8_meet : iter 52 38285074 = iter 52 344565665 := by
  decide +kernel
/-- Cell 9 at j = 129: u = 675 + 129*1024 = 132771, B = 76476178, arrivals 177/131. -/
theorem cell9_arrivals :
    iter 177 76476178 = 1 ∧ iter 131 688285601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76476178 ↔ P 688285601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 76476178 = iter 176 688285601 := by
  decide +kernel
/-- Cell 10 at j = 129: u = 163 + 129*2048 = 264355, B = 152268562, arrivals 102/121. -/
theorem cell10_arrivals :
    iter 102 152268562 = 1 ∧ iter 121 1370417057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152268562 ↔ P 1370417057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 152268562 ≠ iter k 1370417057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 129: u = 1187 + 129*4096 = 529571, B = 305032978, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 305032978 = 1 ∧ iter 122 2745296801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305032978 ↔ P 2745296801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 4585835. -/
theorem cell11_meet : iter 33 305032978 = iter 33 2745296801 := by
  decide +kernel
/-- Cell 12 at j = 129: u = 7331 + 129*8192 = 1064099, B = 612921106, arrivals 104/226. -/
theorem cell12_arrivals :
    iter 104 612921106 = 1 ∧ iter 226 5516289953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612921106 ↔ P 5516289953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 612921106 = iter 225 5516289953 := by
  decide +kernel
/-- Cell 13 at j = 129: u = 3235 + 129*16384 = 2116771, B = 1219260178, arrivals 78/78. -/
theorem cell13_arrivals :
    iter 78 1219260178 = 1 ∧ iter 78 10973341601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219260178 ↔ P 10973341601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 763760. -/
theorem cell13_meet : iter 36 1219260178 = iter 36 10973341601 := by
  decide +kernel
/-- Cell 14 at j = 129: u = 11427 + 129*32768 = 4238499, B = 2441375506, arrivals 163/106. -/
theorem cell14_arrivals :
    iter 163 2441375506 = 1 ∧ iter 106 21972379553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2441375506 ↔ P 21972379553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2441375506 ≠ iter k 21972379553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 129: u = 27811 + 129*131072 = 16936099, B = 9755193106, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 9755193106 = 1 ∧ iter 146 87796737953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9755193106 ↔ P 87796737953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 120, value 2801. -/
theorem cell16_meet : iter 120 9755193106 = iter 120 87796737953 := by
  decide +kernel
/-- Cell 17 at j = 129: u = 224419 + 129*262144 = 34040995, B = 19607613202, arrivals 166/223. -/
theorem cell17_arrivals :
    iter 166 19607613202 = 1 ∧ iter 223 176468518817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19607613202 ↔ P 176468518817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 19607613202 ≠ iter k 176468518817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 129: u = 93347 + 129*524288 = 67726499, B = 39010463506, arrivals 186/186. -/
theorem cell18_arrivals :
    iter 186 39010463506 = 1 ∧ iter 186 351094171553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39010463506 ↔ P 351094171553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 109, value 389. -/
theorem cell18_meet : iter 109 39010463506 = iter 109 351094171553 := by
  decide +kernel
/-- Cell 28 at j = 129: u = 409824419 + 129*452984832 = 58844867747, B = 33894643822354, arrivals 145/145. -/
theorem cell28_arrivals :
    iter 145 33894643822354 = 1 ∧ iter 145 305051794401185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33894643822354 ↔ P 305051794401185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 1679485925. -/
theorem cell28_meet : iter 46 33894643822354 = iter 46 305051794401185 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 129: [1, 3, 6, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 297874 ≠ iter k 2680865 ∧
    iter k 1195282 ≠ iter k 10757537 ∧
    iter k 9568018 ≠ iter k 86112161 ∧
    iter k 152268562 ≠ iter k 1370417057 ∧
    iter k 2441375506 ≠ iter k 21972379553 ∧
    iter k 19607613202 ≠ iter k 176468518817 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ129
