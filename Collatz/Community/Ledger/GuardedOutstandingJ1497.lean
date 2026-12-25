set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1497.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1497, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1497 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1497.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1497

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










/-- Cell 0 at j = 1497: u = 0 + 1497*2 = 2994, B = 1724626, arrivals 97/143. -/
theorem cell0_arrivals :
    iter 97 1724626 = 1 ∧ iter 143 15521633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1724626 ↔ P 15521633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1724626 = iter 142 15521633 := by
  decide +kernel
/-- Cell 1 at j = 1497: u = 1 + 1497*4 = 5989, B = 3449746, arrivals 144/190. -/
theorem cell1_arrivals :
    iter 144 3449746 = 1 ∧ iter 190 31047713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3449746 ↔ P 31047713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 189, value 2. -/
theorem cell1_meet : iter 189 3449746 = iter 189 31047713 := by
  decide +kernel
/-- Cell 2 at j = 1497: u = 7 + 1497*8 = 11983, B = 6902290, arrivals 126/118. -/
theorem cell2_arrivals :
    iter 126 6902290 = 1 ∧ iter 118 62120609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6902290 ↔ P 62120609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 6902290 = iter 125 62120609 := by
  decide +kernel
/-- Cell 3 at j = 1497: u = 11 + 1497*16 = 23963, B = 13802770, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 13802770 = 1 ∧ iter 122 124224929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13802770 ↔ P 124224929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 16868. -/
theorem cell3_meet : iter 81 13802770 = iter 81 124224929 := by
  decide +kernel
/-- Cell 4 at j = 1497: u = 19 + 1497*32 = 47923, B = 27603730, arrivals 147/128. -/
theorem cell4_arrivals :
    iter 147 27603730 = 1 ∧ iter 128 248433569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27603730 ↔ P 248433569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27603730 ≠ iter k 248433569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1497: u = 3 + 1497*64 = 95811, B = 55187218, arrivals 124/83. -/
theorem cell5_arrivals :
    iter 124 55187218 = 1 ∧ iter 83 496684961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55187218 ↔ P 496684961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55187218 ≠ iter k 496684961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1497: u = 99 + 1497*128 = 191715, B = 110427922, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 110427922 = 1 ∧ iter 141 993851297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110427922 ↔ P 993851297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 2623466. -/
theorem cell6_meet : iter 26 110427922 = iter 26 993851297 := by
  decide +kernel
/-- Cell 7 at j = 1497: u = 35 + 1497*256 = 383267, B = 220761874, arrivals 66/66. -/
theorem cell7_arrivals :
    iter 66 220761874 = 1 ∧ iter 66 1986856865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220761874 ↔ P 1986856865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 33151673. -/
theorem cell7_meet : iter 17 220761874 = iter 17 1986856865 := by
  decide +kernel
/-- Cell 8 at j = 1497: u = 419 + 1497*512 = 766883, B = 441724690, arrivals 113/78. -/
theorem cell8_arrivals :
    iter 113 441724690 = 1 ∧ iter 78 3975522209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441724690 ↔ P 3975522209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 441724690 ≠ iter k 3975522209 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1497: u = 675 + 1497*1024 = 1533603, B = 883355410, arrivals 128/152. -/
theorem cell9_arrivals :
    iter 128 883355410 = 1 ∧ iter 152 7950198689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883355410 ↔ P 7950198689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 883355410 = iter 151 7950198689 := by
  decide +kernel
/-- Cell 10 at j = 1497: u = 163 + 1497*2048 = 3066019, B = 1766027026, arrivals 210/145. -/
theorem cell10_arrivals :
    iter 210 1766027026 = 1 ∧ iter 145 15894243233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1766027026 ↔ P 15894243233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1766027026 ≠ iter k 15894243233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1497: u = 1187 + 1497*4096 = 6132899, B = 3532549906, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 3532549906 = 1 ∧ iter 116 31792949153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3532549906 ↔ P 31792949153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 44809859. -/
theorem cell11_meet : iter 38 3532549906 = iter 38 31792949153 := by
  decide +kernel
/-- Cell 12 at j = 1497: u = 7331 + 1497*8192 = 12270755, B = 7067954962, arrivals 136/220. -/
theorem cell12_arrivals :
    iter 136 7067954962 = 1 ∧ iter 220 63611594657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7067954962 ↔ P 63611594657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 219, value 2. -/
theorem cell12_meet : iter 219 7067954962 = iter 219 63611594657 := by
  decide +kernel
/-- Cell 13 at j = 1497: u = 3235 + 1497*16384 = 24530083, B = 14129327890, arrivals 118/216. -/
theorem cell13_arrivals :
    iter 118 14129327890 = 1 ∧ iter 216 127163951009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14129327890 ↔ P 127163951009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 14129327890 = iter 215 127163951009 := by
  decide +kernel
/-- Cell 14 at j = 1497: u = 11427 + 1497*32768 = 49065123, B = 28261510930, arrivals 119/111. -/
theorem cell14_arrivals :
    iter 119 28261510930 = 1 ∧ iter 111 254353598369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28261510930 ↔ P 254353598369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 2. -/
theorem cell14_meet : iter 118 28261510930 = iter 118 254353598369 := by
  decide +kernel
/-- Cell 16 at j = 1497: u = 27811 + 1497*131072 = 196242595, B = 113035734802, arrivals 205/205. -/
theorem cell16_arrivals :
    iter 205 113035734802 = 1 ∧ iter 205 1017321613217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113035734802 ↔ P 1017321613217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 13322. -/
theorem cell16_meet : iter 88 113035734802 = iter 88 1017321613217 := by
  decide +kernel
/-- Cell 17 at j = 1497: u = 224419 + 1497*262144 = 392653987, B = 226168696594, arrivals 114/136. -/
theorem cell17_arrivals :
    iter 114 226168696594 = 1 ∧ iter 136 2035518269345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226168696594 ↔ P 2035518269345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 135, value 2. -/
theorem cell17_meet : iter 135 226168696594 = iter 135 2035518269345 := by
  decide +kernel
/-- Cell 18 at j = 1497: u = 93347 + 1497*524288 = 784952483, B = 452132630290, arrivals 207/237. -/
theorem cell18_arrivals :
    iter 207 452132630290 = 1 ∧ iter 237 4069193672609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452132630290 ↔ P 4069193672609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 452132630290 = iter 236 4069193672609 := by
  decide +kernel
/-- Cell 28 at j = 1497: u = 409824419 + 1497*452984832 = 678528117923, B = 390832195923730, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 390832195923730 = 1 ∧ iter 226 3517489763313569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390832195923730 ↔ P 3517489763313569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 81607356434. -/
theorem cell28_meet : iter 36 390832195923730 = iter 36 3517489763313569 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1497: [4, 5, 8, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27603730 ≠ iter k 248433569 ∧
    iter k 55187218 ≠ iter k 496684961 ∧
    iter k 441724690 ≠ iter k 3975522209 ∧
    iter k 1766027026 ≠ iter k 15894243233 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1497
