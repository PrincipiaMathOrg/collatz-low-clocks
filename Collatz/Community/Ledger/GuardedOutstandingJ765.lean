set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 765.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 765, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 765 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 765.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ765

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










/-- Cell 0 at j = 765: u = 0 + 765*2 = 1530, B = 881362, arrivals 47/115. -/
theorem cell0_arrivals :
    iter 47 881362 = 1 ∧ iter 115 7932257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881362 ↔ P 7932257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 881362 = iter 114 7932257 := by
  decide +kernel
/-- Cell 1 at j = 765: u = 1 + 765*4 = 3061, B = 1763218, arrivals 86/97. -/
theorem cell1_arrivals :
    iter 86 1763218 = 1 ∧ iter 97 15868961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1763218 ↔ P 15868961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1763218 ≠ iter k 15868961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 765: u = 7 + 765*8 = 6127, B = 3529234, arrivals 125/87. -/
theorem cell2_arrivals :
    iter 125 3529234 = 1 ∧ iter 87 31763105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3529234 ↔ P 31763105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 3529234 = iter 124 31763105 := by
  decide +kernel
/-- Cell 3 at j = 765: u = 11 + 765*16 = 12251, B = 7056658, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 7056658 = 1 ∧ iter 88 63509921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7056658 ↔ P 63509921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 119351. -/
theorem cell3_meet : iter 36 7056658 = iter 36 63509921 := by
  decide +kernel
/-- Cell 4 at j = 765: u = 19 + 765*32 = 24499, B = 14111506, arrivals 100/89. -/
theorem cell4_arrivals :
    iter 100 14111506 = 1 ∧ iter 89 127003553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14111506 ↔ P 127003553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14111506 ≠ iter k 127003553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 765: u = 3 + 765*64 = 48963, B = 28202770, arrivals 74/231. -/
theorem cell5_arrivals :
    iter 74 28202770 = 1 ∧ iter 231 253824929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28202770 ↔ P 253824929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28202770 ≠ iter k 253824929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 765: u = 99 + 765*128 = 98019, B = 56459026, arrivals 129/137. -/
theorem cell6_arrivals :
    iter 129 56459026 = 1 ∧ iter 137 508131233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56459026 ↔ P 508131233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 56459026 = iter 136 508131233 := by
  decide +kernel
/-- Cell 7 at j = 765: u = 35 + 765*256 = 195875, B = 112824082, arrivals 103/195. -/
theorem cell7_arrivals :
    iter 103 112824082 = 1 ∧ iter 195 1015416737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112824082 ↔ P 1015416737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 194, value 2. -/
theorem cell7_meet : iter 194 112824082 = iter 194 1015416737 := by
  decide +kernel
/-- Cell 8 at j = 765: u = 419 + 765*512 = 392099, B = 225849106, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 225849106 = 1 ∧ iter 120 2032641953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225849106 ↔ P 2032641953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 75, value 2693. -/
theorem cell8_meet : iter 75 225849106 = iter 75 2032641953 := by
  decide +kernel
/-- Cell 9 at j = 765: u = 675 + 765*1024 = 784035, B = 451604242, arrivals 94/178. -/
theorem cell9_arrivals :
    iter 94 451604242 = 1 ∧ iter 178 4064438177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451604242 ↔ P 4064438177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 177, value 2. -/
theorem cell9_meet : iter 177 451604242 = iter 177 4064438177 := by
  decide +kernel
/-- Cell 10 at j = 765: u = 163 + 765*2048 = 1566883, B = 902524690, arrivals 152/122. -/
theorem cell10_arrivals :
    iter 152 902524690 = 1 ∧ iter 122 8122722209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902524690 ↔ P 8122722209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 902524690 = iter 151 8122722209 := by
  decide +kernel
/-- Cell 11 at j = 765: u = 1187 + 765*4096 = 3134627, B = 1805545234, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 1805545234 = 1 ∧ iter 180 16249907105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1805545234 ↔ P 16249907105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 73372574. -/
theorem cell11_meet : iter 49 1805545234 = iter 49 16249907105 := by
  decide +kernel
/-- Cell 12 at j = 765: u = 7331 + 765*8192 = 6274211, B = 3613945618, arrivals 97/154. -/
theorem cell12_arrivals :
    iter 97 3613945618 = 1 ∧ iter 154 32525510561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3613945618 ↔ P 32525510561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3613945618 ≠ iter k 32525510561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 765: u = 3235 + 765*16384 = 12536995, B = 7221309202, arrivals 98/182. -/
theorem cell13_arrivals :
    iter 98 7221309202 = 1 ∧ iter 182 64991782817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7221309202 ↔ P 64991782817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 7221309202 = iter 181 64991782817 := by
  decide +kernel
/-- Cell 14 at j = 765: u = 11427 + 765*32768 = 25078947, B = 14445473554, arrivals 210/202. -/
theorem cell14_arrivals :
    iter 210 14445473554 = 1 ∧ iter 202 130009261985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14445473554 ↔ P 130009261985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 14445473554 = iter 209 130009261985 := by
  decide +kernel
/-- Cell 16 at j = 765: u = 27811 + 765*131072 = 100297891, B = 57771585298, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 57771585298 = 1 ∧ iter 158 519944267681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57771585298 ↔ P 519944267681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 90677. -/
theorem cell16_meet : iter 70 57771585298 = iter 70 519944267681 := by
  decide +kernel
/-- Cell 17 at j = 765: u = 224419 + 765*262144 = 200764579, B = 115640397586, arrivals 102/289. -/
theorem cell17_arrivals :
    iter 102 115640397586 = 1 ∧ iter 289 1040763578273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115640397586 ↔ P 1040763578273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 115640397586 ≠ iter k 1040763578273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 765: u = 93347 + 765*524288 = 401173667, B = 231076032274, arrivals 160/168. -/
theorem cell18_arrivals :
    iter 160 231076032274 = 1 ∧ iter 168 2079684290465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231076032274 ↔ P 2079684290465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 231076032274 = iter 167 2079684290465 := by
  decide +kernel
/-- Cell 28 at j = 765: u = 409824419 + 765*452984832 = 346943220899, B = 199839295237906, arrivals 192/138. -/
theorem cell28_arrivals :
    iter 192 199839295237906 = 1 ∧ iter 138 1798553657141153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199839295237906 ↔ P 1798553657141153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 191, value 2. -/
theorem cell28_meet : iter 191 199839295237906 = iter 191 1798553657141153 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 765: [1, 4, 5, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1763218 ≠ iter k 15868961 ∧
    iter k 14111506 ≠ iter k 127003553 ∧
    iter k 28202770 ≠ iter k 253824929 ∧
    iter k 3613945618 ≠ iter k 32525510561 ∧
    iter k 115640397586 ≠ iter k 1040763578273 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ765
