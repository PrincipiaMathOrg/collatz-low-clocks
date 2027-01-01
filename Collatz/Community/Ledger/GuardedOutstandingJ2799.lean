set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2799.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2799, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2799 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2799.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2799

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










/-- Cell 0 at j = 2799: u = 0 + 2799*2 = 5598, B = 3224530, arrivals 163/98. -/
theorem cell0_arrivals :
    iter 163 3224530 = 1 ∧ iter 98 29020769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3224530 ↔ P 29020769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3224530 ≠ iter k 29020769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2799: u = 1 + 2799*4 = 11197, B = 6449554, arrivals 129/156. -/
theorem cell1_arrivals :
    iter 129 6449554 = 1 ∧ iter 156 58045985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6449554 ↔ P 58045985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6449554 ≠ iter k 58045985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2799: u = 7 + 2799*8 = 22399, B = 12901906, arrivals 130/195. -/
theorem cell2_arrivals :
    iter 130 12901906 = 1 ∧ iter 195 116117153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12901906 ↔ P 116117153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12901906 ≠ iter k 116117153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2799: u = 11 + 2799*16 = 44795, B = 25802002, arrivals 139/131. -/
theorem cell3_arrivals :
    iter 139 25802002 = 1 ∧ iter 131 232218017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25802002 ↔ P 232218017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 25802002 = iter 138 232218017 := by
  decide +kernel
/-- Cell 4 at j = 2799: u = 19 + 2799*32 = 89587, B = 51602194, arrivals 70/140. -/
theorem cell4_arrivals :
    iter 70 51602194 = 1 ∧ iter 140 464419745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51602194 ↔ P 464419745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 51602194 = iter 139 464419745 := by
  decide +kernel
/-- Cell 5 at j = 2799: u = 3 + 2799*64 = 179139, B = 103184146, arrivals 179/160. -/
theorem cell5_arrivals :
    iter 179 103184146 = 1 ∧ iter 160 928657313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103184146 ↔ P 928657313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103184146 ≠ iter k 928657313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2799: u = 99 + 2799*128 = 358371, B = 206421778, arrivals 221/134. -/
theorem cell6_arrivals :
    iter 221 206421778 = 1 ∧ iter 134 1857796001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206421778 ↔ P 1857796001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 206421778 ≠ iter k 1857796001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2799: u = 35 + 2799*256 = 716579, B = 412749586, arrivals 200/200. -/
theorem cell7_arrivals :
    iter 200 412749586 = 1 ∧ iter 200 3714746273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412749586 ↔ P 3714746273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 92973521. -/
theorem cell7_meet : iter 18 412749586 = iter 18 3714746273 := by
  decide +kernel
/-- Cell 8 at j = 2799: u = 419 + 2799*512 = 1433507, B = 825700114, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 825700114 = 1 ∧ iter 144 7431301025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825700114 ↔ P 7431301025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 26966. -/
theorem cell8_meet : iter 110 825700114 = iter 110 7431301025 := by
  decide +kernel
/-- Cell 9 at j = 2799: u = 675 + 2799*1024 = 2866851, B = 1651306258, arrivals 137/145. -/
theorem cell9_arrivals :
    iter 137 1651306258 = 1 ∧ iter 145 14861756321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1651306258 ↔ P 14861756321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1651306258 = iter 144 14861756321 := by
  decide +kernel
/-- Cell 10 at j = 2799: u = 163 + 2799*2048 = 5732515, B = 3301928722, arrivals 173/108. -/
theorem cell10_arrivals :
    iter 173 3301928722 = 1 ∧ iter 108 29717358497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3301928722 ↔ P 29717358497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3301928722 ≠ iter k 29717358497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2799: u = 1187 + 2799*4096 = 11465891, B = 6604353298, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6604353298 = 1 ∧ iter 174 59439179681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6604353298 ↔ P 59439179681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 1990271. -/
theorem cell11_meet : iter 64 6604353298 = iter 64 59439179681 := by
  decide +kernel
/-- Cell 12 at j = 2799: u = 7331 + 2799*8192 = 22936739, B = 13211561746, arrivals 129/232. -/
theorem cell12_arrivals :
    iter 129 13211561746 = 1 ∧ iter 232 118904055713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13211561746 ↔ P 118904055713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13211561746 ≠ iter k 118904055713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2799: u = 3235 + 2799*16384 = 45862051, B = 26416541458, arrivals 206/206. -/
theorem cell13_arrivals :
    iter 206 26416541458 = 1 ∧ iter 206 237748873121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26416541458 ↔ P 237748873121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 2653607. -/
theorem cell13_meet : iter 64 26416541458 = iter 64 237748873121 := by
  decide +kernel
/-- Cell 14 at j = 2799: u = 11427 + 2799*32768 = 91729059, B = 52835938066, arrivals 188/234. -/
theorem cell14_arrivals :
    iter 188 52835938066 = 1 ∧ iter 234 475523442593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52835938066 ↔ P 475523442593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 52835938066 = iter 233 475523442593 := by
  decide +kernel
/-- Cell 16 at j = 2799: u = 27811 + 2799*131072 = 366898339, B = 211333443346, arrivals 171/152. -/
theorem cell16_arrivals :
    iter 171 211333443346 = 1 ∧ iter 152 1902000990113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211333443346 ↔ P 1902000990113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211333443346 ≠ iter k 1902000990113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2799: u = 224419 + 2799*262144 = 733965475, B = 422764113682, arrivals 134/248. -/
theorem cell17_arrivals :
    iter 134 422764113682 = 1 ∧ iter 248 3804877023137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422764113682 ↔ P 3804877023137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 422764113682 = iter 247 3804877023137 := by
  decide +kernel
/-- Cell 18 at j = 2799: u = 93347 + 2799*524288 = 1467575459, B = 845323464466, arrivals 219/211. -/
theorem cell18_arrivals :
    iter 219 845323464466 = 1 ∧ iter 211 7607911180193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845323464466 ↔ P 7607911180193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 845323464466 = iter 218 7607911180193 := by
  decide +kernel
/-- Cell 28 at j = 2799: u = 409824419 + 2799*452984832 = 1268314369187, B = 730549076651794, arrivals 159/243. -/
theorem cell28_arrivals :
    iter 159 730549076651794 = 1 ∧ iter 243 6574941689866145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730549076651794 ↔ P 6574941689866145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 242, value 2. -/
theorem cell28_meet : iter 242 730549076651794 = iter 242 6574941689866145 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2799: [0, 1, 2, 5, 6, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3224530 ≠ iter k 29020769 ∧
    iter k 6449554 ≠ iter k 58045985 ∧
    iter k 12901906 ≠ iter k 116117153 ∧
    iter k 103184146 ≠ iter k 928657313 ∧
    iter k 206421778 ≠ iter k 1857796001 ∧
    iter k 3301928722 ≠ iter k 29717358497 ∧
    iter k 13211561746 ≠ iter k 118904055713 ∧
    iter k 211333443346 ≠ iter k 1902000990113 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2799
