set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 180.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 180, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 180 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 180.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ180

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










/-- Cell 0 at j = 180: u = 0 + 180*2 = 360, B = 207442, arrivals 113/159. -/
theorem cell0_arrivals :
    iter 113 207442 = 1 ∧ iter 159 1866977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207442 ↔ P 1866977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 207442 = iter 158 1866977 := by
  decide +kernel
/-- Cell 1 at j = 180: u = 1 + 180*4 = 721, B = 415378, arrivals 114/152. -/
theorem cell1_arrivals :
    iter 114 415378 = 1 ∧ iter 152 3738401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415378 ↔ P 3738401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 151, value 2. -/
theorem cell1_meet : iter 151 415378 = iter 151 3738401 := by
  decide +kernel
/-- Cell 2 at j = 180: u = 7 + 180*8 = 1447, B = 833554, arrivals 91/77. -/
theorem cell2_arrivals :
    iter 91 833554 = 1 ∧ iter 77 7501985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833554 ↔ P 7501985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 90, value 2. -/
theorem cell2_meet : iter 90 833554 = iter 90 7501985 := by
  decide +kernel
/-- Cell 3 at j = 180: u = 11 + 180*16 = 2891, B = 1665298, arrivals 108/97. -/
theorem cell3_arrivals :
    iter 108 1665298 = 1 ∧ iter 97 14987681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1665298 ↔ P 14987681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1665298 ≠ iter k 14987681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 180: u = 19 + 180*32 = 5779, B = 3328786, arrivals 117/90. -/
theorem cell4_arrivals :
    iter 117 3328786 = 1 ∧ iter 90 29959073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3328786 ↔ P 29959073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3328786 ≠ iter k 29959073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 180: u = 3 + 180*64 = 11523, B = 6637330, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 6637330 = 1 ∧ iter 94 59735969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6637330 ↔ P 59735969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 126299. -/
theorem cell5_meet : iter 39 6637330 = iter 39 59735969 := by
  decide +kernel
/-- Cell 6 at j = 180: u = 99 + 180*128 = 23139, B = 13328146, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 13328146 = 1 ∧ iter 111 119953313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13328146 ↔ P 119953313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 1883. -/
theorem cell6_meet : iter 54 13328146 = iter 54 119953313 := by
  decide +kernel
/-- Cell 7 at j = 180: u = 35 + 180*256 = 46115, B = 26562322, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 26562322 = 1 ∧ iter 74 239060897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26562322 ↔ P 239060897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2659232. -/
theorem cell7_meet : iter 16 26562322 = iter 16 239060897 := by
  decide +kernel
/-- Cell 8 at j = 180: u = 419 + 180*512 = 92579, B = 53325586, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 53325586 = 1 ∧ iter 186 479930273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53325586 ↔ P 479930273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 108, value 776. -/
theorem cell8_meet : iter 108 53325586 = iter 108 479930273 := by
  decide +kernel
/-- Cell 9 at j = 180: u = 675 + 180*1024 = 184995, B = 106557202, arrivals 198/198. -/
theorem cell9_arrivals :
    iter 198 106557202 = 1 ∧ iter 198 959014817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106557202 ↔ P 959014817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 570233. -/
theorem cell9_meet : iter 44 106557202 = iter 44 959014817 := by
  decide +kernel
/-- Cell 10 at j = 180: u = 163 + 180*2048 = 368803, B = 212430610, arrivals 169/99. -/
theorem cell10_arrivals :
    iter 169 212430610 = 1 ∧ iter 99 1911875489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212430610 ↔ P 1911875489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 212430610 = iter 168 1911875489 := by
  decide +kernel
/-- Cell 11 at j = 180: u = 1187 + 180*4096 = 738467, B = 425357074, arrivals 124/124. -/
theorem cell11_arrivals :
    iter 124 425357074 = 1 ∧ iter 124 3828213665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425357074 ↔ P 3828213665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 4491254. -/
theorem cell11_meet : iter 24 425357074 = iter 24 3828213665 := by
  decide +kernel
/-- Cell 12 at j = 180: u = 7331 + 180*8192 = 1481891, B = 853569298, arrivals 87/144. -/
theorem cell12_arrivals :
    iter 87 853569298 = 1 ∧ iter 144 7682123681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853569298 ↔ P 7682123681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 853569298 ≠ iter k 7682123681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 180: u = 3235 + 180*16384 = 2952355, B = 1700556562, arrivals 172/229. -/
theorem cell13_arrivals :
    iter 172 1700556562 = 1 ∧ iter 229 15305009057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1700556562 ↔ P 15305009057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1700556562 ≠ iter k 15305009057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 180: u = 11427 + 180*32768 = 5909667, B = 3403968274, arrivals 184/154. -/
theorem cell14_arrivals :
    iter 184 3403968274 = 1 ∧ iter 154 30635714465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3403968274 ↔ P 30635714465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 3403968274 = iter 183 30635714465 := by
  decide +kernel
/-- Cell 16 at j = 180: u = 27811 + 180*131072 = 23620771, B = 13605564178, arrivals 186/83. -/
theorem cell16_arrivals :
    iter 186 13605564178 = 1 ∧ iter 83 122450077601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13605564178 ↔ P 122450077601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 13605564178 ≠ iter k 122450077601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 180: u = 224419 + 180*262144 = 47410339, B = 27308355346, arrivals 106/157. -/
theorem cell17_arrivals :
    iter 106 27308355346 = 1 ∧ iter 157 245775198113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27308355346 ↔ P 245775198113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 27308355346 ≠ iter k 245775198113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 180: u = 93347 + 180*524288 = 94465187, B = 54411947794, arrivals 169/107. -/
theorem cell18_arrivals :
    iter 169 54411947794 = 1 ∧ iter 107 489707530145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54411947794 ↔ P 489707530145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 54411947794 = iter 168 489707530145 := by
  decide +kernel
/-- Cell 28 at j = 180: u = 409824419 + 180*452984832 = 81947094179, B = 47201526247186, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 47201526247186 = 1 ∧ iter 220 424813736224673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47201526247186 ↔ P 424813736224673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 21049599878. -/
theorem cell28_meet : iter 46 47201526247186 = iter 46 424813736224673 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 180: [3, 4, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1665298 ≠ iter k 14987681 ∧
    iter k 3328786 ≠ iter k 29959073 ∧
    iter k 853569298 ≠ iter k 7682123681 ∧
    iter k 1700556562 ≠ iter k 15305009057 ∧
    iter k 13605564178 ≠ iter k 122450077601 ∧
    iter k 27308355346 ≠ iter k 245775198113 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ180
