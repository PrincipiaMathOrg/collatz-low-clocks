set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 417.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 417, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 417 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 417.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ417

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










/-- Cell 0 at j = 417: u = 0 + 417*2 = 834, B = 480466, arrivals 49/122. -/
theorem cell0_arrivals :
    iter 49 480466 = 1 ∧ iter 122 4324193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480466 ↔ P 4324193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 480466 ≠ iter k 4324193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 417: u = 1 + 417*4 = 1669, B = 961426, arrivals 85/120. -/
theorem cell1_arrivals :
    iter 85 961426 = 1 ∧ iter 120 8652833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961426 ↔ P 8652833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 961426 ≠ iter k 8652833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 417: u = 7 + 417*8 = 3343, B = 1925650, arrivals 51/140. -/
theorem cell2_arrivals :
    iter 51 1925650 = 1 ∧ iter 140 17330849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1925650 ↔ P 17330849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1925650 ≠ iter k 17330849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 417: u = 11 + 417*16 = 6683, B = 3849490, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 3849490 = 1 ∧ iter 87 34645409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3849490 ↔ P 34645409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 1171928. -/
theorem cell3_meet : iter 35 3849490 = iter 35 34645409 := by
  decide +kernel
/-- Cell 4 at j = 417: u = 19 + 417*32 = 13363, B = 7697170, arrivals 142/153. -/
theorem cell4_arrivals :
    iter 142 7697170 = 1 ∧ iter 153 69274529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7697170 ↔ P 69274529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7697170 ≠ iter k 69274529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 417: u = 3 + 417*64 = 26691, B = 15374098, arrivals 127/135. -/
theorem cell5_arrivals :
    iter 127 15374098 = 1 ∧ iter 135 138366881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15374098 ↔ P 138366881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 15374098 = iter 134 138366881 := by
  decide +kernel
/-- Cell 6 at j = 417: u = 99 + 417*128 = 53475, B = 30801682, arrivals 90/106. -/
theorem cell6_arrivals :
    iter 90 30801682 = 1 ∧ iter 106 277215137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30801682 ↔ P 277215137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 2. -/
theorem cell6_meet : iter 105 30801682 = iter 105 277215137 := by
  decide +kernel
/-- Cell 7 at j = 417: u = 35 + 417*256 = 106787, B = 61509394, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 61509394 = 1 ∧ iter 80 553584545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61509394 ↔ P 553584545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 9236828. -/
theorem cell7_meet : iter 17 61509394 = iter 17 553584545 := by
  decide +kernel
/-- Cell 8 at j = 417: u = 419 + 417*512 = 213923, B = 123219730, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 123219730 = 1 ∧ iter 119 1108977569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123219730 ↔ P 1108977569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 15612608. -/
theorem cell8_meet : iter 22 123219730 = iter 22 1108977569 := by
  decide +kernel
/-- Cell 9 at j = 417: u = 675 + 417*1024 = 427683, B = 246345490, arrivals 158/93. -/
theorem cell9_arrivals :
    iter 158 246345490 = 1 ∧ iter 93 2217109409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246345490 ↔ P 2217109409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 246345490 ≠ iter k 2217109409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 417: u = 163 + 417*2048 = 854179, B = 492007186, arrivals 59/232. -/
theorem cell10_arrivals :
    iter 59 492007186 = 1 ∧ iter 232 4428064673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492007186 ↔ P 4428064673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 492007186 ≠ iter k 4428064673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 417: u = 1187 + 417*4096 = 1709219, B = 984510226, arrivals 233/233. -/
theorem cell11_arrivals :
    iter 233 984510226 = 1 ∧ iter 233 8860592033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984510226 ↔ P 8860592033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 5000987. -/
theorem cell11_meet : iter 52 984510226 = iter 52 8860592033 := by
  decide +kernel
/-- Cell 12 at j = 417: u = 7331 + 417*8192 = 3423395, B = 1971875602, arrivals 177/242. -/
theorem cell12_arrivals :
    iter 177 1971875602 = 1 ∧ iter 242 17746880417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1971875602 ↔ P 17746880417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1971875602 ≠ iter k 17746880417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 417: u = 3235 + 417*16384 = 6835363, B = 3937169170, arrivals 146/197. -/
theorem cell13_arrivals :
    iter 146 3937169170 = 1 ∧ iter 197 35434522529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3937169170 ↔ P 35434522529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3937169170 ≠ iter k 35434522529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 417: u = 11427 + 417*32768 = 13675683, B = 7877193490, arrivals 79/190. -/
theorem cell14_arrivals :
    iter 79 7877193490 = 1 ∧ iter 190 70894741409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7877193490 ↔ P 70894741409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7877193490 ≠ iter k 70894741409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 417: u = 27811 + 417*131072 = 54684835, B = 31498465042, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 31498465042 = 1 ∧ iter 116 283486185377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31498465042 ↔ P 283486185377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 1739. -/
theorem cell16_meet : iter 78 31498465042 = iter 78 283486185377 := by
  decide +kernel
/-- Cell 17 at j = 417: u = 224419 + 417*262144 = 109538467, B = 63094157074, arrivals 220/120. -/
theorem cell17_arrivals :
    iter 220 63094157074 = 1 ∧ iter 120 567847413665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63094157074 ↔ P 567847413665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 63094157074 = iter 219 567847413665 := by
  decide +kernel
/-- Cell 18 at j = 417: u = 93347 + 417*524288 = 218721443, B = 125983551250, arrivals 156/183. -/
theorem cell18_arrivals :
    iter 156 125983551250 = 1 ∧ iter 183 1133851961249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125983551250 ↔ P 1133851961249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 125983551250 ≠ iter k 1133851961249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 417: u = 409824419 + 417*452984832 = 189304499363, B = 109039391633170, arrivals 210/172. -/
theorem cell28_arrivals :
    iter 210 109039391633170 = 1 ∧ iter 172 981354524698529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109039391633170 ↔ P 981354524698529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 109039391633170 = iter 209 981354524698529 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 417: [0, 1, 2, 4, 9, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 480466 ≠ iter k 4324193 ∧
    iter k 961426 ≠ iter k 8652833 ∧
    iter k 1925650 ≠ iter k 17330849 ∧
    iter k 7697170 ≠ iter k 69274529 ∧
    iter k 246345490 ≠ iter k 2217109409 ∧
    iter k 492007186 ≠ iter k 4428064673 ∧
    iter k 1971875602 ≠ iter k 17746880417 ∧
    iter k 3937169170 ≠ iter k 35434522529 ∧
    iter k 7877193490 ≠ iter k 70894741409 ∧
    iter k 125983551250 ≠ iter k 1133851961249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ417
