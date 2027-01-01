set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2897.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2897, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2897 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2897.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2897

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










/-- Cell 0 at j = 2897: u = 0 + 2897*2 = 5794, B = 3337426, arrivals 93/79. -/
theorem cell0_arrivals :
    iter 93 3337426 = 1 ∧ iter 79 30036833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3337426 ↔ P 30036833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 2. -/
theorem cell0_meet : iter 92 3337426 = iter 92 30036833 := by
  decide +kernel
/-- Cell 1 at j = 2897: u = 1 + 2897*4 = 11589, B = 6675346, arrivals 91/137. -/
theorem cell1_arrivals :
    iter 91 6675346 = 1 ∧ iter 137 60078113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6675346 ↔ P 60078113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6675346 = iter 136 60078113 := by
  decide +kernel
/-- Cell 2 at j = 2897: u = 7 + 2897*8 = 23183, B = 13353490, arrivals 81/81. -/
theorem cell2_arrivals :
    iter 81 13353490 = 1 ∧ iter 81 120181409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13353490 ↔ P 120181409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 563987. -/
theorem cell2_meet : iter 22 13353490 = iter 22 120181409 := by
  decide +kernel
/-- Cell 3 at j = 2897: u = 11 + 2897*16 = 46363, B = 26705170, arrivals 82/158. -/
theorem cell3_arrivals :
    iter 82 26705170 = 1 ∧ iter 158 240346529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26705170 ↔ P 240346529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 26705170 = iter 157 240346529 := by
  decide +kernel
/-- Cell 4 at j = 2897: u = 19 + 2897*32 = 92723, B = 53408530, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 53408530 = 1 ∧ iter 97 480676769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53408530 ↔ P 480676769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 5075363. -/
theorem cell4_meet : iter 24 53408530 = iter 24 480676769 := by
  decide +kernel
/-- Cell 5 at j = 2897: u = 3 + 2897*64 = 185411, B = 106796818, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 106796818 = 1 ∧ iter 114 961171361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106796818 ↔ P 961171361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 11417402. -/
theorem cell5_meet : iter 27 106796818 = iter 27 961171361 := by
  decide +kernel
/-- Cell 6 at j = 2897: u = 99 + 2897*128 = 370915, B = 213647122, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 213647122 = 1 ∧ iter 115 1922824097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213647122 ↔ P 1922824097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 27070247. -/
theorem cell6_meet : iter 22 213647122 = iter 22 1922824097 := by
  decide +kernel
/-- Cell 7 at j = 2897: u = 35 + 2897*256 = 741667, B = 427200274, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 427200274 = 1 ∧ iter 189 3844802465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427200274 ↔ P 3844802465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 64152398. -/
theorem cell7_meet : iter 17 427200274 = iter 17 3844802465 := by
  decide +kernel
/-- Cell 8 at j = 2897: u = 419 + 2897*512 = 1483683, B = 854601490, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 854601490 = 1 ∧ iter 117 7691413409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854601490 ↔ P 7691413409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 6423995. -/
theorem cell8_meet : iter 34 854601490 = iter 34 7691413409 := by
  decide +kernel
/-- Cell 9 at j = 2897: u = 675 + 2897*1024 = 2967203, B = 1709109010, arrivals 102/118. -/
theorem cell9_arrivals :
    iter 102 1709109010 = 1 ∧ iter 118 15381981089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1709109010 ↔ P 15381981089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 2. -/
theorem cell9_meet : iter 117 1709109010 = iter 117 15381981089 := by
  decide +kernel
/-- Cell 10 at j = 2897: u = 163 + 2897*2048 = 5933219, B = 3417534226, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 3417534226 = 1 ∧ iter 103 30757808033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3417534226 ↔ P 30757808033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 81, value 1910. -/
theorem cell10_meet : iter 81 3417534226 = iter 81 30757808033 := by
  decide +kernel
/-- Cell 11 at j = 2897: u = 1187 + 2897*4096 = 11867299, B = 6835564306, arrivals 136/139. -/
theorem cell11_arrivals :
    iter 136 6835564306 = 1 ∧ iter 139 61520078753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6835564306 ↔ P 61520078753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6835564306 ≠ iter k 61520078753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2897: u = 7331 + 2897*8192 = 23739555, B = 13673983762, arrivals 121/105. -/
theorem cell12_arrivals :
    iter 121 13673983762 = 1 ∧ iter 105 123065853857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13673983762 ↔ P 123065853857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 120, value 2. -/
theorem cell12_meet : iter 120 13673983762 = iter 120 123065853857 := by
  decide +kernel
/-- Cell 13 at j = 2897: u = 3235 + 2897*16384 = 47467683, B = 27341385490, arrivals 203/138. -/
theorem cell13_arrivals :
    iter 203 27341385490 = 1 ∧ iter 138 246072469409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27341385490 ↔ P 246072469409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27341385490 ≠ iter k 246072469409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2897: u = 11427 + 2897*32768 = 94940323, B = 54685626130, arrivals 107/142. -/
theorem cell14_arrivals :
    iter 107 54685626130 = 1 ∧ iter 142 492170635169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54685626130 ↔ P 492170635169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54685626130 ≠ iter k 492170635169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2897: u = 27811 + 2897*131072 = 379743395, B = 218732195602, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 218732195602 = 1 ∧ iter 109 1968589760417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218732195602 ↔ P 1968589760417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 87, value 1910. -/
theorem cell16_meet : iter 87 218732195602 = iter 87 1968589760417 := by
  decide +kernel
/-- Cell 17 at j = 2897: u = 224419 + 2897*262144 = 759655587, B = 437561618194, arrivals 207/237. -/
theorem cell17_arrivals :
    iter 207 437561618194 = 1 ∧ iter 237 3938054563745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437561618194 ↔ P 3938054563745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 437561618194 = iter 236 3938054563745 := by
  decide +kernel
/-- Cell 18 at j = 2897: u = 93347 + 2897*524288 = 1518955683, B = 874918473490, arrivals 200/173. -/
theorem cell18_arrivals :
    iter 200 874918473490 = 1 ∧ iter 173 7874266261409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874918473490 ↔ P 7874266261409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 874918473490 ≠ iter k 7874266261409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2897: u = 409824419 + 2897*452984832 = 1312706882723, B = 756119164448530, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 756119164448530 = 1 ∧ iter 216 6805072480036769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756119164448530 ↔ P 6805072480036769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 28099384238. -/
theorem cell28_meet : iter 48 756119164448530 = iter 48 6805072480036769 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2897: [11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6835564306 ≠ iter k 61520078753 ∧
    iter k 27341385490 ≠ iter k 246072469409 ∧
    iter k 54685626130 ≠ iter k 492170635169 ∧
    iter k 874918473490 ≠ iter k 7874266261409 :=
  ⟨cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2897
