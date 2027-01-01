set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2902.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2902, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2902 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2902.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2902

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










/-- Cell 0 at j = 2902: u = 0 + 2902*2 = 5804, B = 3343186, arrivals 125/163. -/
theorem cell0_arrivals :
    iter 125 3343186 = 1 ∧ iter 163 30088673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3343186 ↔ P 30088673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3343186 = iter 162 30088673 := by
  decide +kernel
/-- Cell 1 at j = 2902: u = 1 + 2902*4 = 11609, B = 6686866, arrivals 126/110. -/
theorem cell1_arrivals :
    iter 126 6686866 = 1 ∧ iter 110 60181793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6686866 ↔ P 60181793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 6686866 = iter 125 60181793 := by
  decide +kernel
/-- Cell 2 at j = 2902: u = 7 + 2902*8 = 23223, B = 13376530, arrivals 184/127. -/
theorem cell2_arrivals :
    iter 184 13376530 = 1 ∧ iter 127 120388769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13376530 ↔ P 120388769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13376530 ≠ iter k 120388769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2902: u = 11 + 2902*16 = 46443, B = 26751250, arrivals 109/185. -/
theorem cell3_arrivals :
    iter 109 26751250 = 1 ∧ iter 185 240761249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26751250 ↔ P 240761249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 26751250 = iter 184 240761249 := by
  decide +kernel
/-- Cell 4 at j = 2902: u = 19 + 2902*32 = 92883, B = 53500690, arrivals 186/186. -/
theorem cell4_arrivals :
    iter 186 53500690 = 1 ∧ iter 186 481506209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53500690 ↔ P 481506209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 42995. -/
theorem cell4_meet : iter 61 53500690 = iter 61 481506209 := by
  decide +kernel
/-- Cell 5 at j = 2902: u = 3 + 2902*64 = 185731, B = 106981138, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 106981138 = 1 ∧ iter 122 962830241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106981138 ↔ P 962830241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 2259182. -/
theorem cell5_meet : iter 23 106981138 = iter 23 962830241 := by
  decide +kernel
/-- Cell 6 at j = 2902: u = 99 + 2902*128 = 371555, B = 214015762, arrivals 188/280. -/
theorem cell6_arrivals :
    iter 188 214015762 = 1 ∧ iter 280 1926141857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214015762 ↔ P 1926141857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 279, value 2. -/
theorem cell6_meet : iter 279 214015762 = iter 279 1926141857 := by
  decide +kernel
/-- Cell 7 at j = 2902: u = 35 + 2902*256 = 742947, B = 427937554, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 427937554 = 1 ∧ iter 132 3851437985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427937554 ↔ P 3851437985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 55, value 90578. -/
theorem cell7_meet : iter 55 427937554 = iter 55 3851437985 := by
  decide +kernel
/-- Cell 8 at j = 2902: u = 419 + 2902*512 = 1486243, B = 856076050, arrivals 171/133. -/
theorem cell8_arrivals :
    iter 171 856076050 = 1 ∧ iter 133 7704684449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856076050 ↔ P 7704684449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 856076050 = iter 170 7704684449 := by
  decide +kernel
/-- Cell 9 at j = 2902: u = 675 + 2902*1024 = 2972323, B = 1712058130, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1712058130 = 1 ∧ iter 134 15408523169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1712058130 ↔ P 15408523169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 9652088. -/
theorem cell9_meet : iter 36 1712058130 = iter 36 15408523169 := by
  decide +kernel
/-- Cell 10 at j = 2902: u = 163 + 2902*2048 = 5943459, B = 3423432466, arrivals 146/173. -/
theorem cell10_arrivals :
    iter 146 3423432466 = 1 ∧ iter 173 30810892193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3423432466 ↔ P 30810892193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3423432466 ≠ iter k 30810892193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2902: u = 1187 + 2902*4096 = 11887779, B = 6847360786, arrivals 128/174. -/
theorem cell11_arrivals :
    iter 128 6847360786 = 1 ∧ iter 174 61626247073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6847360786 ↔ P 61626247073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 2. -/
theorem cell11_meet : iter 173 6847360786 = iter 173 61626247073 := by
  decide +kernel
/-- Cell 12 at j = 2902: u = 7331 + 2902*8192 = 23780515, B = 13697576722, arrivals 194/137. -/
theorem cell12_arrivals :
    iter 194 13697576722 = 1 ∧ iter 137 123278190497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13697576722 ↔ P 123278190497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13697576722 ≠ iter k 123278190497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2902: u = 3235 + 2902*16384 = 47549603, B = 27388571410, arrivals 176/138. -/
theorem cell13_arrivals :
    iter 176 27388571410 = 1 ∧ iter 138 246497142689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27388571410 ↔ P 246497142689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27388571410 = iter 175 246497142689 := by
  decide +kernel
/-- Cell 14 at j = 2902: u = 11427 + 2902*32768 = 95104163, B = 54779997970, arrivals 177/253. -/
theorem cell14_arrivals :
    iter 177 54779997970 = 1 ∧ iter 253 493019981729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54779997970 ↔ P 493019981729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 252, value 2. -/
theorem cell14_meet : iter 252 54779997970 = iter 252 493019981729 := by
  decide +kernel
/-- Cell 16 at j = 2902: u = 27811 + 2902*131072 = 380398755, B = 219109682962, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 219109682962 = 1 ∧ iter 179 1971987146657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219109682962 ↔ P 1971987146657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 157, value 533. -/
theorem cell16_meet : iter 157 219109682962 = iter 157 1971987146657 := by
  decide +kernel
/-- Cell 17 at j = 2902: u = 224419 + 2902*262144 = 760966307, B = 438316592914, arrivals 199/199. -/
theorem cell17_arrivals :
    iter 199 438316592914 = 1 ∧ iter 199 3944849336225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438316592914 ↔ P 3944849336225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 3482840. -/
theorem cell17_meet : iter 74 438316592914 = iter 74 3944849336225 := by
  decide +kernel
/-- Cell 18 at j = 2902: u = 93347 + 2902*524288 = 1521577123, B = 876428422930, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 876428422930 = 1 ∧ iter 181 7887855806369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876428422930 ↔ P 7887855806369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 533. -/
theorem cell18_meet : iter 159 876428422930 = iter 159 7887855806369 := by
  decide +kernel
/-- Cell 28 at j = 2902: u = 409824419 + 2902*452984832 = 1314971806883, B = 757423760764690, arrivals 148/186. -/
theorem cell28_arrivals :
    iter 148 757423760764690 = 1 ∧ iter 186 6816813846882209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757423760764690 ↔ P 6816813846882209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 185, value 2. -/
theorem cell28_meet : iter 185 757423760764690 = iter 185 6816813846882209 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2902: [2, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13376530 ≠ iter k 120388769 ∧
    iter k 3423432466 ≠ iter k 30810892193 ∧
    iter k 13697576722 ≠ iter k 123278190497 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2902
