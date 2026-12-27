set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3424.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3424, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3424 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3424.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3424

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










/-- Cell 0 at j = 3424: u = 0 + 3424*2 = 6848, B = 3944530, arrivals 122/130. -/
theorem cell0_arrivals :
    iter 122 3944530 = 1 ∧ iter 130 35500769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3944530 ↔ P 35500769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 3944530 = iter 129 35500769 := by
  decide +kernel
/-- Cell 1 at j = 3424: u = 1 + 3424*4 = 13697, B = 7889554, arrivals 115/123. -/
theorem cell1_arrivals :
    iter 115 7889554 = 1 ∧ iter 123 71005985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7889554 ↔ P 71005985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7889554 = iter 122 71005985 := by
  decide +kernel
/-- Cell 2 at j = 3424: u = 7 + 3424*8 = 27399, B = 15781906, arrivals 100/170. -/
theorem cell2_arrivals :
    iter 100 15781906 = 1 ∧ iter 170 142037153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15781906 ↔ P 142037153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 15781906 = iter 169 142037153 := by
  decide +kernel
/-- Cell 3 at j = 3424: u = 11 + 3424*16 = 54795, B = 31562002, arrivals 136/133. -/
theorem cell3_arrivals :
    iter 136 31562002 = 1 ∧ iter 133 284058017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31562002 ↔ P 284058017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31562002 ≠ iter k 284058017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3424: u = 19 + 3424*32 = 109587, B = 63122194, arrivals 191/191. -/
theorem cell4_arrivals :
    iter 191 63122194 = 1 ∧ iter 191 568099745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63122194 ↔ P 568099745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 150131. -/
theorem cell4_meet : iter 42 63122194 = iter 42 568099745 := by
  decide +kernel
/-- Cell 5 at j = 3424: u = 3 + 3424*64 = 219139, B = 126224146, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 126224146 = 1 ∧ iter 135 1136017313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126224146 ↔ P 1136017313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 21324377. -/
theorem cell5_meet : iter 20 126224146 = iter 20 1136017313 := by
  decide +kernel
/-- Cell 6 at j = 3424: u = 99 + 3424*128 = 438371, B = 252501778, arrivals 188/193. -/
theorem cell6_arrivals :
    iter 188 252501778 = 1 ∧ iter 193 2272516001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252501778 ↔ P 2272516001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 252501778 ≠ iter k 2272516001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3424: u = 35 + 3424*256 = 876579, B = 504909586, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 504909586 = 1 ∧ iter 105 4544186273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504909586 ↔ P 4544186273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50547971. -/
theorem cell7_meet : iter 16 504909586 = iter 16 4544186273 := by
  decide +kernel
/-- Cell 8 at j = 3424: u = 419 + 3424*512 = 1753507, B = 1010020114, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1010020114 = 1 ∧ iter 195 9090181025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010020114 ↔ P 9090181025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 75837044. -/
theorem cell8_meet : iter 18 1010020114 = iter 18 9090181025 := by
  decide +kernel
/-- Cell 9 at j = 3424: u = 675 + 3424*1024 = 3506851, B = 2019946258, arrivals 158/107. -/
theorem cell9_arrivals :
    iter 158 2019946258 = 1 ∧ iter 107 18179516321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2019946258 ↔ P 18179516321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2019946258 ≠ iter k 18179516321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3424: u = 163 + 3424*2048 = 7012515, B = 4039208722, arrivals 124/216. -/
theorem cell10_arrivals :
    iter 124 4039208722 = 1 ∧ iter 216 36352878497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4039208722 ↔ P 36352878497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 4039208722 = iter 215 36352878497 := by
  decide +kernel
/-- Cell 11 at j = 3424: u = 1187 + 3424*4096 = 14025891, B = 8078913298, arrivals 160/152. -/
theorem cell11_arrivals :
    iter 160 8078913298 = 1 ∧ iter 152 72710219681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8078913298 ↔ P 72710219681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8078913298 = iter 159 72710219681 := by
  decide +kernel
/-- Cell 12 at j = 3424: u = 7331 + 3424*8192 = 28056739, B = 16160681746, arrivals 199/110. -/
theorem cell12_arrivals :
    iter 199 16160681746 = 1 ∧ iter 110 145446135713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16160681746 ↔ P 145446135713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16160681746 ≠ iter k 145446135713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3424: u = 3235 + 3424*16384 = 56102051, B = 32314781458, arrivals 200/265. -/
theorem cell13_arrivals :
    iter 200 32314781458 = 1 ∧ iter 265 290833033121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32314781458 ↔ P 290833033121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32314781458 ≠ iter k 290833033121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3424: u = 11427 + 3424*32768 = 112209059, B = 64632418066, arrivals 212/220. -/
theorem cell14_arrivals :
    iter 212 64632418066 = 1 ∧ iter 220 581691762593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64632418066 ↔ P 581691762593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 64632418066 = iter 219 581691762593 := by
  decide +kernel
/-- Cell 16 at j = 3424: u = 27811 + 3424*131072 = 448818339, B = 258519363346, arrivals 203/149. -/
theorem cell16_arrivals :
    iter 203 258519363346 = 1 ∧ iter 149 2326674270113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258519363346 ↔ P 2326674270113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 258519363346 = iter 202 2326674270113 := by
  decide +kernel
/-- Cell 17 at j = 3424: u = 224419 + 3424*262144 = 897805475, B = 517135953682, arrivals 204/204. -/
theorem cell17_arrivals :
    iter 204 517135953682 = 1 ∧ iter 204 4654223583137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517135953682 ↔ P 4654223583137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 2280278. -/
theorem cell17_meet : iter 59 517135953682 = iter 59 4654223583137 := by
  decide +kernel
/-- Cell 18 at j = 3424: u = 93347 + 3424*524288 = 1795255459, B = 1034067144466, arrivals 151/148. -/
theorem cell18_arrivals :
    iter 151 1034067144466 = 1 ∧ iter 148 9306604300193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034067144466 ↔ P 9306604300193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1034067144466 ≠ iter k 9306604300193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3424: u = 409824419 + 3424*452984832 = 1551429889187, B = 893623616171794, arrivals 229/205. -/
theorem cell28_arrivals :
    iter 229 893623616171794 = 1 ∧ iter 205 8042612545546145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893623616171794 ↔ P 8042612545546145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 893623616171794 = iter 228 8042612545546145 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3424: [3, 6, 9, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31562002 ≠ iter k 284058017 ∧
    iter k 252501778 ≠ iter k 2272516001 ∧
    iter k 2019946258 ≠ iter k 18179516321 ∧
    iter k 16160681746 ≠ iter k 145446135713 ∧
    iter k 32314781458 ≠ iter k 290833033121 ∧
    iter k 1034067144466 ≠ iter k 9306604300193 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3424
