set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2382.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2382, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2382 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2382.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2382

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










/-- Cell 0 at j = 2382: u = 0 + 2382*2 = 4764, B = 2744146, arrivals 139/93. -/
theorem cell0_arrivals :
    iter 139 2744146 = 1 ∧ iter 93 24697313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2744146 ↔ P 24697313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 2744146 = iter 138 24697313 := by
  decide +kernel
/-- Cell 1 at j = 2382: u = 1 + 2382*4 = 9529, B = 5488786, arrivals 113/113. -/
theorem cell1_arrivals :
    iter 113 5488786 = 1 ∧ iter 113 49399073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5488786 ↔ P 49399073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 11. -/
theorem cell1_meet : iter 103 5488786 = iter 103 49399073 := by
  decide +kernel
/-- Cell 2 at j = 2382: u = 7 + 2382*8 = 19063, B = 10980370, arrivals 152/114. -/
theorem cell2_arrivals :
    iter 152 10980370 = 1 ∧ iter 114 98823329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10980370 ↔ P 98823329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10980370 = iter 151 98823329 := by
  decide +kernel
/-- Cell 3 at j = 2382: u = 11 + 2382*16 = 38123, B = 21958930, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 21958930 = 1 ∧ iter 134 197630369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21958930 ↔ P 197630369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 1485578. -/
theorem cell3_meet : iter 34 21958930 = iter 34 197630369 := by
  decide +kernel
/-- Cell 4 at j = 2382: u = 19 + 2382*32 = 76243, B = 43916050, arrivals 154/154. -/
theorem cell4_arrivals :
    iter 154 43916050 = 1 ∧ iter 154 395244449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43916050 ↔ P 395244449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 52226. -/
theorem cell4_meet : iter 43 43916050 = iter 43 395244449 := by
  decide +kernel
/-- Cell 5 at j = 2382: u = 3 + 2382*64 = 152451, B = 87811858, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 87811858 = 1 ∧ iter 117 790306721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87811858 ↔ P 790306721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 57, value 1129079. -/
theorem cell5_meet : iter 57 87811858 = iter 57 790306721 := by
  decide +kernel
/-- Cell 6 at j = 2382: u = 99 + 2382*128 = 304995, B = 175677202, arrivals 156/164. -/
theorem cell6_arrivals :
    iter 156 175677202 = 1 ∧ iter 164 1581094817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175677202 ↔ P 1581094817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 175677202 = iter 163 1581094817 := by
  decide +kernel
/-- Cell 7 at j = 2382: u = 35 + 2382*256 = 609827, B = 351260434, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 351260434 = 1 ∧ iter 103 3161343905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351260434 ↔ P 3161343905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 4945178. -/
theorem cell7_meet : iter 22 351260434 = iter 22 3161343905 := by
  decide +kernel
/-- Cell 8 at j = 2382: u = 419 + 2382*512 = 1220003, B = 702721810, arrivals 242/242. -/
theorem cell8_arrivals :
    iter 242 702721810 = 1 ∧ iter 242 6324496289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702721810 ↔ P 6324496289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 79145471. -/
theorem cell8_meet : iter 19 702721810 = iter 19 6324496289 := by
  decide +kernel
/-- Cell 9 at j = 2382: u = 675 + 2382*1024 = 2439843, B = 1405349650, arrivals 186/102. -/
theorem cell9_arrivals :
    iter 186 1405349650 = 1 ∧ iter 102 12648146849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1405349650 ↔ P 12648146849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 1405349650 = iter 185 12648146849 := by
  decide +kernel
/-- Cell 10 at j = 2382: u = 163 + 2382*2048 = 4878499, B = 2810015506, arrivals 179/187. -/
theorem cell10_arrivals :
    iter 179 2810015506 = 1 ∧ iter 187 25290139553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2810015506 ↔ P 25290139553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2810015506 = iter 186 25290139553 := by
  decide +kernel
/-- Cell 11 at j = 2382: u = 1187 + 2382*4096 = 9757859, B = 5620526866, arrivals 69/123. -/
theorem cell11_arrivals :
    iter 69 5620526866 = 1 ∧ iter 123 50584741793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5620526866 ↔ P 50584741793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 2. -/
theorem cell11_meet : iter 122 5620526866 = iter 122 50584741793 := by
  decide +kernel
/-- Cell 12 at j = 2382: u = 7331 + 2382*8192 = 19520675, B = 11243908882, arrivals 162/154. -/
theorem cell12_arrivals :
    iter 162 11243908882 = 1 ∧ iter 154 101195179937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11243908882 ↔ P 101195179937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 11243908882 = iter 161 101195179937 := by
  decide +kernel
/-- Cell 13 at j = 2382: u = 3235 + 2382*16384 = 39029923, B = 22481235730, arrivals 106/106. -/
theorem cell13_arrivals :
    iter 106 22481235730 = 1 ∧ iter 106 202331121569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22481235730 ↔ P 202331121569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 126742691. -/
theorem cell13_meet : iter 36 22481235730 = iter 36 202331121569 := by
  decide +kernel
/-- Cell 14 at j = 2382: u = 11427 + 2382*32768 = 78064803, B = 44965326610, arrivals 145/191. -/
theorem cell14_arrivals :
    iter 145 44965326610 = 1 ∧ iter 191 404687939489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44965326610 ↔ P 404687939489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 44965326610 = iter 190 404687939489 := by
  decide +kernel
/-- Cell 16 at j = 2382: u = 27811 + 2382*131072 = 312241315, B = 179850997522, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 179850997522 = 1 ∧ iter 128 1618658977697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179850997522 ↔ P 1618658977697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 26734952. -/
theorem cell16_meet : iter 46 179850997522 = iter 46 1618658977697 := by
  decide +kernel
/-- Cell 17 at j = 2382: u = 224419 + 2382*262144 = 624651427, B = 359799222034, arrivals 167/129. -/
theorem cell17_arrivals :
    iter 167 359799222034 = 1 ∧ iter 129 3238192998305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359799222034 ↔ P 3238192998305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 359799222034 = iter 166 3238192998305 := by
  decide +kernel
/-- Cell 18 at j = 2382: u = 93347 + 2382*524288 = 1248947363, B = 719393681170, arrivals 130/187. -/
theorem cell18_arrivals :
    iter 130 719393681170 = 1 ∧ iter 187 6474543130529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719393681170 ↔ P 6474543130529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 719393681170 ≠ iter k 6474543130529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2382: u = 409824419 + 2382*452984832 = 1079419694243, B = 621745743884050, arrivals 303/173. -/
theorem cell28_arrivals :
    iter 303 621745743884050 = 1 ∧ iter 173 5595711694956449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621745743884050 ↔ P 5595711694956449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 302, value 2. -/
theorem cell28_meet : iter 302 621745743884050 = iter 302 5595711694956449 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 2382: [18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 719393681170 ≠ iter k 6474543130529 :=
  cell18_never_meet k

end GuardedOutstandingJ2382
