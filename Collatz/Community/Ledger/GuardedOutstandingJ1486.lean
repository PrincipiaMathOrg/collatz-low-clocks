set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1486.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1486, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1486 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1486.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1486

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










/-- Cell 0 at j = 1486: u = 0 + 1486*2 = 2972, B = 1711954, arrivals 78/143. -/
theorem cell0_arrivals :
    iter 78 1711954 = 1 ∧ iter 143 15407585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1711954 ↔ P 15407585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1711954 ≠ iter k 15407585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1486: u = 1 + 1486*4 = 5945, B = 3424402, arrivals 266/144. -/
theorem cell1_arrivals :
    iter 266 3424402 = 1 ∧ iter 144 30819617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3424402 ↔ P 30819617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 265, value 2. -/
theorem cell1_meet : iter 265 3424402 = iter 265 30819617 := by
  decide +kernel
/-- Cell 2 at j = 1486: u = 7 + 1486*8 = 11895, B = 6851602, arrivals 107/107. -/
theorem cell2_arrivals :
    iter 107 6851602 = 1 ∧ iter 107 61664417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6851602 ↔ P 61664417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 85, value 524. -/
theorem cell2_meet : iter 85 6851602 = iter 85 61664417 := by
  decide +kernel
/-- Cell 3 at j = 1486: u = 11 + 1486*16 = 23787, B = 13701394, arrivals 111/154. -/
theorem cell3_arrivals :
    iter 111 13701394 = 1 ∧ iter 154 123312545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13701394 ↔ P 123312545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13701394 ≠ iter k 123312545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1486: u = 19 + 1486*32 = 47571, B = 27400978, arrivals 185/109. -/
theorem cell4_arrivals :
    iter 185 27400978 = 1 ∧ iter 109 246608801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27400978 ↔ P 246608801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 184, value 2. -/
theorem cell4_meet : iter 184 27400978 = iter 184 246608801 := by
  decide +kernel
/-- Cell 5 at j = 1486: u = 3 + 1486*64 = 95107, B = 54781714, arrivals 148/175. -/
theorem cell5_arrivals :
    iter 148 54781714 = 1 ∧ iter 175 493035425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54781714 ↔ P 493035425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54781714 ≠ iter k 493035425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1486: u = 99 + 1486*128 = 190307, B = 109616914, arrivals 92/111. -/
theorem cell6_arrivals :
    iter 92 109616914 = 1 ∧ iter 111 986552225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109616914 ↔ P 986552225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 109616914 ≠ iter k 986552225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1486: u = 35 + 1486*256 = 380451, B = 219139858, arrivals 93/77. -/
theorem cell7_arrivals :
    iter 93 219139858 = 1 ∧ iter 77 1972258721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219139858 ↔ P 1972258721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 92, value 2. -/
theorem cell7_meet : iter 92 219139858 = iter 92 1972258721 := by
  decide +kernel
/-- Cell 8 at j = 1486: u = 419 + 1486*512 = 761251, B = 438480658, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 438480658 = 1 ∧ iter 97 3946325921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438480658 ↔ P 3946325921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 49384775. -/
theorem cell8_meet : iter 19 438480658 = iter 19 3946325921 := by
  decide +kernel
/-- Cell 9 at j = 1486: u = 675 + 1486*1024 = 1522339, B = 876867346, arrivals 171/163. -/
theorem cell9_arrivals :
    iter 171 876867346 = 1 ∧ iter 163 7891806113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876867346 ↔ P 7891806113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 170, value 2. -/
theorem cell9_meet : iter 170 876867346 = iter 170 7891806113 := by
  decide +kernel
/-- Cell 10 at j = 1486: u = 163 + 1486*2048 = 3043491, B = 1753050898, arrivals 153/248. -/
theorem cell10_arrivals :
    iter 153 1753050898 = 1 ∧ iter 248 15777458081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1753050898 ↔ P 15777458081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1753050898 ≠ iter k 15777458081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1486: u = 1187 + 1486*4096 = 6087843, B = 3506597650, arrivals 154/119. -/
theorem cell11_arrivals :
    iter 154 3506597650 = 1 ∧ iter 119 31559378849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3506597650 ↔ P 31559378849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3506597650 ≠ iter k 31559378849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1486: u = 7331 + 1486*8192 = 12180643, B = 7016050450, arrivals 117/117. -/
theorem cell12_arrivals :
    iter 117 7016050450 = 1 ∧ iter 117 63144454049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7016050450 ↔ P 63144454049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 195554. -/
theorem cell12_meet : iter 50 7016050450 = iter 50 63144454049 := by
  decide +kernel
/-- Cell 13 at j = 1486: u = 3235 + 1486*16384 = 24349859, B = 14025518866, arrivals 118/194. -/
theorem cell13_arrivals :
    iter 118 14025518866 = 1 ∧ iter 194 126229669793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14025518866 ↔ P 126229669793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 14025518866 = iter 193 126229669793 := by
  decide +kernel
/-- Cell 14 at j = 1486: u = 11427 + 1486*32768 = 48704675, B = 28053892882, arrivals 138/222. -/
theorem cell14_arrivals :
    iter 138 28053892882 = 1 ∧ iter 222 252485035937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28053892882 ↔ P 252485035937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 28053892882 = iter 221 252485035937 := by
  decide +kernel
/-- Cell 16 at j = 1486: u = 27811 + 1486*131072 = 194800803, B = 112205262610, arrivals 186/124. -/
theorem cell16_arrivals :
    iter 186 112205262610 = 1 ∧ iter 124 1009847363489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112205262610 ↔ P 1009847363489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 185, value 2. -/
theorem cell16_meet : iter 185 112205262610 = iter 185 1009847363489 := by
  decide +kernel
/-- Cell 17 at j = 1486: u = 224419 + 1486*262144 = 389770403, B = 224507752210, arrivals 160/244. -/
theorem cell17_arrivals :
    iter 160 224507752210 = 1 ∧ iter 244 2020569769889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224507752210 ↔ P 2020569769889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 243, value 2. -/
theorem cell17_meet : iter 243 224507752210 = iter 243 2020569769889 := by
  decide +kernel
/-- Cell 18 at j = 1486: u = 93347 + 1486*524288 = 779185315, B = 448810741522, arrivals 180/199. -/
theorem cell18_arrivals :
    iter 180 448810741522 = 1 ∧ iter 199 4039296673697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448810741522 ↔ P 4039296673697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 448810741522 ≠ iter k 4039296673697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1486: u = 409824419 + 1486*452984832 = 673545284771, B = 387962084028178, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 387962084028178 = 1 ∧ iter 161 3491658756253601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387962084028178 ↔ P 3491658756253601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 77943464858. -/
theorem cell28_meet : iter 63 387962084028178 = iter 63 3491658756253601 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1486: [0, 3, 5, 6, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1711954 ≠ iter k 15407585 ∧
    iter k 13701394 ≠ iter k 123312545 ∧
    iter k 54781714 ≠ iter k 493035425 ∧
    iter k 109616914 ≠ iter k 986552225 ∧
    iter k 1753050898 ≠ iter k 15777458081 ∧
    iter k 3506597650 ≠ iter k 31559378849 ∧
    iter k 448810741522 ≠ iter k 4039296673697 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1486
