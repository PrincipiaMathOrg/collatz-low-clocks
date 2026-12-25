set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1685.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1685, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1685 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1685.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1685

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










/-- Cell 0 at j = 1685: u = 0 + 1685*2 = 3370, B = 1941202, arrivals 64/186. -/
theorem cell0_arrivals :
    iter 64 1941202 = 1 ∧ iter 186 17470817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1941202 ↔ P 17470817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 185, value 2. -/
theorem cell0_meet : iter 185 1941202 = iter 185 17470817 := by
  decide +kernel
/-- Cell 1 at j = 1685: u = 1 + 1685*4 = 6741, B = 3882898, arrivals 114/114. -/
theorem cell1_arrivals :
    iter 114 3882898 = 1 ∧ iter 114 34946081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3882898 ↔ P 34946081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 147764. -/
theorem cell1_meet : iter 38 3882898 = iter 38 34946081 := by
  decide +kernel
/-- Cell 2 at j = 1685: u = 7 + 1685*8 = 13487, B = 7768594, arrivals 180/69. -/
theorem cell2_arrivals :
    iter 180 7768594 = 1 ∧ iter 69 69917345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7768594 ↔ P 69917345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7768594 ≠ iter k 69917345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1685: u = 11 + 1685*16 = 26971, B = 15535378, arrivals 143/143. -/
theorem cell3_arrivals :
    iter 143 15535378 = 1 ∧ iter 143 139818401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15535378 ↔ P 139818401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 328070. -/
theorem cell3_meet : iter 23 15535378 = iter 23 139818401 := by
  decide +kernel
/-- Cell 4 at j = 1685: u = 19 + 1685*32 = 53939, B = 31068946, arrivals 71/98. -/
theorem cell4_arrivals :
    iter 71 31068946 = 1 ∧ iter 98 279620513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31068946 ↔ P 279620513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31068946 ≠ iter k 279620513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1685: u = 3 + 1685*64 = 107843, B = 62117650, arrivals 99/121. -/
theorem cell5_arrivals :
    iter 99 62117650 = 1 ∧ iter 121 559058849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62117650 ↔ P 559058849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 120, value 2. -/
theorem cell5_meet : iter 120 62117650 = iter 120 559058849 := by
  decide +kernel
/-- Cell 6 at j = 1685: u = 99 + 1685*128 = 215779, B = 124288786, arrivals 146/192. -/
theorem cell6_arrivals :
    iter 146 124288786 = 1 ∧ iter 192 1118599073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124288786 ↔ P 1118599073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 124288786 = iter 191 1118599073 := by
  decide +kernel
/-- Cell 7 at j = 1685: u = 35 + 1685*256 = 431395, B = 248483602, arrivals 101/120. -/
theorem cell7_arrivals :
    iter 101 248483602 = 1 ∧ iter 120 2236352417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248483602 ↔ P 2236352417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 248483602 ≠ iter k 2236352417 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1685: u = 419 + 1685*512 = 863139, B = 497168146, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 497168146 = 1 ∧ iter 124 4474513313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497168146 ↔ P 4474513313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 20997965. -/
theorem cell8_meet : iter 22 497168146 = iter 22 4474513313 := by
  decide +kernel
/-- Cell 9 at j = 1685: u = 675 + 1685*1024 = 1726115, B = 994242322, arrivals 125/111. -/
theorem cell9_arrivals :
    iter 125 994242322 = 1 ∧ iter 111 8948180897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994242322 ↔ P 8948180897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 124, value 2. -/
theorem cell9_meet : iter 124 994242322 = iter 124 8948180897 := by
  decide +kernel
/-- Cell 10 at j = 1685: u = 163 + 1685*2048 = 3451043, B = 1987800850, arrivals 196/234. -/
theorem cell10_arrivals :
    iter 196 1987800850 = 1 ∧ iter 234 17890207649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1987800850 ↔ P 17890207649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 233, value 2. -/
theorem cell10_meet : iter 233 1987800850 = iter 233 17890207649 := by
  decide +kernel
/-- Cell 11 at j = 1685: u = 1187 + 1685*4096 = 6902947, B = 3976097554, arrivals 127/124. -/
theorem cell11_arrivals :
    iter 127 3976097554 = 1 ∧ iter 124 35784877985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3976097554 ↔ P 35784877985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3976097554 ≠ iter k 35784877985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1685: u = 7331 + 1685*8192 = 13810851, B = 7955050258, arrivals 190/106. -/
theorem cell12_arrivals :
    iter 190 7955050258 = 1 ∧ iter 106 71595452321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7955050258 ↔ P 71595452321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7955050258 = iter 189 71595452321 := by
  decide +kernel
/-- Cell 13 at j = 1685: u = 3235 + 1685*16384 = 27610275, B = 15903518482, arrivals 107/164. -/
theorem cell13_arrivals :
    iter 107 15903518482 = 1 ∧ iter 164 143131666337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15903518482 ↔ P 143131666337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15903518482 ≠ iter k 143131666337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1685: u = 11427 + 1685*32768 = 55225507, B = 31809892114, arrivals 211/200. -/
theorem cell14_arrivals :
    iter 211 31809892114 = 1 ∧ iter 200 286289029025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31809892114 ↔ P 286289029025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31809892114 ≠ iter k 286289029025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1685: u = 27811 + 1685*131072 = 220884131, B = 127229259538, arrivals 110/137. -/
theorem cell16_arrivals :
    iter 110 127229259538 = 1 ∧ iter 137 1145063335841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127229259538 ↔ P 1145063335841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 127229259538 ≠ iter k 1145063335841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1685: u = 224419 + 1685*262144 = 441937059, B = 254555746066, arrivals 133/252. -/
theorem cell17_arrivals :
    iter 133 254555746066 = 1 ∧ iter 252 2291001714593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254555746066 ↔ P 2291001714593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 254555746066 ≠ iter k 2291001714593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1685: u = 93347 + 1685*524288 = 883518627, B = 508906729234, arrivals 169/307. -/
theorem cell18_arrivals :
    iter 169 508906729234 = 1 ∧ iter 307 4580160563105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508906729234 ↔ P 4580160563105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 306, value 2. -/
theorem cell18_meet : iter 306 508906729234 = iter 306 4580160563105 := by
  decide +kernel
/-- Cell 28 at j = 1685: u = 409824419 + 1685*452984832 = 763689266339, B = 439885017411346, arrivals 201/139. -/
theorem cell28_arrivals :
    iter 201 439885017411346 = 1 ∧ iter 139 3958965156702113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439885017411346 ↔ P 3958965156702113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 200, value 2. -/
theorem cell28_meet : iter 200 439885017411346 = iter 200 3958965156702113 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1685: [2, 4, 7, 11, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7768594 ≠ iter k 69917345 ∧
    iter k 31068946 ≠ iter k 279620513 ∧
    iter k 248483602 ≠ iter k 2236352417 ∧
    iter k 3976097554 ≠ iter k 35784877985 ∧
    iter k 15903518482 ≠ iter k 143131666337 ∧
    iter k 31809892114 ≠ iter k 286289029025 ∧
    iter k 127229259538 ≠ iter k 1145063335841 ∧
    iter k 254555746066 ≠ iter k 2291001714593 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1685
