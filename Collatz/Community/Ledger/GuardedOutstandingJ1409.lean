set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1409.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1409, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1409 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1409.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1409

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










/-- Cell 0 at j = 1409: u = 0 + 1409*2 = 2818, B = 1623250, arrivals 130/116. -/
theorem cell0_arrivals :
    iter 130 1623250 = 1 ∧ iter 116 14609249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1623250 ↔ P 14609249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1623250 = iter 129 14609249 := by
  decide +kernel
/-- Cell 1 at j = 1409: u = 1 + 1409*4 = 5637, B = 3246994, arrivals 136/136. -/
theorem cell1_arrivals :
    iter 136 3246994 = 1 ∧ iter 136 29222945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3246994 ↔ P 29222945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 20. -/
theorem cell1_meet : iter 130 3246994 = iter 130 29222945 := by
  decide +kernel
/-- Cell 2 at j = 1409: u = 7 + 1409*8 = 11279, B = 6496786, arrivals 110/129. -/
theorem cell2_arrivals :
    iter 110 6496786 = 1 ∧ iter 129 58471073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6496786 ↔ P 58471073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6496786 ≠ iter k 58471073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1409: u = 11 + 1409*16 = 22555, B = 12991762, arrivals 138/100. -/
theorem cell3_arrivals :
    iter 138 12991762 = 1 ∧ iter 100 116925857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12991762 ↔ P 116925857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 12991762 = iter 137 116925857 := by
  decide +kernel
/-- Cell 4 at j = 1409: u = 19 + 1409*32 = 45107, B = 25981714, arrivals 120/139. -/
theorem cell4_arrivals :
    iter 120 25981714 = 1 ∧ iter 139 233835425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25981714 ↔ P 233835425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25981714 ≠ iter k 233835425 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1409: u = 3 + 1409*64 = 90179, B = 51943186, arrivals 102/86. -/
theorem cell5_arrivals :
    iter 102 51943186 = 1 ∧ iter 86 467488673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51943186 ↔ P 467488673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 2. -/
theorem cell5_meet : iter 101 51943186 = iter 101 467488673 := by
  decide +kernel
/-- Cell 6 at j = 1409: u = 99 + 1409*128 = 180451, B = 103939858, arrivals 141/122. -/
theorem cell6_arrivals :
    iter 141 103939858 = 1 ∧ iter 122 935458721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103939858 ↔ P 935458721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 103939858 ≠ iter k 935458721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1409: u = 35 + 1409*256 = 360739, B = 207785746, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 207785746 = 1 ∧ iter 137 1870071713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207785746 ↔ P 1870071713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 31203056. -/
theorem cell7_meet : iter 17 207785746 = iter 17 1870071713 := by
  decide +kernel
/-- Cell 8 at j = 1409: u = 419 + 1409*512 = 721827, B = 415772434, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 415772434 = 1 ∧ iter 105 3741951905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415772434 ↔ P 3741951905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 16895891. -/
theorem cell8_meet : iter 49 415772434 = iter 49 3741951905 := by
  decide +kernel
/-- Cell 9 at j = 1409: u = 675 + 1409*1024 = 1443491, B = 831450898, arrivals 125/144. -/
theorem cell9_arrivals :
    iter 125 831450898 = 1 ∧ iter 144 7483058081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831450898 ↔ P 7483058081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 831450898 ≠ iter k 7483058081 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1409: u = 163 + 1409*2048 = 2885795, B = 1662218002, arrivals 107/248. -/
theorem cell10_arrivals :
    iter 107 1662218002 = 1 ∧ iter 248 14959962017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1662218002 ↔ P 14959962017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1662218002 ≠ iter k 14959962017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1409: u = 1187 + 1409*4096 = 5772451, B = 3324931858, arrivals 127/141. -/
theorem cell11_arrivals :
    iter 127 3324931858 = 1 ∧ iter 141 29924386721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3324931858 ↔ P 29924386721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 3324931858 = iter 140 29924386721 := by
  decide +kernel
/-- Cell 12 at j = 1409: u = 7331 + 1409*8192 = 11549859, B = 6652718866, arrivals 242/185. -/
theorem cell12_arrivals :
    iter 242 6652718866 = 1 ∧ iter 185 59874469793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6652718866 ↔ P 59874469793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6652718866 ≠ iter k 59874469793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1409: u = 3235 + 1409*16384 = 23088291, B = 13298855698, arrivals 110/159. -/
theorem cell13_arrivals :
    iter 110 13298855698 = 1 ∧ iter 159 119689701281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13298855698 ↔ P 119689701281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13298855698 ≠ iter k 119689701281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1409: u = 11427 + 1409*32768 = 46181539, B = 26600566546, arrivals 130/111. -/
theorem cell14_arrivals :
    iter 130 26600566546 = 1 ∧ iter 111 239405098913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26600566546 ↔ P 239405098913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26600566546 ≠ iter k 239405098913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1409: u = 27811 + 1409*131072 = 184708259, B = 106391957266, arrivals 178/178. -/
theorem cell16_arrivals :
    iter 178 106391957266 = 1 ∧ iter 178 957527615393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106391957266 ↔ P 957527615393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 84, value 66872. -/
theorem cell16_meet : iter 84 106391957266 = iter 84 957527615393 := by
  decide +kernel
/-- Cell 17 at j = 1409: u = 224419 + 1409*262144 = 369585315, B = 212881141522, arrivals 133/236. -/
theorem cell17_arrivals :
    iter 133 212881141522 = 1 ∧ iter 236 1915930273697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212881141522 ↔ P 1915930273697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 212881141522 ≠ iter k 1915930273697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1409: u = 93347 + 1409*524288 = 738815139, B = 425557520146, arrivals 115/264. -/
theorem cell18_arrivals :
    iter 115 425557520146 = 1 ∧ iter 264 3830017681313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425557520146 ↔ P 3830017681313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 425557520146 ≠ iter k 3830017681313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1409: u = 409824419 + 1409*452984832 = 638665452707, B = 367871300759314, arrivals 196/280. -/
theorem cell28_arrivals :
    iter 196 367871300759314 = 1 ∧ iter 280 3310841706833825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367871300759314 ↔ P 3310841706833825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 279, value 2. -/
theorem cell28_meet : iter 279 367871300759314 = iter 279 3310841706833825 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1409: [2, 4, 6, 9, 10, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6496786 ≠ iter k 58471073 ∧
    iter k 25981714 ≠ iter k 233835425 ∧
    iter k 103939858 ≠ iter k 935458721 ∧
    iter k 831450898 ≠ iter k 7483058081 ∧
    iter k 1662218002 ≠ iter k 14959962017 ∧
    iter k 6652718866 ≠ iter k 59874469793 ∧
    iter k 13298855698 ≠ iter k 119689701281 ∧
    iter k 26600566546 ≠ iter k 239405098913 ∧
    iter k 212881141522 ≠ iter k 1915930273697 ∧
    iter k 425557520146 ≠ iter k 3830017681313 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1409
