set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1581.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1581, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1581 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1581.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1581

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










/-- Cell 0 at j = 1581: u = 0 + 1581*2 = 3162, B = 1821394, arrivals 105/124. -/
theorem cell0_arrivals :
    iter 105 1821394 = 1 ∧ iter 124 16392545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1821394 ↔ P 16392545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1821394 ≠ iter k 16392545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1581: u = 1 + 1581*4 = 6325, B = 3643282, arrivals 144/133. -/
theorem cell1_arrivals :
    iter 144 3643282 = 1 ∧ iter 133 32789537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3643282 ↔ P 32789537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3643282 ≠ iter k 32789537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1581: u = 7 + 1581*8 = 12655, B = 7289362, arrivals 45/172. -/
theorem cell2_arrivals :
    iter 45 7289362 = 1 ∧ iter 172 65604257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7289362 ↔ P 65604257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7289362 ≠ iter k 65604257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1581: u = 11 + 1581*16 = 25307, B = 14576914, arrivals 135/135. -/
theorem cell3_arrivals :
    iter 135 14576914 = 1 ∧ iter 135 131192225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14576914 ↔ P 131192225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 3251. -/
theorem cell3_meet : iter 47 14576914 = iter 47 131192225 := by
  decide +kernel
/-- Cell 4 at j = 1581: u = 19 + 1581*32 = 50611, B = 29152018, arrivals 147/109. -/
theorem cell4_arrivals :
    iter 147 29152018 = 1 ∧ iter 109 262368161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29152018 ↔ P 262368161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 29152018 = iter 146 262368161 := by
  decide +kernel
/-- Cell 5 at j = 1581: u = 3 + 1581*64 = 101187, B = 58283794, arrivals 175/132. -/
theorem cell5_arrivals :
    iter 175 58283794 = 1 ∧ iter 132 524554145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58283794 ↔ P 524554145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58283794 ≠ iter k 524554145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1581: u = 99 + 1581*128 = 202467, B = 116621074, arrivals 176/184. -/
theorem cell6_arrivals :
    iter 176 116621074 = 1 ∧ iter 184 1049589665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116621074 ↔ P 1049589665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 183, value 2. -/
theorem cell6_meet : iter 183 116621074 = iter 183 1049589665 := by
  decide +kernel
/-- Cell 7 at j = 1581: u = 35 + 1581*256 = 404771, B = 233148178, arrivals 131/150. -/
theorem cell7_arrivals :
    iter 131 233148178 = 1 ∧ iter 150 2098333601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233148178 ↔ P 2098333601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 233148178 ≠ iter k 2098333601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1581: u = 419 + 1581*512 = 809891, B = 466497298, arrivals 132/224. -/
theorem cell8_arrivals :
    iter 132 466497298 = 1 ∧ iter 224 4198475681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466497298 ↔ P 4198475681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 223, value 2. -/
theorem cell8_meet : iter 223 466497298 = iter 223 4198475681 := by
  decide +kernel
/-- Cell 9 at j = 1581: u = 675 + 1581*1024 = 1619619, B = 932900626, arrivals 133/136. -/
theorem cell9_arrivals :
    iter 133 932900626 = 1 ∧ iter 136 8396105633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932900626 ↔ P 8396105633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 932900626 ≠ iter k 8396105633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1581: u = 163 + 1581*2048 = 3238051, B = 1865117458, arrivals 134/180. -/
theorem cell10_arrivals :
    iter 134 1865117458 = 1 ∧ iter 180 16786057121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1865117458 ↔ P 16786057121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 1865117458 = iter 179 16786057121 := by
  decide +kernel
/-- Cell 11 at j = 1581: u = 1187 + 1581*4096 = 6476963, B = 3730730770, arrivals 143/181. -/
theorem cell11_arrivals :
    iter 143 3730730770 = 1 ∧ iter 181 33576576929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3730730770 ↔ P 33576576929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3730730770 = iter 180 33576576929 := by
  decide +kernel
/-- Cell 12 at j = 1581: u = 7331 + 1581*8192 = 12958883, B = 7464316690, arrivals 182/228. -/
theorem cell12_arrivals :
    iter 182 7464316690 = 1 ∧ iter 228 67178850209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7464316690 ↔ P 67178850209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 227, value 2. -/
theorem cell12_meet : iter 227 7464316690 = iter 227 67178850209 := by
  decide +kernel
/-- Cell 13 at j = 1581: u = 3235 + 1581*16384 = 25906339, B = 14922051346, arrivals 202/156. -/
theorem cell13_arrivals :
    iter 202 14922051346 = 1 ∧ iter 156 134298462113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14922051346 ↔ P 134298462113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 14922051346 = iter 201 134298462113 := by
  decide +kernel
/-- Cell 14 at j = 1581: u = 11427 + 1581*32768 = 51817635, B = 29846957842, arrivals 127/141. -/
theorem cell14_arrivals :
    iter 127 29846957842 = 1 ∧ iter 141 268622620577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29846957842 ↔ P 268622620577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 140, value 2. -/
theorem cell14_meet : iter 140 29846957842 = iter 140 268622620577 := by
  decide +kernel
/-- Cell 16 at j = 1581: u = 27811 + 1581*131072 = 207252643, B = 119377522450, arrivals 148/159. -/
theorem cell16_arrivals :
    iter 148 119377522450 = 1 ∧ iter 159 1074397702049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119377522450 ↔ P 1074397702049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 119377522450 ≠ iter k 1074397702049 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1581: u = 224419 + 1581*262144 = 414674083, B = 238852271890, arrivals 160/176. -/
theorem cell17_arrivals :
    iter 160 238852271890 = 1 ∧ iter 176 2149670447009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238852271890 ↔ P 2149670447009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 238852271890 = iter 175 2149670447009 := by
  decide +kernel
/-- Cell 18 at j = 1581: u = 93347 + 1581*524288 = 828992675, B = 477499780882, arrivals 188/180. -/
theorem cell18_arrivals :
    iter 188 477499780882 = 1 ∧ iter 180 4297498027937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477499780882 ↔ P 4297498027937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 187, value 2. -/
theorem cell18_meet : iter 187 477499780882 = iter 187 4297498027937 := by
  decide +kernel
/-- Cell 28 at j = 1581: u = 409824419 + 1581*452984832 = 716578843811, B = 412749414035218, arrivals 239/234. -/
theorem cell28_arrivals :
    iter 239 412749414035218 = 1 ∧ iter 234 3714744726316961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412749414035218 ↔ P 3714744726316961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 412749414035218 ≠ iter k 3714744726316961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1581: [0, 1, 2, 5, 7, 9, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1821394 ≠ iter k 16392545 ∧
    iter k 3643282 ≠ iter k 32789537 ∧
    iter k 7289362 ≠ iter k 65604257 ∧
    iter k 58283794 ≠ iter k 524554145 ∧
    iter k 233148178 ≠ iter k 2098333601 ∧
    iter k 932900626 ≠ iter k 8396105633 ∧
    iter k 119377522450 ≠ iter k 1074397702049 ∧
    iter k 412749414035218 ≠ iter k 3714744726316961 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1581
