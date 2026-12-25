set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 952.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 952, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 952 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 952.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ952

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










/-- Cell 0 at j = 952: u = 0 + 952*2 = 1904, B = 1096786, arrivals 117/174. -/
theorem cell0_arrivals :
    iter 117 1096786 = 1 ∧ iter 174 9871073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096786 ↔ P 9871073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1096786 ≠ iter k 9871073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 952: u = 1 + 952*4 = 3809, B = 2194066, arrivals 99/99. -/
theorem cell1_arrivals :
    iter 99 2194066 = 1 ∧ iter 99 19746593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2194066 ↔ P 19746593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 236. -/
theorem cell1_meet : iter 75 2194066 = iter 75 19746593 := by
  decide +kernel
/-- Cell 2 at j = 952: u = 7 + 952*8 = 7623, B = 4390930, arrivals 84/176. -/
theorem cell2_arrivals :
    iter 84 4390930 = 1 ∧ iter 176 39518369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4390930 ↔ P 39518369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 4390930 = iter 175 39518369 := by
  decide +kernel
/-- Cell 3 at j = 952: u = 11 + 952*16 = 15243, B = 8780050, arrivals 115/101. -/
theorem cell3_arrivals :
    iter 115 8780050 = 1 ∧ iter 101 79020449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8780050 ↔ P 79020449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 8780050 = iter 114 79020449 := by
  decide +kernel
/-- Cell 4 at j = 952: u = 19 + 952*32 = 30483, B = 17558290, arrivals 83/102. -/
theorem cell4_arrivals :
    iter 83 17558290 = 1 ∧ iter 102 158024609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17558290 ↔ P 158024609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17558290 ≠ iter k 158024609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 952: u = 3 + 952*64 = 60931, B = 35096338, arrivals 160/141. -/
theorem cell5_arrivals :
    iter 160 35096338 = 1 ∧ iter 141 315867041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35096338 ↔ P 315867041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35096338 ≠ iter k 315867041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 952: u = 99 + 952*128 = 121955, B = 70246162, arrivals 218/218. -/
theorem cell6_arrivals :
    iter 218 70246162 = 1 ∧ iter 218 632215457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70246162 ↔ P 632215457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 148511. -/
theorem cell6_meet : iter 39 70246162 = iter 39 632215457 := by
  decide +kernel
/-- Cell 7 at j = 952: u = 35 + 952*256 = 243747, B = 140398354, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 140398354 = 1 ∧ iter 86 1263585185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140398354 ↔ P 1263585185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14055689. -/
theorem cell7_meet : iter 16 140398354 = iter 16 1263585185 := by
  decide +kernel
/-- Cell 8 at j = 952: u = 419 + 952*512 = 487843, B = 280997650, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 280997650 = 1 ∧ iter 152 2528978849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280997650 ↔ P 2528978849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 21098621. -/
theorem cell8_meet : iter 18 280997650 = iter 18 2528978849 := by
  decide +kernel
/-- Cell 9 at j = 952: u = 675 + 952*1024 = 975523, B = 561901330, arrivals 72/137. -/
theorem cell9_arrivals :
    iter 72 561901330 = 1 ∧ iter 137 5057111969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561901330 ↔ P 5057111969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 561901330 ≠ iter k 5057111969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 952: u = 163 + 952*2048 = 1949859, B = 1123118866, arrivals 146/230. -/
theorem cell10_arrivals :
    iter 146 1123118866 = 1 ∧ iter 230 10108069793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123118866 ↔ P 10108069793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 229, value 2. -/
theorem cell10_meet : iter 229 1123118866 = iter 229 10108069793 := by
  decide +kernel
/-- Cell 11 at j = 952: u = 1187 + 952*4096 = 3900579, B = 2246733586, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 2246733586 = 1 ∧ iter 185 20220602273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2246733586 ↔ P 20220602273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 72, value 1928063. -/
theorem cell11_meet : iter 72 2246733586 = iter 72 20220602273 := by
  decide +kernel
/-- Cell 12 at j = 952: u = 7331 + 952*8192 = 7806115, B = 4496322322, arrivals 110/110. -/
theorem cell12_arrivals :
    iter 110 4496322322 = 1 ∧ iter 110 40466900897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4496322322 ↔ P 40466900897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 78, value 2234. -/
theorem cell12_meet : iter 78 4496322322 = iter 78 40466900897 := by
  decide +kernel
/-- Cell 13 at j = 952: u = 3235 + 952*16384 = 15600803, B = 8986062610, arrivals 92/233. -/
theorem cell13_arrivals :
    iter 92 8986062610 = 1 ∧ iter 233 80874563489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8986062610 ↔ P 80874563489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8986062610 ≠ iter k 80874563489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 952: u = 11427 + 952*32768 = 31206563, B = 17974980370, arrivals 112/253. -/
theorem cell14_arrivals :
    iter 112 17974980370 = 1 ∧ iter 253 161774823329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17974980370 ↔ P 161774823329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17974980370 ≠ iter k 161774823329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 952: u = 27811 + 952*131072 = 124808355, B = 71889612562, arrivals 95/114. -/
theorem cell16_arrivals :
    iter 95 71889612562 = 1 ∧ iter 114 647006513057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71889612562 ↔ P 647006513057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 71889612562 ≠ iter k 647006513057 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 952: u = 224419 + 952*262144 = 249785507, B = 143876452114, arrivals 99/115. -/
theorem cell17_arrivals :
    iter 99 143876452114 = 1 ∧ iter 115 1294888069025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143876452114 ↔ P 1294888069025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 114, value 2. -/
theorem cell17_meet : iter 114 143876452114 = iter 114 1294888069025 := by
  decide +kernel
/-- Cell 18 at j = 952: u = 93347 + 952*524288 = 499215523, B = 287548141330, arrivals 146/146. -/
theorem cell18_arrivals :
    iter 146 287548141330 = 1 ∧ iter 146 2587933271969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287548141330 ↔ P 2587933271969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 7124033. -/
theorem cell18_meet : iter 47 287548141330 = iter 47 2587933271969 := by
  decide +kernel
/-- Cell 28 at j = 952: u = 409824419 + 952*452984832 = 431651384483, B = 248631197462290, arrivals 262/262. -/
theorem cell28_arrivals :
    iter 262 248631197462290 = 1 ∧ iter 262 2237680777160609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248631197462290 ↔ P 2237680777160609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 280658671733. -/
theorem cell28_meet : iter 51 248631197462290 = iter 51 2237680777160609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 952: [0, 4, 5, 9, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1096786 ≠ iter k 9871073 ∧
    iter k 17558290 ≠ iter k 158024609 ∧
    iter k 35096338 ≠ iter k 315867041 ∧
    iter k 561901330 ≠ iter k 5057111969 ∧
    iter k 8986062610 ≠ iter k 80874563489 ∧
    iter k 17974980370 ≠ iter k 161774823329 ∧
    iter k 71889612562 ≠ iter k 647006513057 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ952
