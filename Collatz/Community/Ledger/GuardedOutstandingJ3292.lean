set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3292.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3292, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3292 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3292.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3292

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










/-- Cell 0 at j = 3292: u = 0 + 3292*2 = 6584, B = 3792466, arrivals 133/103. -/
theorem cell0_arrivals :
    iter 133 3792466 = 1 ∧ iter 103 34132193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3792466 ↔ P 34132193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3792466 = iter 132 34132193 := by
  decide +kernel
/-- Cell 1 at j = 3292: u = 1 + 3292*4 = 13169, B = 7585426, arrivals 134/115. -/
theorem cell1_arrivals :
    iter 134 7585426 = 1 ∧ iter 115 68268833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7585426 ↔ P 68268833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7585426 ≠ iter k 68268833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3292: u = 7 + 3292*8 = 26343, B = 15173650, arrivals 89/105. -/
theorem cell2_arrivals :
    iter 89 15173650 = 1 ∧ iter 105 136562849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15173650 ↔ P 136562849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 15173650 = iter 104 136562849 := by
  decide +kernel
/-- Cell 3 at j = 3292: u = 11 + 3292*16 = 52683, B = 30345490, arrivals 144/174. -/
theorem cell3_arrivals :
    iter 144 30345490 = 1 ∧ iter 174 273109409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30345490 ↔ P 273109409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 30345490 = iter 173 273109409 := by
  decide +kernel
/-- Cell 4 at j = 3292: u = 19 + 3292*32 = 105363, B = 60689170, arrivals 75/75. -/
theorem cell4_arrivals :
    iter 75 60689170 = 1 ∧ iter 75 546202529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60689170 ↔ P 546202529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 128306. -/
theorem cell4_meet : iter 39 60689170 = iter 39 546202529 := by
  decide +kernel
/-- Cell 5 at j = 3292: u = 3 + 3292*64 = 210691, B = 121358098, arrivals 100/108. -/
theorem cell5_arrivals :
    iter 100 121358098 = 1 ∧ iter 108 1092222881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121358098 ↔ P 1092222881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 121358098 = iter 107 1092222881 := by
  decide +kernel
/-- Cell 6 at j = 3292: u = 99 + 3292*128 = 421475, B = 242769682, arrivals 185/250. -/
theorem cell6_arrivals :
    iter 185 242769682 = 1 ∧ iter 250 2184927137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242769682 ↔ P 2184927137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 242769682 ≠ iter k 2184927137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3292: u = 35 + 3292*256 = 842787, B = 485445394, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 485445394 = 1 ∧ iter 102 4369008545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485445394 ↔ P 4369008545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48599354. -/
theorem cell7_meet : iter 16 485445394 = iter 16 4369008545 := by
  decide +kernel
/-- Cell 8 at j = 3292: u = 419 + 3292*512 = 1685923, B = 971091730, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 971091730 = 1 ∧ iter 122 8739825569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971091730 ↔ P 8739825569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 3845081. -/
theorem cell8_meet : iter 27 971091730 = iter 27 8739825569 := by
  decide +kernel
/-- Cell 9 at j = 3292: u = 675 + 3292*1024 = 3371683, B = 1942089490, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 1942089490 = 1 ∧ iter 164 17478805409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1942089490 ↔ P 17478805409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 155718227. -/
theorem cell9_meet : iter 29 1942089490 = iter 29 17478805409 := by
  decide +kernel
/-- Cell 10 at j = 3292: u = 163 + 3292*2048 = 6742179, B = 3883495186, arrivals 189/181. -/
theorem cell10_arrivals :
    iter 189 3883495186 = 1 ∧ iter 181 34951456673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3883495186 ↔ P 34951456673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3883495186 = iter 188 34951456673 := by
  decide +kernel
/-- Cell 11 at j = 3292: u = 1187 + 3292*4096 = 13485219, B = 7767486226, arrivals 144/190. -/
theorem cell11_arrivals :
    iter 144 7767486226 = 1 ∧ iter 190 69907376033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7767486226 ↔ P 69907376033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 7767486226 = iter 189 69907376033 := by
  decide +kernel
/-- Cell 12 at j = 3292: u = 7331 + 3292*8192 = 26975395, B = 15537827602, arrivals 99/256. -/
theorem cell12_arrivals :
    iter 99 15537827602 = 1 ∧ iter 256 139840448417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15537827602 ↔ P 139840448417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15537827602 ≠ iter k 139840448417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3292: u = 3235 + 3292*16384 = 53939363, B = 31069073170, arrivals 119/184. -/
theorem cell13_arrivals :
    iter 119 31069073170 = 1 ∧ iter 184 279621658529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31069073170 ↔ P 279621658529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31069073170 ≠ iter k 279621658529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3292: u = 11427 + 3292*32768 = 107883683, B = 62141001490, arrivals 147/128. -/
theorem cell14_arrivals :
    iter 147 62141001490 = 1 ∧ iter 128 559269013409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62141001490 ↔ P 559269013409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62141001490 ≠ iter k 559269013409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3292: u = 27811 + 3292*131072 = 431516835, B = 248553697042, arrivals 171/111. -/
theorem cell16_arrivals :
    iter 171 248553697042 = 1 ∧ iter 111 2236983273377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248553697042 ↔ P 2236983273377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 248553697042 = iter 170 2236983273377 := by
  decide +kernel
/-- Cell 17 at j = 3292: u = 224419 + 3292*262144 = 863202467, B = 497204621074, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 497204621074 = 1 ∧ iter 158 4474841589665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497204621074 ↔ P 4474841589665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 15644. -/
theorem cell17_meet : iter 101 497204621074 = iter 101 4474841589665 := by
  decide +kernel
/-- Cell 18 at j = 3292: u = 93347 + 3292*524288 = 1726049443, B = 994204479250, arrivals 197/262. -/
theorem cell18_arrivals :
    iter 197 994204479250 = 1 ∧ iter 262 8947840313249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994204479250 ↔ P 8947840313249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 994204479250 ≠ iter k 8947840313249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3292: u = 409824419 + 3292*452984832 = 1491635891363, B = 859182273425170, arrivals 305/194. -/
theorem cell28_arrivals :
    iter 305 859182273425170 = 1 ∧ iter 194 7732640460826529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859182273425170 ↔ P 7732640460826529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 859182273425170 ≠ iter k 7732640460826529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3292: [1, 6, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7585426 ≠ iter k 68268833 ∧
    iter k 242769682 ≠ iter k 2184927137 ∧
    iter k 15537827602 ≠ iter k 139840448417 ∧
    iter k 31069073170 ≠ iter k 279621658529 ∧
    iter k 62141001490 ≠ iter k 559269013409 ∧
    iter k 994204479250 ≠ iter k 8947840313249 ∧
    iter k 859182273425170 ≠ iter k 7732640460826529 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3292
