set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1120.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1120, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1120 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1120.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1120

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










/-- Cell 0 at j = 1120: u = 0 + 1120*2 = 2240, B = 1290322, arrivals 122/160. -/
theorem cell0_arrivals :
    iter 122 1290322 = 1 ∧ iter 160 11612897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1290322 ↔ P 11612897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 1290322 = iter 159 11612897 := by
  decide +kernel
/-- Cell 1 at j = 1120: u = 1 + 1120*4 = 4481, B = 2581138, arrivals 85/69. -/
theorem cell1_arrivals :
    iter 85 2581138 = 1 ∧ iter 69 23230241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2581138 ↔ P 23230241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 2. -/
theorem cell1_meet : iter 84 2581138 = iter 84 23230241 := by
  decide +kernel
/-- Cell 2 at j = 1120: u = 7 + 1120*8 = 8967, B = 5165074, arrivals 86/151. -/
theorem cell2_arrivals :
    iter 86 5165074 = 1 ∧ iter 151 46485665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5165074 ↔ P 46485665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5165074 ≠ iter k 46485665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1120: u = 11 + 1120*16 = 17931, B = 10328338, arrivals 125/87. -/
theorem cell3_arrivals :
    iter 125 10328338 = 1 ∧ iter 87 92955041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10328338 ↔ P 92955041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 10328338 = iter 124 92955041 := by
  decide +kernel
/-- Cell 4 at j = 1120: u = 19 + 1120*32 = 35859, B = 20654866, arrivals 80/126. -/
theorem cell4_arrivals :
    iter 80 20654866 = 1 ∧ iter 126 185893793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20654866 ↔ P 185893793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 20654866 = iter 125 185893793 := by
  decide +kernel
/-- Cell 5 at j = 1120: u = 3 + 1120*64 = 71683, B = 41289490, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 41289490 = 1 ∧ iter 127 371605409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41289490 ↔ P 371605409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 6975470. -/
theorem cell5_meet : iter 20 41289490 = iter 20 371605409 := by
  decide +kernel
/-- Cell 6 at j = 1120: u = 99 + 1120*128 = 143459, B = 82632466, arrivals 147/128. -/
theorem cell6_arrivals :
    iter 147 82632466 = 1 ∧ iter 128 743692193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82632466 ↔ P 743692193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 82632466 ≠ iter k 743692193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1120: u = 35 + 1120*256 = 286755, B = 165170962, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 165170962 = 1 ∧ iter 129 1486538657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165170962 ↔ P 1486538657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16535747. -/
theorem cell7_meet : iter 16 165170962 = iter 16 1486538657 := by
  decide +kernel
/-- Cell 8 at j = 1120: u = 419 + 1120*512 = 573859, B = 330542866, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 330542866 = 1 ∧ iter 76 2974885793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330542866 ↔ P 2974885793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 24818708. -/
theorem cell8_meet : iter 18 330542866 = iter 18 2974885793 := by
  decide +kernel
/-- Cell 9 at j = 1120: u = 675 + 1120*1024 = 1147555, B = 660991762, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 660991762 = 1 ∧ iter 150 5948925857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660991762 ↔ P 5948925857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 1962920. -/
theorem cell9_meet : iter 29 660991762 = iter 29 5948925857 := by
  decide +kernel
/-- Cell 10 at j = 1120: u = 163 + 1120*2048 = 2293923, B = 1321299730, arrivals 97/281. -/
theorem cell10_arrivals :
    iter 97 1321299730 = 1 ∧ iter 281 11891697569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1321299730 ↔ P 11891697569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 280, value 2. -/
theorem cell10_meet : iter 280 1321299730 = iter 280 11891697569 := by
  decide +kernel
/-- Cell 11 at j = 1120: u = 1187 + 1120*4096 = 4588707, B = 2643095314, arrivals 87/98. -/
theorem cell11_arrivals :
    iter 87 2643095314 = 1 ∧ iter 98 23787857825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2643095314 ↔ P 23787857825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2643095314 ≠ iter k 23787857825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1120: u = 7331 + 1120*8192 = 9182371, B = 5289045778, arrivals 172/191. -/
theorem cell12_arrivals :
    iter 172 5289045778 = 1 ∧ iter 191 47601412001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5289045778 ↔ P 47601412001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5289045778 ≠ iter k 47601412001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1120: u = 3235 + 1120*16384 = 18353315, B = 10571509522, arrivals 100/135. -/
theorem cell13_arrivals :
    iter 100 10571509522 = 1 ∧ iter 135 95143585697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10571509522 ↔ P 95143585697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10571509522 ≠ iter k 95143585697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1120: u = 11427 + 1120*32768 = 36711587, B = 21145874194, arrivals 163/201. -/
theorem cell14_arrivals :
    iter 163 21145874194 = 1 ∧ iter 201 190312867745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21145874194 ↔ P 190312867745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 21145874194 = iter 200 190312867745 := by
  decide +kernel
/-- Cell 16 at j = 1120: u = 27811 + 1120*131072 = 146828451, B = 84573187858, arrivals 306/306. -/
theorem cell16_arrivals :
    iter 306 84573187858 = 1 ∧ iter 306 761158690721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84573187858 ↔ P 761158690721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 603448886. -/
theorem cell16_meet : iter 42 84573187858 = iter 42 761158690721 := by
  decide +kernel
/-- Cell 17 at j = 1120: u = 224419 + 1120*262144 = 293825699, B = 169243602706, arrivals 139/166. -/
theorem cell17_arrivals :
    iter 139 169243602706 = 1 ∧ iter 166 1523192424353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169243602706 ↔ P 1523192424353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 169243602706 ≠ iter k 1523192424353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1120: u = 93347 + 1120*524288 = 587295907, B = 338282442514, arrivals 167/178. -/
theorem cell18_arrivals :
    iter 167 338282442514 = 1 ∧ iter 178 3044541982625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338282442514 ↔ P 3044541982625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 338282442514 ≠ iter k 3044541982625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1120: u = 409824419 + 1120*452984832 = 507752836259, B = 292465633685266, arrivals 172/202. -/
theorem cell28_arrivals :
    iter 172 292465633685266 = 1 ∧ iter 202 2632190703167393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292465633685266 ↔ P 2632190703167393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 201, value 2. -/
theorem cell28_meet : iter 201 292465633685266 = iter 201 2632190703167393 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1120: [2, 6, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5165074 ≠ iter k 46485665 ∧
    iter k 82632466 ≠ iter k 743692193 ∧
    iter k 2643095314 ≠ iter k 23787857825 ∧
    iter k 5289045778 ≠ iter k 47601412001 ∧
    iter k 10571509522 ≠ iter k 95143585697 ∧
    iter k 169243602706 ≠ iter k 1523192424353 ∧
    iter k 338282442514 ≠ iter k 3044541982625 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1120
