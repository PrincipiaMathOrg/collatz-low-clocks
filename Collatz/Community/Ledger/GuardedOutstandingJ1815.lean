set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1815.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1815, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1815 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1815.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1815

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










/-- Cell 0 at j = 1815: u = 0 + 1815*2 = 3630, B = 2090962, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 2090962 = 1 ∧ iter 118 18818657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2090962 ↔ P 18818657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 397406. -/
theorem cell0_meet : iter 23 2090962 = iter 23 18818657 := by
  decide +kernel
/-- Cell 1 at j = 1815: u = 1 + 1815*4 = 7261, B = 4182418, arrivals 54/119. -/
theorem cell1_arrivals :
    iter 54 4182418 = 1 ∧ iter 119 37641761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4182418 ↔ P 37641761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4182418 ≠ iter k 37641761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1815: u = 7 + 1815*8 = 14527, B = 8367634, arrivals 104/93. -/
theorem cell2_arrivals :
    iter 104 8367634 = 1 ∧ iter 93 75308705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8367634 ↔ P 75308705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8367634 ≠ iter k 75308705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1815: u = 11 + 1815*16 = 29051, B = 16733458, arrivals 94/94. -/
theorem cell3_arrivals :
    iter 94 16733458 = 1 ∧ iter 94 150601121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16733458 ↔ P 150601121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 533. -/
theorem cell3_meet : iter 72 16733458 = iter 72 150601121 := by
  decide +kernel
/-- Cell 4 at j = 1815: u = 19 + 1815*32 = 58099, B = 33465106, arrivals 198/179. -/
theorem cell4_arrivals :
    iter 198 33465106 = 1 ∧ iter 179 301185953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33465106 ↔ P 301185953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33465106 ≠ iter k 301185953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1815: u = 3 + 1815*64 = 116163, B = 66909970, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 66909970 = 1 ∧ iter 142 602189729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66909970 ↔ P 602189729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 5729015. -/
theorem cell5_meet : iter 40 66909970 = iter 40 602189729 := by
  decide +kernel
/-- Cell 6 at j = 1815: u = 99 + 1815*128 = 232419, B = 133873426, arrivals 200/97. -/
theorem cell6_arrivals :
    iter 200 133873426 = 1 ∧ iter 97 1204860833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133873426 ↔ P 1204860833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 133873426 ≠ iter k 1204860833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1815: u = 35 + 1815*256 = 464675, B = 267652882, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 267652882 = 1 ∧ iter 182 2408875937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267652882 ↔ P 2408875937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 5365154. -/
theorem cell7_meet : iter 31 267652882 = iter 31 2408875937 := by
  decide +kernel
/-- Cell 8 at j = 1815: u = 419 + 1815*512 = 929699, B = 535506706, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 535506706 = 1 ∧ iter 99 4819560353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535506706 ↔ P 4819560353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 80, value 200. -/
theorem cell8_meet : iter 80 535506706 = iter 80 4819560353 := by
  decide +kernel
/-- Cell 9 at j = 1815: u = 675 + 1815*1024 = 1859235, B = 1070919442, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 1070919442 = 1 ∧ iter 100 9638274977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070919442 ↔ P 9638274977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 106130. -/
theorem cell9_meet : iter 45 1070919442 = iter 45 9638274977 := by
  decide +kernel
/-- Cell 10 at j = 1815: u = 163 + 1815*2048 = 3717283, B = 2141155090, arrivals 131/131. -/
theorem cell10_arrivals :
    iter 131 2141155090 = 1 ∧ iter 131 19270395809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2141155090 ↔ P 19270395809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 69, value 181478. -/
theorem cell10_meet : iter 69 2141155090 = iter 69 19270395809 := by
  decide +kernel
/-- Cell 11 at j = 1815: u = 1187 + 1815*4096 = 7435427, B = 4282806034, arrivals 186/132. -/
theorem cell11_arrivals :
    iter 186 4282806034 = 1 ∧ iter 132 38545254305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4282806034 ↔ P 38545254305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4282806034 = iter 185 38545254305 := by
  decide +kernel
/-- Cell 12 at j = 1815: u = 7331 + 1815*8192 = 14875811, B = 8568467218, arrivals 133/214. -/
theorem cell12_arrivals :
    iter 133 8568467218 = 1 ∧ iter 214 77116204961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8568467218 ↔ P 77116204961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8568467218 ≠ iter k 77116204961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1815: u = 3235 + 1815*16384 = 29740195, B = 17130352402, arrivals 188/188. -/
theorem cell13_arrivals :
    iter 188 17130352402 = 1 ∧ iter 188 154173171617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17130352402 ↔ P 154173171617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 38. -/
theorem cell13_meet : iter 173 17130352402 = iter 173 154173171617 := by
  decide +kernel
/-- Cell 14 at j = 1815: u = 11427 + 1815*32768 = 59485347, B = 34263559954, arrivals 208/132. -/
theorem cell14_arrivals :
    iter 208 34263559954 = 1 ∧ iter 132 308372039585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34263559954 ↔ P 308372039585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 34263559954 = iter 207 308372039585 := by
  decide +kernel
/-- Cell 16 at j = 1815: u = 27811 + 1815*131072 = 237923491, B = 137043930898, arrivals 134/153. -/
theorem cell16_arrivals :
    iter 134 137043930898 = 1 ∧ iter 153 1233395378081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137043930898 ↔ P 1233395378081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 137043930898 ≠ iter k 1233395378081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1815: u = 224419 + 1815*262144 = 476015779, B = 274185088786, arrivals 108/230. -/
theorem cell17_arrivals :
    iter 108 274185088786 = 1 ∧ iter 230 2467665799073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274185088786 ↔ P 2467665799073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 274185088786 = iter 229 2467665799073 := by
  decide +kernel
/-- Cell 18 at j = 1815: u = 93347 + 1815*524288 = 951676067, B = 548165414674, arrivals 109/139. -/
theorem cell18_arrivals :
    iter 109 548165414674 = 1 ∧ iter 139 4933488732065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548165414674 ↔ P 4933488732065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 138, value 2. -/
theorem cell18_meet : iter 138 548165414674 = iter 138 4933488732065 := by
  decide +kernel
/-- Cell 28 at j = 1815: u = 409824419 + 1815*452984832 = 822577294499, B = 473804521631506, arrivals 144/144. -/
theorem cell28_arrivals :
    iter 144 473804521631506 = 1 ∧ iter 144 4264240694683553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473804521631506 ↔ P 4264240694683553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 74199237320. -/
theorem cell28_meet : iter 38 473804521631506 = iter 38 4264240694683553 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1815: [1, 2, 4, 6, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4182418 ≠ iter k 37641761 ∧
    iter k 8367634 ≠ iter k 75308705 ∧
    iter k 33465106 ≠ iter k 301185953 ∧
    iter k 133873426 ≠ iter k 1204860833 ∧
    iter k 8568467218 ≠ iter k 77116204961 ∧
    iter k 137043930898 ≠ iter k 1233395378081 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1815
