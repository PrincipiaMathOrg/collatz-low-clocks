set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3443.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3443, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3443 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3443.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3443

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










/-- Cell 0 at j = 3443: u = 0 + 3443*2 = 6886, B = 3966418, arrivals 187/68. -/
theorem cell0_arrivals :
    iter 187 3966418 = 1 ∧ iter 68 35697761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3966418 ↔ P 35697761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3966418 ≠ iter k 35697761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3443: u = 1 + 3443*4 = 13773, B = 7933330, arrivals 85/115. -/
theorem cell1_arrivals :
    iter 85 7933330 = 1 ∧ iter 115 71399969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7933330 ↔ P 71399969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 7933330 = iter 114 71399969 := by
  decide +kernel
/-- Cell 2 at j = 3443: u = 7 + 3443*8 = 27551, B = 15869458, arrivals 86/189. -/
theorem cell2_arrivals :
    iter 86 15869458 = 1 ∧ iter 189 142825121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15869458 ↔ P 142825121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15869458 ≠ iter k 142825121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3443: u = 11 + 3443*16 = 55099, B = 31737106, arrivals 144/190. -/
theorem cell3_arrivals :
    iter 144 31737106 = 1 ∧ iter 190 285633953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31737106 ↔ P 285633953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 31737106 = iter 189 285633953 := by
  decide +kernel
/-- Cell 4 at j = 3443: u = 19 + 3443*32 = 110195, B = 63472402, arrivals 145/191. -/
theorem cell4_arrivals :
    iter 145 63472402 = 1 ∧ iter 191 571251617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63472402 ↔ P 571251617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 63472402 = iter 190 571251617 := by
  decide +kernel
/-- Cell 5 at j = 3443: u = 3 + 3443*64 = 220355, B = 126924562, arrivals 146/135. -/
theorem cell5_arrivals :
    iter 146 126924562 = 1 ∧ iter 135 1142321057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126924562 ↔ P 1142321057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 126924562 ≠ iter k 1142321057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3443: u = 99 + 3443*128 = 440803, B = 253902610, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 253902610 = 1 ∧ iter 120 2285123489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253902610 ↔ P 2285123489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 509528. -/
theorem cell6_meet : iter 47 253902610 = iter 47 2285123489 := by
  decide +kernel
/-- Cell 7 at j = 3443: u = 35 + 3443*256 = 881443, B = 507711250, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 507711250 = 1 ∧ iter 194 4569401249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507711250 ↔ P 4569401249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 171546032. -/
theorem cell7_meet : iter 19 507711250 = iter 19 4569401249 := by
  decide +kernel
/-- Cell 8 at j = 3443: u = 419 + 3443*512 = 1763235, B = 1015623442, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1015623442 = 1 ∧ iter 195 9140610977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015623442 ↔ P 9140610977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 20. -/
theorem cell8_meet : iter 189 1015623442 = iter 189 9140610977 := by
  decide +kernel
/-- Cell 9 at j = 3443: u = 675 + 3443*1024 = 3526307, B = 2031152914, arrivals 120/123. -/
theorem cell9_arrivals :
    iter 120 2031152914 = 1 ∧ iter 123 18280376225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2031152914 ↔ P 18280376225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2031152914 ≠ iter k 18280376225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3443: u = 163 + 3443*2048 = 7051427, B = 4061622034, arrivals 178/197. -/
theorem cell10_arrivals :
    iter 178 4061622034 = 1 ∧ iter 197 36554598305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4061622034 ↔ P 36554598305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4061622034 ≠ iter k 36554598305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3443: u = 1187 + 3443*4096 = 14103715, B = 8123739922, arrivals 141/125. -/
theorem cell11_arrivals :
    iter 141 8123739922 = 1 ∧ iter 125 73113659297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8123739922 ↔ P 73113659297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8123739922 = iter 140 73113659297 := by
  decide +kernel
/-- Cell 12 at j = 3443: u = 7331 + 3443*8192 = 28212387, B = 16250334994, arrivals 126/245. -/
theorem cell12_arrivals :
    iter 126 16250334994 = 1 ∧ iter 245 146253014945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16250334994 ↔ P 146253014945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16250334994 ≠ iter k 146253014945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3443: u = 3235 + 3443*16384 = 56413347, B = 32494087954, arrivals 124/146. -/
theorem cell13_arrivals :
    iter 124 32494087954 = 1 ∧ iter 146 292446791585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32494087954 ↔ P 292446791585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 32494087954 = iter 145 292446791585 := by
  decide +kernel
/-- Cell 14 at j = 3443: u = 11427 + 3443*32768 = 112831651, B = 64991031058, arrivals 155/136. -/
theorem cell14_arrivals :
    iter 155 64991031058 = 1 ∧ iter 136 584919279521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64991031058 ↔ P 584919279521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64991031058 ≠ iter k 584919279521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3443: u = 27811 + 3443*131072 = 451308707, B = 259953815314, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 259953815314 = 1 ∧ iter 203 2339584337825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259953815314 ↔ P 2339584337825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 1736941340. -/
theorem cell16_meet : iter 31 259953815314 = iter 31 2339584337825 := by
  decide +kernel
/-- Cell 17 at j = 3443: u = 224419 + 3443*262144 = 902786211, B = 520004857618, arrivals 204/261. -/
theorem cell17_arrivals :
    iter 204 520004857618 = 1 ∧ iter 261 4680043718561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520004857618 ↔ P 4680043718561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 520004857618 ≠ iter k 4680043718561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3443: u = 93347 + 3443*524288 = 1805216931, B = 1039804952338, arrivals 186/262. -/
theorem cell18_arrivals :
    iter 186 1039804952338 = 1 ∧ iter 262 9358244571041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039804952338 ↔ P 9358244571041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 1039804952338 = iter 261 9358244571041 := by
  decide +kernel
/-- Cell 28 at j = 3443: u = 409824419 + 3443*452984832 = 1560036600995, B = 898581082173202, arrivals 210/191. -/
theorem cell28_arrivals :
    iter 210 898581082173202 = 1 ∧ iter 191 8087229739558817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898581082173202 ↔ P 8087229739558817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 898581082173202 ≠ iter k 8087229739558817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3443: [0, 2, 5, 9, 10, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3966418 ≠ iter k 35697761 ∧
    iter k 15869458 ≠ iter k 142825121 ∧
    iter k 126924562 ≠ iter k 1142321057 ∧
    iter k 2031152914 ≠ iter k 18280376225 ∧
    iter k 4061622034 ≠ iter k 36554598305 ∧
    iter k 16250334994 ≠ iter k 146253014945 ∧
    iter k 64991031058 ≠ iter k 584919279521 ∧
    iter k 520004857618 ≠ iter k 4680043718561 ∧
    iter k 898581082173202 ≠ iter k 8087229739558817 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3443
