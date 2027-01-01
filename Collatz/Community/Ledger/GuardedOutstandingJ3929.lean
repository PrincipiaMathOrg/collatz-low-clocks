set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3929.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3929, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3929 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3929.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3929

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










/-- Cell 0 at j = 3929: u = 0 + 3929*2 = 7858, B = 4526290, arrivals 89/111. -/
theorem cell0_arrivals :
    iter 89 4526290 = 1 ∧ iter 111 40736609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4526290 ↔ P 40736609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 4526290 = iter 110 40736609 := by
  decide +kernel
/-- Cell 1 at j = 3929: u = 1 + 3929*4 = 15717, B = 9053074, arrivals 93/90. -/
theorem cell1_arrivals :
    iter 93 9053074 = 1 ∧ iter 90 81477665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9053074 ↔ P 81477665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9053074 ≠ iter k 81477665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3929: u = 7 + 3929*8 = 31439, B = 18108946, arrivals 148/159. -/
theorem cell2_arrivals :
    iter 148 18108946 = 1 ∧ iter 159 162980513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18108946 ↔ P 162980513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18108946 ≠ iter k 162980513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3929: u = 11 + 3929*16 = 62875, B = 36216082, arrivals 95/92. -/
theorem cell3_arrivals :
    iter 95 36216082 = 1 ∧ iter 92 325944737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36216082 ↔ P 325944737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36216082 ≠ iter k 325944737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3929: u = 19 + 3929*32 = 125747, B = 72430354, arrivals 96/115. -/
theorem cell4_arrivals :
    iter 96 72430354 = 1 ∧ iter 115 651873185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72430354 ↔ P 651873185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72430354 ≠ iter k 651873185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3929: u = 3 + 3929*64 = 251459, B = 144840466, arrivals 151/124. -/
theorem cell5_arrivals :
    iter 151 144840466 = 1 ∧ iter 124 1303564193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144840466 ↔ P 1303564193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144840466 ≠ iter k 1303564193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3929: u = 99 + 3929*128 = 503011, B = 289734418, arrivals 117/152. -/
theorem cell6_arrivals :
    iter 117 289734418 = 1 ∧ iter 152 2607609761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289734418 ↔ P 2607609761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 289734418 ≠ iter k 2607609761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3929: u = 35 + 3929*256 = 1005859, B = 579374866, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 579374866 = 1 ∧ iter 153 5214373793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579374866 ↔ P 5214373793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 87004361. -/
theorem cell7_meet : iter 17 579374866 = iter 17 5214373793 := by
  decide +kernel
/-- Cell 8 at j = 3929: u = 419 + 3929*512 = 2012067, B = 1158950674, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1158950674 = 1 ∧ iter 154 10430556065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158950674 ↔ P 10430556065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 9177833. -/
theorem cell8_meet : iter 26 1158950674 = iter 26 10430556065 := by
  decide +kernel
/-- Cell 9 at j = 3929: u = 675 + 3929*1024 = 4023971, B = 2317807378, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2317807378 = 1 ∧ iter 155 20860266401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2317807378 ↔ P 20860266401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 67, value 785801. -/
theorem cell9_meet : iter 67 2317807378 = iter 67 20860266401 := by
  decide +kernel
/-- Cell 10 at j = 3929: u = 163 + 3929*2048 = 8046755, B = 4634930962, arrivals 156/183. -/
theorem cell10_arrivals :
    iter 156 4634930962 = 1 ∧ iter 183 41714378657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4634930962 ↔ P 41714378657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4634930962 ≠ iter k 41714378657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3929: u = 1187 + 3929*4096 = 16094371, B = 9270357778, arrivals 157/130. -/
theorem cell11_arrivals :
    iter 157 9270357778 = 1 ∧ iter 130 83433220001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9270357778 ↔ P 83433220001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9270357778 ≠ iter k 83433220001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3929: u = 7331 + 3929*8192 = 32193699, B = 18543570706, arrivals 169/185. -/
theorem cell12_arrivals :
    iter 169 18543570706 = 1 ∧ iter 185 166892136353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18543570706 ↔ P 166892136353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 18543570706 = iter 184 166892136353 := by
  decide +kernel
/-- Cell 13 at j = 3929: u = 3235 + 3929*16384 = 64375971, B = 37080559378, arrivals 159/121. -/
theorem cell13_arrivals :
    iter 159 37080559378 = 1 ∧ iter 121 333725034401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37080559378 ↔ P 333725034401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 37080559378 = iter 158 333725034401 := by
  decide +kernel
/-- Cell 14 at j = 3929: u = 11427 + 3929*32768 = 128756899, B = 74163973906, arrivals 125/190. -/
theorem cell14_arrivals :
    iter 125 74163973906 = 1 ∧ iter 190 667475765153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74163973906 ↔ P 667475765153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74163973906 ≠ iter k 667475765153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3929: u = 27811 + 3929*131072 = 515009699, B = 296645586706, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 296645586706 = 1 ∧ iter 162 2669810280353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296645586706 ↔ P 2669810280353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 39196919. -/
theorem cell16_meet : iter 43 296645586706 = iter 43 2669810280353 := by
  decide +kernel
/-- Cell 17 at j = 3929: u = 224419 + 3929*262144 = 1030188195, B = 593388400402, arrivals 174/228. -/
theorem cell17_arrivals :
    iter 174 593388400402 = 1 ∧ iter 228 5340495603617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593388400402 ↔ P 5340495603617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 593388400402 = iter 227 5340495603617 := by
  decide +kernel
/-- Cell 18 at j = 3929: u = 93347 + 3929*524288 = 2060020899, B = 1186572037906, arrivals 110/164. -/
theorem cell18_arrivals :
    iter 110 1186572037906 = 1 ∧ iter 164 10679148341153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186572037906 ↔ P 10679148341153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1186572037906 = iter 163 10679148341153 := by
  decide +kernel
/-- Cell 28 at j = 3929: u = 409824419 + 3929*452984832 = 1780187229347, B = 1025387844103954, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 1025387844103954 = 1 ∧ iter 245 9228490596935585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025387844103954 ↔ P 9228490596935585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 214105163672. -/
theorem cell28_meet : iter 36 1025387844103954 = iter 36 9228490596935585 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3929: [1, 2, 3, 4, 5, 6, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9053074 ≠ iter k 81477665 ∧
    iter k 18108946 ≠ iter k 162980513 ∧
    iter k 36216082 ≠ iter k 325944737 ∧
    iter k 72430354 ≠ iter k 651873185 ∧
    iter k 144840466 ≠ iter k 1303564193 ∧
    iter k 289734418 ≠ iter k 2607609761 ∧
    iter k 4634930962 ≠ iter k 41714378657 ∧
    iter k 9270357778 ≠ iter k 83433220001 ∧
    iter k 74163973906 ≠ iter k 667475765153 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3929
