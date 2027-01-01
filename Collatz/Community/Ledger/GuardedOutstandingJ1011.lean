set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1011.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1011, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1011 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1011.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1011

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










/-- Cell 0 at j = 1011: u = 0 + 1011*2 = 2022, B = 1164754, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 1164754 = 1 ∧ iter 117 10482785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164754 ↔ P 10482785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 56099. -/
theorem cell0_meet : iter 44 1164754 = iter 44 10482785 := by
  decide +kernel
/-- Cell 1 at j = 1011: u = 1 + 1011*4 = 4045, B = 2330002, arrivals 126/118. -/
theorem cell1_arrivals :
    iter 126 2330002 = 1 ∧ iter 118 20970017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2330002 ↔ P 20970017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 2330002 = iter 125 20970017 := by
  decide +kernel
/-- Cell 2 at j = 1011: u = 7 + 1011*8 = 8095, B = 4662802, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 4662802 = 1 ∧ iter 89 41965217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4662802 ↔ P 41965217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 58, value 371. -/
theorem cell2_meet : iter 58 4662802 = iter 58 41965217 := by
  decide +kernel
/-- Cell 3 at j = 1011: u = 11 + 1011*16 = 16187, B = 9323794, arrivals 55/104. -/
theorem cell3_arrivals :
    iter 55 9323794 = 1 ∧ iter 104 83914145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9323794 ↔ P 83914145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9323794 ≠ iter k 83914145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1011: u = 19 + 1011*32 = 32371, B = 18645778, arrivals 167/213. -/
theorem cell4_arrivals :
    iter 167 18645778 = 1 ∧ iter 213 167812001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18645778 ↔ P 167812001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 212, value 2. -/
theorem cell4_meet : iter 212 18645778 = iter 212 167812001 := by
  decide +kernel
/-- Cell 5 at j = 1011: u = 3 + 1011*64 = 64707, B = 37271314, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 37271314 = 1 ∧ iter 92 335441825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37271314 ↔ P 335441825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 840500. -/
theorem cell5_meet : iter 34 37271314 = iter 34 335441825 := by
  decide +kernel
/-- Cell 6 at j = 1011: u = 99 + 1011*128 = 129507, B = 74596114, arrivals 131/142. -/
theorem cell6_arrivals :
    iter 131 74596114 = 1 ∧ iter 142 671365025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74596114 ↔ P 671365025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 74596114 ≠ iter k 671365025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1011: u = 35 + 1011*256 = 258851, B = 149098258, arrivals 67/67. -/
theorem cell7_arrivals :
    iter 67 149098258 = 1 ∧ iter 67 1341884321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149098258 ↔ P 1341884321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 50377484. -/
theorem cell7_meet : iter 19 149098258 = iter 19 1341884321 := by
  decide +kernel
/-- Cell 8 at j = 1011: u = 419 + 1011*512 = 518051, B = 298397458, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 298397458 = 1 ∧ iter 171 2685577121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298397458 ↔ P 2685577121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 111, value 182. -/
theorem cell8_meet : iter 111 298397458 = iter 111 2685577121 := by
  decide +kernel
/-- Cell 9 at j = 1011: u = 675 + 1011*1024 = 1035939, B = 596700946, arrivals 69/115. -/
theorem cell9_arrivals :
    iter 69 596700946 = 1 ∧ iter 115 5370308513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596700946 ↔ P 5370308513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 114, value 2. -/
theorem cell9_meet : iter 114 596700946 = iter 114 5370308513 := by
  decide +kernel
/-- Cell 10 at j = 1011: u = 163 + 1011*2048 = 2070691, B = 1192718098, arrivals 154/200. -/
theorem cell10_arrivals :
    iter 154 1192718098 = 1 ∧ iter 200 10734462881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192718098 ↔ P 10734462881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 1192718098 = iter 199 10734462881 := by
  decide +kernel
/-- Cell 11 at j = 1011: u = 1187 + 1011*4096 = 4142243, B = 2385932050, arrivals 128/201. -/
theorem cell11_arrivals :
    iter 128 2385932050 = 1 ∧ iter 201 21473388449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2385932050 ↔ P 21473388449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2385932050 ≠ iter k 21473388449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1011: u = 7331 + 1011*8192 = 8289443, B = 4774719250, arrivals 202/175. -/
theorem cell12_arrivals :
    iter 202 4774719250 = 1 ∧ iter 175 42972473249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4774719250 ↔ P 42972473249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4774719250 ≠ iter k 42972473249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1011: u = 3235 + 1011*16384 = 16567459, B = 9542856466, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 9542856466 = 1 ∧ iter 138 85885708193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9542856466 ↔ P 85885708193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 51, value 1196903. -/
theorem cell13_meet : iter 51 9542856466 = iter 51 85885708193 := by
  decide +kernel
/-- Cell 14 at j = 1011: u = 11427 + 1011*32768 = 33139875, B = 19088568082, arrivals 131/242. -/
theorem cell14_arrivals :
    iter 131 19088568082 = 1 ∧ iter 242 171797112737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19088568082 ↔ P 171797112737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19088568082 ≠ iter k 171797112737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1011: u = 27811 + 1011*131072 = 132541603, B = 76343963410, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 76343963410 = 1 ∧ iter 225 687095670689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76343963410 ↔ P 687095670689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 19745. -/
theorem cell16_meet : iter 136 76343963410 = iter 136 687095670689 := by
  decide +kernel
/-- Cell 17 at j = 1011: u = 224419 + 1011*262144 = 265252003, B = 152785153810, arrivals 118/142. -/
theorem cell17_arrivals :
    iter 118 152785153810 = 1 ∧ iter 142 1375066384289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152785153810 ↔ P 1375066384289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 2. -/
theorem cell17_meet : iter 141 152785153810 = iter 141 1375066384289 := by
  decide +kernel
/-- Cell 18 at j = 1011: u = 93347 + 1011*524288 = 530148515, B = 305365544722, arrivals 105/154. -/
theorem cell18_arrivals :
    iter 105 305365544722 = 1 ∧ iter 154 2748289902497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305365544722 ↔ P 2748289902497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 305365544722 ≠ iter k 2748289902497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1011: u = 409824419 + 1011*452984832 = 458377489571, B = 264025433992978, arrivals 213/308. -/
theorem cell28_arrivals :
    iter 213 264025433992978 = 1 ∧ iter 308 2376228905936801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264025433992978 ↔ P 2376228905936801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 264025433992978 ≠ iter k 2376228905936801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1011: [3, 6, 11, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9323794 ≠ iter k 83914145 ∧
    iter k 74596114 ≠ iter k 671365025 ∧
    iter k 2385932050 ≠ iter k 21473388449 ∧
    iter k 4774719250 ≠ iter k 42972473249 ∧
    iter k 19088568082 ≠ iter k 171797112737 ∧
    iter k 305365544722 ≠ iter k 2748289902497 ∧
    iter k 264025433992978 ≠ iter k 2376228905936801 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1011
