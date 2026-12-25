set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2009.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2009, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2009 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2009.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2009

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










/-- Cell 0 at j = 2009: u = 0 + 2009*2 = 4018, B = 2314450, arrivals 164/137. -/
theorem cell0_arrivals :
    iter 164 2314450 = 1 ∧ iter 137 20830049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2314450 ↔ P 20830049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2314450 ≠ iter k 20830049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2009: u = 1 + 2009*4 = 8037, B = 4629394, arrivals 165/165. -/
theorem cell1_arrivals :
    iter 165 4629394 = 1 ∧ iter 165 41664545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4629394 ↔ P 41664545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 69599. -/
theorem cell1_meet : iter 33 4629394 = iter 33 41664545 := by
  decide +kernel
/-- Cell 2 at j = 2009: u = 7 + 2009*8 = 16079, B = 9261586, arrivals 136/166. -/
theorem cell2_arrivals :
    iter 136 9261586 = 1 ∧ iter 166 83354273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9261586 ↔ P 83354273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 9261586 = iter 165 83354273 := by
  decide +kernel
/-- Cell 3 at j = 2009: u = 11 + 2009*16 = 32155, B = 18521362, arrivals 137/148. -/
theorem cell3_arrivals :
    iter 137 18521362 = 1 ∧ iter 148 166692257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18521362 ↔ P 166692257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18521362 ≠ iter k 166692257 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2009: u = 19 + 2009*32 = 64307, B = 37040914, arrivals 92/92. -/
theorem cell4_arrivals :
    iter 92 37040914 = 1 ∧ iter 92 333368225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37040914 ↔ P 333368225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 156620. -/
theorem cell4_meet : iter 38 37040914 = iter 38 333368225 := by
  decide +kernel
/-- Cell 5 at j = 2009: u = 3 + 2009*64 = 128579, B = 74061586, arrivals 158/112. -/
theorem cell5_arrivals :
    iter 158 74061586 = 1 ∧ iter 112 666554273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74061586 ↔ P 666554273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 74061586 = iter 157 666554273 := by
  decide +kernel
/-- Cell 6 at j = 2009: u = 99 + 2009*128 = 257251, B = 148176658, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 148176658 = 1 ∧ iter 132 1333589921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148176658 ↔ P 1333589921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 176213. -/
theorem cell6_meet : iter 43 148176658 = iter 43 1333589921 := by
  decide +kernel
/-- Cell 7 at j = 2009: u = 35 + 2009*256 = 514339, B = 296259346, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 296259346 = 1 ∧ iter 152 2666334113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296259346 ↔ P 2666334113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 44489081. -/
theorem cell7_meet : iter 17 296259346 = iter 17 2666334113 := by
  decide +kernel
/-- Cell 8 at j = 2009: u = 419 + 2009*512 = 1029027, B = 592719634, arrivals 180/96. -/
theorem cell8_arrivals :
    iter 180 592719634 = 1 ∧ iter 96 5334476705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592719634 ↔ P 5334476705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 592719634 = iter 179 5334476705 := by
  decide +kernel
/-- Cell 9 at j = 2009: u = 675 + 2009*1024 = 2057891, B = 1185345298, arrivals 154/97. -/
theorem cell9_arrivals :
    iter 154 1185345298 = 1 ∧ iter 97 10668107681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185345298 ↔ P 10668107681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1185345298 ≠ iter k 10668107681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2009: u = 163 + 2009*2048 = 4114595, B = 2370006802, arrivals 117/239. -/
theorem cell10_arrivals :
    iter 117 2370006802 = 1 ∧ iter 239 21330061217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2370006802 ↔ P 21330061217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 238, value 2. -/
theorem cell10_meet : iter 238 2370006802 = iter 238 21330061217 := by
  decide +kernel
/-- Cell 11 at j = 2009: u = 1187 + 2009*4096 = 8230051, B = 4740509458, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 4740509458 = 1 ∧ iter 164 42664585121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4740509458 ↔ P 42664585121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 1924244525. -/
theorem cell11_meet : iter 33 4740509458 = iter 33 42664585121 := by
  decide +kernel
/-- Cell 12 at j = 2009: u = 7331 + 2009*8192 = 16465059, B = 9483874066, arrivals 100/184. -/
theorem cell12_arrivals :
    iter 100 9483874066 = 1 ∧ iter 184 85354866593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9483874066 ↔ P 85354866593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 9483874066 = iter 183 85354866593 := by
  decide +kernel
/-- Cell 13 at j = 2009: u = 3235 + 2009*16384 = 32918691, B = 18961166098, arrivals 177/104. -/
theorem cell13_arrivals :
    iter 177 18961166098 = 1 ∧ iter 104 170650494881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18961166098 ↔ P 170650494881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18961166098 ≠ iter k 170650494881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2009: u = 11427 + 2009*32768 = 65842339, B = 37925187346, arrivals 105/167. -/
theorem cell14_arrivals :
    iter 105 37925187346 = 1 ∧ iter 167 341326686113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37925187346 ↔ P 341326686113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 37925187346 = iter 166 341326686113 := by
  decide +kernel
/-- Cell 16 at j = 2009: u = 27811 + 2009*131072 = 263351459, B = 151690440466, arrivals 107/107. -/
theorem cell16_arrivals :
    iter 107 151690440466 = 1 ∧ iter 107 1365213964193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151690440466 ↔ P 1365213964193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 188120. -/
theorem cell16_meet : iter 64 151690440466 = iter 64 1365213964193 := by
  decide +kernel
/-- Cell 17 at j = 2009: u = 224419 + 2009*262144 = 526871715, B = 303478107922, arrivals 189/170. -/
theorem cell17_arrivals :
    iter 189 303478107922 = 1 ∧ iter 170 2731302971297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303478107922 ↔ P 2731302971297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 303478107922 ≠ iter k 2731302971297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2009: u = 93347 + 2009*524288 = 1053387939, B = 606751452946, arrivals 155/155. -/
theorem cell18_arrivals :
    iter 155 606751452946 = 1 ∧ iter 155 5460763076513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606751452946 ↔ P 5460763076513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 74, value 535691. -/
theorem cell18_meet : iter 74 606751452946 = iter 74 5460763076513 := by
  decide +kernel
/-- Cell 28 at j = 2009: u = 409824419 + 2009*452984832 = 910456351907, B = 524422858698514, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 524422858698514 = 1 ∧ iter 214 4719805728286625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524422858698514 ↔ P 4719805728286625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 109501631642. -/
theorem cell28_meet : iter 36 524422858698514 = iter 36 4719805728286625 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2009: [0, 3, 9, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2314450 ≠ iter k 20830049 ∧
    iter k 18521362 ≠ iter k 166692257 ∧
    iter k 1185345298 ≠ iter k 10668107681 ∧
    iter k 18961166098 ≠ iter k 170650494881 ∧
    iter k 303478107922 ≠ iter k 2731302971297 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2009
