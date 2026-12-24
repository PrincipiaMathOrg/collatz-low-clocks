set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1129.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1129, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1129 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1129.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1129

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










/-- Cell 0 at j = 1129: u = 0 + 1129*2 = 2258, B = 1300690, arrivals 84/114. -/
theorem cell0_arrivals :
    iter 84 1300690 = 1 ∧ iter 114 11706209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1300690 ↔ P 11706209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 1300690 = iter 113 11706209 := by
  decide +kernel
/-- Cell 1 at j = 1129: u = 1 + 1129*4 = 4517, B = 2601874, arrivals 85/180. -/
theorem cell1_arrivals :
    iter 85 2601874 = 1 ∧ iter 180 23416865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2601874 ↔ P 23416865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2601874 ≠ iter k 23416865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1129: u = 7 + 1129*8 = 9039, B = 5206546, arrivals 151/162. -/
theorem cell2_arrivals :
    iter 151 5206546 = 1 ∧ iter 162 46858913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5206546 ↔ P 46858913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5206546 ≠ iter k 46858913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1129: u = 11 + 1129*16 = 18075, B = 10411282, arrivals 90/144. -/
theorem cell3_arrivals :
    iter 90 10411282 = 1 ∧ iter 144 93701537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10411282 ↔ P 93701537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 10411282 = iter 143 93701537 := by
  decide +kernel
/-- Cell 4 at j = 1129: u = 19 + 1129*32 = 36147, B = 20820754, arrivals 91/91. -/
theorem cell4_arrivals :
    iter 91 20820754 = 1 ∧ iter 91 187386785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20820754 ↔ P 187386785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 16733. -/
theorem cell4_meet : iter 61 20820754 = iter 61 187386785 := by
  decide +kernel
/-- Cell 5 at j = 1129: u = 3 + 1129*64 = 72259, B = 41621266, arrivals 119/219. -/
theorem cell5_arrivals :
    iter 119 41621266 = 1 ∧ iter 219 374591393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41621266 ↔ P 374591393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 218, value 2. -/
theorem cell5_meet : iter 218 41621266 = iter 218 374591393 := by
  decide +kernel
/-- Cell 6 at j = 1129: u = 99 + 1129*128 = 144611, B = 83296018, arrivals 166/155. -/
theorem cell6_arrivals :
    iter 166 83296018 = 1 ∧ iter 155 749664161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83296018 ↔ P 749664161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 83296018 ≠ iter k 749664161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1129: u = 35 + 1129*256 = 289059, B = 166498066, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 166498066 = 1 ∧ iter 124 1498482593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166498066 ↔ P 1498482593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 25002911. -/
theorem cell7_meet : iter 17 166498066 = iter 17 1498482593 := by
  decide +kernel
/-- Cell 8 at j = 1129: u = 419 + 1129*512 = 578467, B = 333197074, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 333197074 = 1 ∧ iter 157 2998773665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333197074 ↔ P 2998773665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 18763499. -/
theorem cell8_meet : iter 20 333197074 = iter 20 2998773665 := by
  decide +kernel
/-- Cell 9 at j = 1129: u = 675 + 1129*1024 = 1156771, B = 666300178, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 666300178 = 1 ∧ iter 158 5996701601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666300178 ↔ P 5996701601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 18760853. -/
theorem cell9_meet : iter 21 666300178 = iter 21 5996701601 := by
  decide +kernel
/-- Cell 10 at j = 1129: u = 163 + 1129*2048 = 2312355, B = 1331916562, arrivals 124/127. -/
theorem cell10_arrivals :
    iter 124 1331916562 = 1 ∧ iter 127 11987249057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1331916562 ↔ P 11987249057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1331916562 ≠ iter k 11987249057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1129: u = 1187 + 1129*4096 = 4625571, B = 2664328978, arrivals 95/95. -/
theorem cell11_arrivals :
    iter 95 2664328978 = 1 ∧ iter 95 23978960801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2664328978 ↔ P 23978960801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 33005. -/
theorem cell11_meet : iter 48 2664328978 = iter 48 23978960801 := by
  decide +kernel
/-- Cell 12 at j = 1129: u = 7331 + 1129*8192 = 9256099, B = 5331513106, arrivals 153/199. -/
theorem cell12_arrivals :
    iter 153 5331513106 = 1 ∧ iter 199 47983617953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5331513106 ↔ P 47983617953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 5331513106 = iter 198 47983617953 := by
  decide +kernel
/-- Cell 13 at j = 1129: u = 3235 + 1129*16384 = 18500771, B = 10656444178, arrivals 81/173. -/
theorem cell13_arrivals :
    iter 81 10656444178 = 1 ∧ iter 173 95907997601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10656444178 ↔ P 95907997601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 10656444178 = iter 172 95907997601 := by
  decide +kernel
/-- Cell 14 at j = 1129: u = 11427 + 1129*32768 = 37006499, B = 21315743506, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 21315743506 = 1 ∧ iter 193 191841691553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21315743506 ↔ P 191841691553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 100, value 977798. -/
theorem cell14_meet : iter 100 21315743506 = iter 100 191841691553 := by
  decide +kernel
/-- Cell 16 at j = 1129: u = 27811 + 1129*131072 = 148008099, B = 85252665106, arrivals 149/195. -/
theorem cell16_arrivals :
    iter 149 85252665106 = 1 ∧ iter 195 767273985953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85252665106 ↔ P 767273985953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 85252665106 = iter 194 767273985953 := by
  decide +kernel
/-- Cell 17 at j = 1129: u = 224419 + 1129*262144 = 296184995, B = 170602557202, arrivals 104/158. -/
theorem cell17_arrivals :
    iter 104 170602557202 = 1 ∧ iter 158 1535423014817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170602557202 ↔ P 1535423014817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 170602557202 = iter 157 1535423014817 := by
  decide +kernel
/-- Cell 18 at j = 1129: u = 93347 + 1129*524288 = 592014499, B = 341000351506, arrivals 151/308. -/
theorem cell18_arrivals :
    iter 151 341000351506 = 1 ∧ iter 308 3069003163553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341000351506 ↔ P 3069003163553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 341000351506 ≠ iter k 3069003163553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1129: u = 409824419 + 1129*452984832 = 511829699747, B = 294813907054354, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 294813907054354 = 1 ∧ iter 164 2653325163489185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294813907054354 ↔ P 2653325163489185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 124, value 7256. -/
theorem cell28_meet : iter 124 294813907054354 = iter 124 2653325163489185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1129: [1, 2, 6, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2601874 ≠ iter k 23416865 ∧
    iter k 5206546 ≠ iter k 46858913 ∧
    iter k 83296018 ≠ iter k 749664161 ∧
    iter k 1331916562 ≠ iter k 11987249057 ∧
    iter k 341000351506 ≠ iter k 3069003163553 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1129
