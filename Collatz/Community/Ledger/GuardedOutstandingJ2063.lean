set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2063.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2063, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2063 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2063.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2063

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










/-- Cell 0 at j = 2063: u = 0 + 2063*2 = 4126, B = 2376658, arrivals 126/99. -/
theorem cell0_arrivals :
    iter 126 2376658 = 1 ∧ iter 99 21389921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2376658 ↔ P 21389921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2376658 ≠ iter k 21389921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2063: u = 1 + 2063*4 = 8253, B = 4753810, arrivals 54/100. -/
theorem cell1_arrivals :
    iter 54 4753810 = 1 ∧ iter 100 42784289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4753810 ↔ P 42784289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 2. -/
theorem cell1_meet : iter 99 4753810 = iter 99 42784289 := by
  decide +kernel
/-- Cell 2 at j = 2063: u = 7 + 2063*8 = 16511, B = 9510418, arrivals 109/109. -/
theorem cell2_arrivals :
    iter 109 9510418 = 1 ∧ iter 109 85593761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9510418 ↔ P 85593761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 69, value 7256. -/
theorem cell2_meet : iter 69 9510418 = iter 69 85593761 := by
  decide +kernel
/-- Cell 3 at j = 2063: u = 11 + 2063*16 = 33019, B = 19019026, arrivals 72/110. -/
theorem cell3_arrivals :
    iter 72 19019026 = 1 ∧ iter 110 171171233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19019026 ↔ P 171171233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 19019026 = iter 109 171171233 := by
  decide +kernel
/-- Cell 4 at j = 2063: u = 19 + 2063*32 = 66035, B = 38036242, arrivals 111/119. -/
theorem cell4_arrivals :
    iter 111 38036242 = 1 ∧ iter 119 342326177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38036242 ↔ P 342326177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 38036242 = iter 118 342326177 := by
  decide +kernel
/-- Cell 5 at j = 2063: u = 3 + 2063*64 = 132035, B = 76052242, arrivals 104/104. -/
theorem cell5_arrivals :
    iter 104 76052242 = 1 ∧ iter 104 684470177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76052242 ↔ P 684470177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 75, value 911. -/
theorem cell5_meet : iter 75 76052242 = iter 75 684470177 := by
  decide +kernel
/-- Cell 6 at j = 2063: u = 99 + 2063*128 = 264163, B = 152157970, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 152157970 = 1 ∧ iter 113 1369421729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152157970 ↔ P 1369421729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 5790305. -/
theorem cell6_meet : iter 38 152157970 = iter 38 1369421729 := by
  decide +kernel
/-- Cell 7 at j = 2063: u = 35 + 2063*256 = 528163, B = 304221970, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 304221970 = 1 ∧ iter 90 2737997729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304221970 ↔ P 2737997729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 68527235. -/
theorem cell7_meet : iter 18 304221970 = iter 18 2737997729 := by
  decide +kernel
/-- Cell 8 at j = 2063: u = 419 + 2063*512 = 1056675, B = 608644882, arrivals 180/161. -/
theorem cell8_arrivals :
    iter 180 608644882 = 1 ∧ iter 161 5477803937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608644882 ↔ P 5477803937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 608644882 ≠ iter k 5477803937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2063: u = 675 + 2063*1024 = 2113187, B = 1217195794, arrivals 124/108. -/
theorem cell9_arrivals :
    iter 124 1217195794 = 1 ∧ iter 108 10954762145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217195794 ↔ P 10954762145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 123, value 2. -/
theorem cell9_meet : iter 123 1217195794 = iter 123 10954762145 := by
  decide +kernel
/-- Cell 10 at j = 2063: u = 163 + 2063*2048 = 4225187, B = 2433707794, arrivals 190/193. -/
theorem cell10_arrivals :
    iter 190 2433707794 = 1 ∧ iter 193 21903370145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2433707794 ↔ P 21903370145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2433707794 ≠ iter k 21903370145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2063: u = 1187 + 2063*4096 = 8451235, B = 4867911442, arrivals 194/126. -/
theorem cell11_arrivals :
    iter 194 4867911442 = 1 ∧ iter 126 43811202977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4867911442 ↔ P 43811202977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 4867911442 = iter 193 43811202977 := by
  decide +kernel
/-- Cell 12 at j = 2063: u = 7331 + 2063*8192 = 16907427, B = 9738678034, arrivals 127/119. -/
theorem cell12_arrivals :
    iter 127 9738678034 = 1 ∧ iter 119 87648102305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9738678034 ↔ P 87648102305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 126, value 2. -/
theorem cell12_meet : iter 126 9738678034 = iter 126 87648102305 := by
  decide +kernel
/-- Cell 13 at j = 2063: u = 3235 + 2063*16384 = 33803427, B = 19470774034, arrivals 96/193. -/
theorem cell13_arrivals :
    iter 96 19470774034 = 1 ∧ iter 193 175236966305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19470774034 ↔ P 175236966305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19470774034 ≠ iter k 175236966305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2063: u = 11427 + 2063*32768 = 67611811, B = 38944403218, arrivals 97/262. -/
theorem cell14_arrivals :
    iter 97 38944403218 = 1 ∧ iter 262 350499628961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38944403218 ↔ P 350499628961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38944403218 ≠ iter k 350499628961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2063: u = 27811 + 2063*131072 = 270429347, B = 155767303954, arrivals 153/215. -/
theorem cell16_arrivals :
    iter 153 155767303954 = 1 ∧ iter 215 1401905735585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155767303954 ↔ P 1401905735585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 2. -/
theorem cell16_meet : iter 214 155767303954 = iter 214 1401905735585 := by
  decide +kernel
/-- Cell 17 at j = 2063: u = 224419 + 2063*262144 = 541027491, B = 311631834898, arrivals 100/189. -/
theorem cell17_arrivals :
    iter 100 311631834898 = 1 ∧ iter 189 2804686514081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311631834898 ↔ P 2804686514081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 311631834898 ≠ iter k 2804686514081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2063: u = 93347 + 2063*524288 = 1081699491, B = 623058906898, arrivals 198/228. -/
theorem cell18_arrivals :
    iter 198 623058906898 = 1 ∧ iter 228 5607530162081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623058906898 ↔ P 5607530162081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 2. -/
theorem cell18_meet : iter 227 623058906898 = iter 227 5607530162081 := by
  decide +kernel
/-- Cell 28 at j = 2063: u = 409824419 + 2063*452984832 = 934917532835, B = 538512498913042, arrivals 279/222. -/
theorem cell28_arrivals :
    iter 279 538512498913042 = 1 ∧ iter 222 4846612490217377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538512498913042 ↔ P 4846612490217377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 538512498913042 ≠ iter k 4846612490217377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2063: [0, 8, 10, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2376658 ≠ iter k 21389921 ∧
    iter k 608644882 ≠ iter k 5477803937 ∧
    iter k 2433707794 ≠ iter k 21903370145 ∧
    iter k 19470774034 ≠ iter k 175236966305 ∧
    iter k 38944403218 ≠ iter k 350499628961 ∧
    iter k 311631834898 ≠ iter k 2804686514081 ∧
    iter k 538512498913042 ≠ iter k 4846612490217377 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2063
