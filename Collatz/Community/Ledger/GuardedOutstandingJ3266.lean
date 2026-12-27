set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3266.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3266, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3266 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3266.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3266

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










/-- Cell 0 at j = 3266: u = 0 + 3266*2 = 6532, B = 3762514, arrivals 133/179. -/
theorem cell0_arrivals :
    iter 133 3762514 = 1 ∧ iter 179 33862625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3762514 ↔ P 33862625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 3762514 = iter 178 33862625 := by
  decide +kernel
/-- Cell 1 at j = 3266: u = 1 + 3266*4 = 13065, B = 7525522, arrivals 161/123. -/
theorem cell1_arrivals :
    iter 161 7525522 = 1 ∧ iter 123 67729697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7525522 ↔ P 67729697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7525522 = iter 160 67729697 := by
  decide +kernel
/-- Cell 2 at j = 3266: u = 7 + 3266*8 = 26135, B = 15053842, arrivals 108/135. -/
theorem cell2_arrivals :
    iter 108 15053842 = 1 ∧ iter 135 135484577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15053842 ↔ P 135484577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15053842 ≠ iter k 135484577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3266: u = 11 + 3266*16 = 52267, B = 30105874, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 30105874 = 1 ∧ iter 109 270952865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30105874 ↔ P 270952865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 135938. -/
theorem cell3_meet : iter 49 30105874 = iter 49 270952865 := by
  decide +kernel
/-- Cell 4 at j = 3266: u = 19 + 3266*32 = 104531, B = 60209938, arrivals 183/80. -/
theorem cell4_arrivals :
    iter 183 60209938 = 1 ∧ iter 80 541889441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60209938 ↔ P 541889441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60209938 ≠ iter k 541889441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3266: u = 3 + 3266*64 = 209027, B = 120399634, arrivals 222/165. -/
theorem cell5_arrivals :
    iter 222 120399634 = 1 ∧ iter 165 1083596705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120399634 ↔ P 1083596705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 120399634 ≠ iter k 1083596705 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3266: u = 99 + 3266*128 = 418147, B = 240852754, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 240852754 = 1 ∧ iter 112 2167674785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240852754 ↔ P 2167674785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 83, value 911. -/
theorem cell6_meet : iter 83 240852754 = iter 83 2167674785 := by
  decide +kernel
/-- Cell 7 at j = 3266: u = 35 + 3266*256 = 836131, B = 481611538, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 481611538 = 1 ∧ iter 129 4334503841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481611538 ↔ P 4334503841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 1161101. -/
theorem cell7_meet : iter 61 481611538 = iter 61 4334503841 := by
  decide +kernel
/-- Cell 8 at j = 3266: u = 419 + 3266*512 = 1672611, B = 963424018, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 963424018 = 1 ∧ iter 149 8670816161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963424018 ↔ P 8670816161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 77, value 697592. -/
theorem cell8_meet : iter 77 963424018 = iter 77 8670816161 := by
  decide +kernel
/-- Cell 9 at j = 3266: u = 675 + 3266*1024 = 3345059, B = 1926754066, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1926754066 = 1 ∧ iter 188 17340786593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1926754066 ↔ P 17340786593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 111, value 389. -/
theorem cell9_meet : iter 111 1926754066 = iter 111 17340786593 := by
  decide +kernel
/-- Cell 10 at j = 3266: u = 163 + 3266*2048 = 6688931, B = 3852824338, arrivals 189/170. -/
theorem cell10_arrivals :
    iter 189 3852824338 = 1 ∧ iter 170 34675419041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3852824338 ↔ P 34675419041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3852824338 ≠ iter k 34675419041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3266: u = 1187 + 3266*4096 = 13378723, B = 7706144530, arrivals 171/152. -/
theorem cell11_arrivals :
    iter 171 7706144530 = 1 ∧ iter 152 69355300769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7706144530 ↔ P 69355300769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7706144530 ≠ iter k 69355300769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3266: u = 7331 + 3266*8192 = 26762403, B = 15415144210, arrivals 118/183. -/
theorem cell12_arrivals :
    iter 118 15415144210 = 1 ∧ iter 183 138736297889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15415144210 ↔ P 138736297889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15415144210 ≠ iter k 138736297889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3266: u = 3235 + 3266*16384 = 53513379, B = 30823706386, arrivals 192/192. -/
theorem cell13_arrivals :
    iter 192 30823706386 = 1 ∧ iter 192 277413357473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30823706386 ↔ P 277413357473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 115, value 389. -/
theorem cell13_meet : iter 115 30823706386 = iter 115 277413357473 := by
  decide +kernel
/-- Cell 14 at j = 3266: u = 11427 + 3266*32768 = 107031715, B = 61650267922, arrivals 231/193. -/
theorem cell14_arrivals :
    iter 231 61650267922 = 1 ∧ iter 193 554852411297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61650267922 ↔ P 554852411297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 61650267922 = iter 230 554852411297 := by
  decide +kernel
/-- Cell 16 at j = 3266: u = 27811 + 3266*131072 = 428108963, B = 246590762770, arrivals 157/195. -/
theorem cell16_arrivals :
    iter 157 246590762770 = 1 ∧ iter 195 2219316864929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246590762770 ↔ P 2219316864929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 246590762770 = iter 194 2219316864929 := by
  decide +kernel
/-- Cell 17 at j = 3266: u = 224419 + 3266*262144 = 856386723, B = 493278752530, arrivals 180/242. -/
theorem cell17_arrivals :
    iter 180 493278752530 = 1 ∧ iter 242 4439508772769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493278752530 ↔ P 4439508772769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 493278752530 = iter 241 4439508772769 := by
  decide +kernel
/-- Cell 18 at j = 3266: u = 93347 + 3266*524288 = 1712417955, B = 986352742162, arrivals 197/281. -/
theorem cell18_arrivals :
    iter 197 986352742162 = 1 ∧ iter 281 8877174679457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986352742162 ↔ P 8877174679457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 280, value 2. -/
theorem cell18_meet : iter 280 986352742162 = iter 280 8877174679457 := by
  decide +kernel
/-- Cell 28 at j = 3266: u = 409824419 + 3266*452984832 = 1479858285731, B = 852398372581138, arrivals 129/221. -/
theorem cell28_arrivals :
    iter 129 852398372581138 = 1 ∧ iter 221 7671585353230241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852398372581138 ↔ P 7671585353230241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 852398372581138 = iter 220 7671585353230241 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3266: [2, 4, 5, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15053842 ≠ iter k 135484577 ∧
    iter k 60209938 ≠ iter k 541889441 ∧
    iter k 120399634 ≠ iter k 1083596705 ∧
    iter k 3852824338 ≠ iter k 34675419041 ∧
    iter k 7706144530 ≠ iter k 69355300769 ∧
    iter k 15415144210 ≠ iter k 138736297889 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3266
