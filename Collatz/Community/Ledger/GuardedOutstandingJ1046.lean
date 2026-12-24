set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1046.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1046, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1046 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1046.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1046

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










/-- Cell 0 at j = 1046: u = 0 + 1046*2 = 2092, B = 1205074, arrivals 87/133. -/
theorem cell0_arrivals :
    iter 87 1205074 = 1 ∧ iter 133 10845665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205074 ↔ P 10845665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 1205074 = iter 132 10845665 := by
  decide +kernel
/-- Cell 1 at j = 1046: u = 1 + 1046*4 = 4185, B = 2410642, arrivals 64/64. -/
theorem cell1_arrivals :
    iter 64 2410642 = 1 ∧ iter 64 21695777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2410642 ↔ P 21695777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 241337. -/
theorem cell1_meet : iter 16 2410642 = iter 16 21695777 := by
  decide +kernel
/-- Cell 2 at j = 1046: u = 7 + 1046*8 = 8375, B = 4824082, arrivals 70/116. -/
theorem cell2_arrivals :
    iter 70 4824082 = 1 ∧ iter 116 43416737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4824082 ↔ P 43416737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 4824082 = iter 115 43416737 := by
  decide +kernel
/-- Cell 3 at j = 1046: u = 11 + 1046*16 = 16747, B = 9646354, arrivals 136/136. -/
theorem cell3_arrivals :
    iter 136 9646354 = 1 ∧ iter 136 86817185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9646354 ↔ P 86817185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 38. -/
theorem cell3_meet : iter 121 9646354 = iter 121 86817185 := by
  decide +kernel
/-- Cell 4 at j = 1046: u = 19 + 1046*32 = 33491, B = 19290898, arrivals 129/83. -/
theorem cell4_arrivals :
    iter 129 19290898 = 1 ∧ iter 83 173618081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19290898 ↔ P 173618081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 19290898 = iter 128 173618081 := by
  decide +kernel
/-- Cell 5 at j = 1046: u = 3 + 1046*64 = 66947, B = 38561554, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 38561554 = 1 ∧ iter 92 347053985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38561554 ↔ P 347053985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 47, value 25796. -/
theorem cell5_meet : iter 47 38561554 = iter 47 347053985 := by
  decide +kernel
/-- Cell 6 at j = 1046: u = 99 + 1046*128 = 133987, B = 77176594, arrivals 150/139. -/
theorem cell6_arrivals :
    iter 150 77176594 = 1 ∧ iter 139 694589345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77176594 ↔ P 694589345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 77176594 ≠ iter k 694589345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1046: u = 35 + 1046*256 = 267811, B = 154259218, arrivals 94/170. -/
theorem cell7_arrivals :
    iter 94 154259218 = 1 ∧ iter 170 1388332961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154259218 ↔ P 1388332961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 154259218 = iter 169 1388332961 := by
  decide +kernel
/-- Cell 8 at j = 1046: u = 419 + 1046*512 = 535971, B = 308719378, arrivals 252/95. -/
theorem cell8_arrivals :
    iter 252 308719378 = 1 ∧ iter 95 2778474401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308719378 ↔ P 2778474401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 308719378 ≠ iter k 2778474401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1046: u = 675 + 1046*1024 = 1071779, B = 617344786, arrivals 172/161. -/
theorem cell9_arrivals :
    iter 172 617344786 = 1 ∧ iter 161 5556103073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617344786 ↔ P 5556103073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 617344786 ≠ iter k 5556103073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1046: u = 163 + 1046*2048 = 2142371, B = 1234005778, arrivals 200/200. -/
theorem cell10_arrivals :
    iter 200 1234005778 = 1 ∧ iter 200 11106052001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234005778 ↔ P 11106052001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 112, value 3359. -/
theorem cell10_meet : iter 112 1234005778 = iter 112 11106052001 := by
  decide +kernel
/-- Cell 11 at j = 1046: u = 1187 + 1046*4096 = 4285603, B = 2468507410, arrivals 74/201. -/
theorem cell11_arrivals :
    iter 74 2468507410 = 1 ∧ iter 201 22216566689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2468507410 ↔ P 22216566689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2468507410 ≠ iter k 22216566689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1046: u = 7331 + 1046*8192 = 8576163, B = 4939869970, arrivals 156/107. -/
theorem cell12_arrivals :
    iter 156 4939869970 = 1 ∧ iter 107 44458829729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4939869970 ↔ P 44458829729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4939869970 ≠ iter k 44458829729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1046: u = 3235 + 1046*16384 = 17140899, B = 9873157906, arrivals 176/146. -/
theorem cell13_arrivals :
    iter 176 9873157906 = 1 ∧ iter 146 88858421153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9873157906 ↔ P 88858421153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 9873157906 = iter 175 88858421153 := by
  decide +kernel
/-- Cell 14 at j = 1046: u = 11427 + 1046*32768 = 34286755, B = 19749170962, arrivals 185/193. -/
theorem cell14_arrivals :
    iter 185 19749170962 = 1 ∧ iter 193 177742538657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19749170962 ↔ P 177742538657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 19749170962 = iter 192 177742538657 := by
  decide +kernel
/-- Cell 16 at j = 1046: u = 27811 + 1046*131072 = 137129123, B = 78986374930, arrivals 168/103. -/
theorem cell16_arrivals :
    iter 168 78986374930 = 1 ∧ iter 103 710877374369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78986374930 ↔ P 710877374369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 78986374930 ≠ iter k 710877374369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1046: u = 224419 + 1046*262144 = 274427043, B = 158069976850, arrivals 104/177. -/
theorem cell17_arrivals :
    iter 104 158069976850 = 1 ∧ iter 177 1422629791649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158069976850 ↔ P 1422629791649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 158069976850 ≠ iter k 1422629791649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1046: u = 93347 + 1046*524288 = 548498595, B = 315935190802, arrivals 189/181. -/
theorem cell18_arrivals :
    iter 189 315935190802 = 1 ∧ iter 181 2843416717217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315935190802 ↔ P 2843416717217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 315935190802 = iter 188 2843416717217 := by
  decide +kernel
/-- Cell 28 at j = 1046: u = 409824419 + 1046*452984832 = 474231958691, B = 273157608206098, arrivals 183/167. -/
theorem cell28_arrivals :
    iter 183 273157608206098 = 1 ∧ iter 167 2458418473854881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273157608206098 ↔ P 2458418473854881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 2. -/
theorem cell28_meet : iter 182 273157608206098 = iter 182 2458418473854881 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1046: [6, 8, 9, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 77176594 ≠ iter k 694589345 ∧
    iter k 308719378 ≠ iter k 2778474401 ∧
    iter k 617344786 ≠ iter k 5556103073 ∧
    iter k 2468507410 ≠ iter k 22216566689 ∧
    iter k 4939869970 ≠ iter k 44458829729 ∧
    iter k 78986374930 ≠ iter k 710877374369 ∧
    iter k 158069976850 ≠ iter k 1422629791649 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1046
