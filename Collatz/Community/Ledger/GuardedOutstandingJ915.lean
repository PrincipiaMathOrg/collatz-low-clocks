set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 915.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 915, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 915 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 915.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ915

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










/-- Cell 0 at j = 915: u = 0 + 915*2 = 1830, B = 1054162, arrivals 74/71. -/
theorem cell0_arrivals :
    iter 74 1054162 = 1 ∧ iter 71 9487457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054162 ↔ P 9487457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1054162 ≠ iter k 9487457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 915: u = 1 + 915*4 = 3661, B = 2108818, arrivals 72/175. -/
theorem cell1_arrivals :
    iter 72 2108818 = 1 ∧ iter 175 18979361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2108818 ↔ P 18979361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2108818 ≠ iter k 18979361 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 915: u = 7 + 915*8 = 7327, B = 4220434, arrivals 119/138. -/
theorem cell2_arrivals :
    iter 119 4220434 = 1 ∧ iter 138 37983905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4220434 ↔ P 37983905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4220434 ≠ iter k 37983905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 915: u = 11 + 915*16 = 14651, B = 8439058, arrivals 131/120. -/
theorem cell3_arrivals :
    iter 131 8439058 = 1 ∧ iter 120 75951521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8439058 ↔ P 75951521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8439058 ≠ iter k 75951521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 915: u = 19 + 915*32 = 29299, B = 16876306, arrivals 105/105. -/
theorem cell4_arrivals :
    iter 105 16876306 = 1 ∧ iter 105 151886753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16876306 ↔ P 151886753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 911. -/
theorem cell4_meet : iter 76 16876306 = iter 76 151886753 := by
  decide +kernel
/-- Cell 5 at j = 915: u = 3 + 915*64 = 58563, B = 33732370, arrivals 114/190. -/
theorem cell5_arrivals :
    iter 114 33732370 = 1 ∧ iter 190 303591329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33732370 ↔ P 303591329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 33732370 = iter 189 303591329 := by
  decide +kernel
/-- Cell 6 at j = 915: u = 99 + 915*128 = 117219, B = 67518226, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 67518226 = 1 ∧ iter 142 607664033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67518226 ↔ P 607664033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 87, value 11603. -/
theorem cell6_meet : iter 87 67518226 = iter 87 607664033 := by
  decide +kernel
/-- Cell 7 at j = 915: u = 35 + 915*256 = 234275, B = 134942482, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 134942482 = 1 ∧ iter 124 1214482337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134942482 ↔ P 1214482337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 45594515. -/
theorem cell7_meet : iter 19 134942482 = iter 19 1214482337 := by
  decide +kernel
/-- Cell 8 at j = 915: u = 419 + 915*512 = 468899, B = 270085906, arrivals 93/125. -/
theorem cell8_arrivals :
    iter 93 270085906 = 1 ∧ iter 125 2430773153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270085906 ↔ P 2430773153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 124, value 2. -/
theorem cell8_meet : iter 124 270085906 = iter 124 2430773153 := by
  decide +kernel
/-- Cell 9 at j = 915: u = 675 + 915*1024 = 937635, B = 540077842, arrivals 137/183. -/
theorem cell9_arrivals :
    iter 137 540077842 = 1 ∧ iter 183 4860700577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540077842 ↔ P 4860700577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 540077842 = iter 182 4860700577 := by
  decide +kernel
/-- Cell 10 at j = 915: u = 163 + 915*2048 = 1874083, B = 1079471890, arrivals 165/222. -/
theorem cell10_arrivals :
    iter 165 1079471890 = 1 ∧ iter 222 9715247009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079471890 ↔ P 9715247009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1079471890 ≠ iter k 9715247009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 915: u = 1187 + 915*4096 = 3749027, B = 2159439634, arrivals 85/212. -/
theorem cell11_arrivals :
    iter 85 2159439634 = 1 ∧ iter 212 19434956705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2159439634 ↔ P 19434956705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2159439634 ≠ iter k 19434956705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 915: u = 7331 + 915*8192 = 7503011, B = 4321734418, arrivals 148/151. -/
theorem cell12_arrivals :
    iter 148 4321734418 = 1 ∧ iter 151 38895609761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4321734418 ↔ P 38895609761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4321734418 ≠ iter k 38895609761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 915: u = 3235 + 915*16384 = 14994595, B = 8636886802, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 8636886802 = 1 ∧ iter 152 77731981217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8636886802 ↔ P 77731981217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 101, value 66035. -/
theorem cell13_meet : iter 101 8636886802 = iter 101 77731981217 := by
  decide +kernel
/-- Cell 14 at j = 915: u = 11427 + 915*32768 = 29994147, B = 17276628754, arrivals 85/153. -/
theorem cell14_arrivals :
    iter 85 17276628754 = 1 ∧ iter 153 155489658785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17276628754 ↔ P 155489658785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 17276628754 = iter 152 155489658785 := by
  decide +kernel
/-- Cell 16 at j = 915: u = 27811 + 915*131072 = 119958691, B = 69096206098, arrivals 274/190. -/
theorem cell16_arrivals :
    iter 274 69096206098 = 1 ∧ iter 190 621865854881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69096206098 ↔ P 621865854881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 273, value 2. -/
theorem cell16_meet : iter 273 69096206098 = iter 273 621865854881 := by
  decide +kernel
/-- Cell 17 at j = 915: u = 224419 + 915*262144 = 240086179, B = 138289639186, arrivals 156/294. -/
theorem cell17_arrivals :
    iter 156 138289639186 = 1 ∧ iter 294 1244606752673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138289639186 ↔ P 1244606752673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 293, value 2. -/
theorem cell17_meet : iter 293 138289639186 = iter 293 1244606752673 := by
  decide +kernel
/-- Cell 18 at j = 915: u = 93347 + 915*524288 = 479816867, B = 276374515474, arrivals 119/219. -/
theorem cell18_arrivals :
    iter 119 276374515474 = 1 ∧ iter 219 2487370639265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276374515474 ↔ P 2487370639265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 276374515474 = iter 218 2487370639265 := by
  decide +kernel
/-- Cell 28 at j = 915: u = 409824419 + 915*452984832 = 414890945699, B = 238977184722706, arrivals 216/292. -/
theorem cell28_arrivals :
    iter 216 238977184722706 = 1 ∧ iter 292 2150794662504353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238977184722706 ↔ P 2150794662504353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 238977184722706 = iter 291 2150794662504353 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 915: [0, 1, 2, 3, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1054162 ≠ iter k 9487457 ∧
    iter k 2108818 ≠ iter k 18979361 ∧
    iter k 4220434 ≠ iter k 37983905 ∧
    iter k 8439058 ≠ iter k 75951521 ∧
    iter k 1079471890 ≠ iter k 9715247009 ∧
    iter k 2159439634 ≠ iter k 19434956705 ∧
    iter k 4321734418 ≠ iter k 38895609761 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ915
