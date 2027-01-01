set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 981.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 981, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 981 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 981.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ981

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










/-- Cell 0 at j = 981: u = 0 + 981*2 = 1962, B = 1130194, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 1130194 = 1 ∧ iter 106 10171745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130194 ↔ P 10171745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 40826. -/
theorem cell0_meet : iter 46 1130194 = iter 46 10171745 := by
  decide +kernel
/-- Cell 1 at j = 981: u = 1 + 981*4 = 3925, B = 2260882, arrivals 91/202. -/
theorem cell1_arrivals :
    iter 91 2260882 = 1 ∧ iter 202 20347937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2260882 ↔ P 20347937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2260882 ≠ iter k 20347937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 981: u = 7 + 981*8 = 7855, B = 4524562, arrivals 165/173. -/
theorem cell2_arrivals :
    iter 165 4524562 = 1 ∧ iter 173 40721057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4524562 ↔ P 40721057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 4524562 = iter 172 40721057 := by
  decide +kernel
/-- Cell 3 at j = 981: u = 11 + 981*16 = 15707, B = 9047314, arrivals 166/166. -/
theorem cell3_arrivals :
    iter 166 9047314 = 1 ∧ iter 166 81425825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9047314 ↔ P 81425825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 15320. -/
theorem cell3_meet : iter 52 9047314 = iter 52 81425825 := by
  decide +kernel
/-- Cell 4 at j = 981: u = 19 + 981*32 = 31411, B = 18092818, arrivals 167/167. -/
theorem cell4_arrivals :
    iter 167 18092818 = 1 ∧ iter 167 162835361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18092818 ↔ P 162835361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 20. -/
theorem cell4_meet : iter 161 18092818 = iter 161 162835361 := by
  decide +kernel
/-- Cell 5 at j = 981: u = 3 + 981*64 = 62787, B = 36165394, arrivals 168/95. -/
theorem cell5_arrivals :
    iter 168 36165394 = 1 ∧ iter 95 325488545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36165394 ↔ P 325488545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36165394 ≠ iter k 325488545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 981: u = 99 + 981*128 = 125667, B = 72384274, arrivals 177/169. -/
theorem cell6_arrivals :
    iter 177 72384274 = 1 ∧ iter 169 651458465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72384274 ↔ P 651458465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 72384274 = iter 176 651458465 := by
  decide +kernel
/-- Cell 7 at j = 981: u = 35 + 981*256 = 251171, B = 144674578, arrivals 254/143. -/
theorem cell7_arrivals :
    iter 254 144674578 = 1 ∧ iter 143 1302071201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144674578 ↔ P 1302071201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 144674578 ≠ iter k 1302071201 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 981: u = 419 + 981*512 = 502691, B = 289550098, arrivals 152/125. -/
theorem cell8_arrivals :
    iter 152 289550098 = 1 ∧ iter 125 2605950881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289550098 ↔ P 2605950881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 289550098 ≠ iter k 2605950881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 981: u = 675 + 981*1024 = 1005219, B = 579006226, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 579006226 = 1 ∧ iter 107 5211056033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579006226 ↔ P 5211056033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 12227204. -/
theorem cell9_meet : iter 23 579006226 = iter 23 5211056033 := by
  decide +kernel
/-- Cell 10 at j = 981: u = 163 + 981*2048 = 2009251, B = 1157328658, arrivals 157/154. -/
theorem cell10_arrivals :
    iter 157 1157328658 = 1 ∧ iter 154 10415957921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157328658 ↔ P 10415957921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1157328658 ≠ iter k 10415957921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 981: u = 1187 + 981*4096 = 4019363, B = 2315153170, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 2315153170 = 1 ∧ iter 174 20836378529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2315153170 ↔ P 20836378529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 81, value 3881. -/
theorem cell11_meet : iter 81 2315153170 = iter 81 20836378529 := by
  decide +kernel
/-- Cell 12 at j = 981: u = 7331 + 981*8192 = 8043683, B = 4633161490, arrivals 118/121. -/
theorem cell12_arrivals :
    iter 118 4633161490 = 1 ∧ iter 121 41698453409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4633161490 ↔ P 41698453409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4633161490 ≠ iter k 41698453409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 981: u = 3235 + 981*16384 = 16075939, B = 9259740946, arrivals 233/214. -/
theorem cell13_arrivals :
    iter 233 9259740946 = 1 ∧ iter 214 83337668513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9259740946 ↔ P 83337668513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9259740946 ≠ iter k 83337668513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 981: u = 11427 + 981*32768 = 32156835, B = 18522337042, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 18522337042 = 1 ∧ iter 177 166701033377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18522337042 ↔ P 166701033377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 5528. -/
theorem cell14_meet : iter 93 18522337042 = iter 93 166701033377 := by
  decide +kernel
/-- Cell 16 at j = 981: u = 27811 + 981*131072 = 128609443, B = 74079039250, arrivals 133/171. -/
theorem cell16_arrivals :
    iter 133 74079039250 = 1 ∧ iter 171 666711353249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74079039250 ↔ P 666711353249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 74079039250 = iter 170 666711353249 := by
  decide +kernel
/-- Cell 17 at j = 981: u = 224419 + 981*262144 = 257387683, B = 148255305490, arrivals 134/161. -/
theorem cell17_arrivals :
    iter 134 148255305490 = 1 ∧ iter 161 1334297749409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148255305490 ↔ P 1334297749409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 148255305490 ≠ iter k 1334297749409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 981: u = 93347 + 981*524288 = 514419875, B = 296305848082, arrivals 181/173. -/
theorem cell18_arrivals :
    iter 181 296305848082 = 1 ∧ iter 173 2666752632737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296305848082 ↔ P 2666752632737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 296305848082 = iter 180 2666752632737 := by
  decide +kernel
/-- Cell 28 at j = 981: u = 409824419 + 981*452984832 = 444787944611, B = 256197856096018, arrivals 194/167. -/
theorem cell28_arrivals :
    iter 194 256197856096018 = 1 ∧ iter 167 2305780704864161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256197856096018 ↔ P 2305780704864161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 256197856096018 ≠ iter k 2305780704864161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 981: [1, 5, 7, 8, 10, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2260882 ≠ iter k 20347937 ∧
    iter k 36165394 ≠ iter k 325488545 ∧
    iter k 144674578 ≠ iter k 1302071201 ∧
    iter k 289550098 ≠ iter k 2605950881 ∧
    iter k 1157328658 ≠ iter k 10415957921 ∧
    iter k 4633161490 ≠ iter k 41698453409 ∧
    iter k 9259740946 ≠ iter k 83337668513 ∧
    iter k 148255305490 ≠ iter k 1334297749409 ∧
    iter k 256197856096018 ≠ iter k 2305780704864161 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ981
