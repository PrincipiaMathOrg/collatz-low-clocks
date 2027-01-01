set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2984.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2984, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2984 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2984.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2984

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










/-- Cell 0 at j = 2984: u = 0 + 2984*2 = 5968, B = 3437650, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3437650 = 1 ∧ iter 87 30938849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3437650 ↔ P 30938849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 22970. -/
theorem cell0_meet : iter 31 3437650 = iter 31 30938849 := by
  decide +kernel
/-- Cell 1 at j = 2984: u = 1 + 2984*4 = 11937, B = 6875794, arrivals 80/91. -/
theorem cell1_arrivals :
    iter 80 6875794 = 1 ∧ iter 91 61882145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6875794 ↔ P 61882145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6875794 ≠ iter k 61882145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2984: u = 7 + 2984*8 = 23879, B = 13754386, arrivals 230/92. -/
theorem cell2_arrivals :
    iter 230 13754386 = 1 ∧ iter 92 123789473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13754386 ↔ P 123789473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 229, value 2. -/
theorem cell2_meet : iter 229 13754386 = iter 229 123789473 := by
  decide +kernel
/-- Cell 3 at j = 2984: u = 11 + 2984*16 = 47755, B = 27506962, arrivals 204/128. -/
theorem cell3_arrivals :
    iter 204 27506962 = 1 ∧ iter 128 247562657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27506962 ↔ P 247562657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 203, value 2. -/
theorem cell3_meet : iter 203 27506962 = iter 203 247562657 := by
  decide +kernel
/-- Cell 4 at j = 2984: u = 19 + 2984*32 = 95507, B = 55012114, arrivals 94/129. -/
theorem cell4_arrivals :
    iter 94 55012114 = 1 ∧ iter 129 495109025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55012114 ↔ P 495109025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55012114 ≠ iter k 495109025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2984: u = 3 + 2984*64 = 190979, B = 110003986, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 110003986 = 1 ∧ iter 149 990035873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110003986 ↔ P 990035873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 26460614. -/
theorem cell5_meet : iter 29 110003986 = iter 29 990035873 := by
  decide +kernel
/-- Cell 6 at j = 2984: u = 99 + 2984*128 = 382051, B = 220061458, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 220061458 = 1 ∧ iter 150 1980553121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220061458 ↔ P 1980553121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 2355284. -/
theorem cell6_meet : iter 43 220061458 = iter 43 1980553121 := by
  decide +kernel
/-- Cell 7 at j = 2984: u = 35 + 2984*256 = 763939, B = 440028946, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 440028946 = 1 ∧ iter 189 3960260513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440028946 ↔ P 3960260513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44052581. -/
theorem cell7_meet : iter 16 440028946 = iter 16 3960260513 := by
  decide +kernel
/-- Cell 8 at j = 2984: u = 419 + 2984*512 = 1528227, B = 880258834, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 880258834 = 1 ∧ iter 152 7922329505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880258834 ↔ P 7922329505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 66093959. -/
theorem cell8_meet : iter 18 880258834 = iter 18 7922329505 := by
  decide +kernel
/-- Cell 9 at j = 2984: u = 675 + 2984*1024 = 3056291, B = 1760423698, arrivals 218/191. -/
theorem cell9_arrivals :
    iter 218 1760423698 = 1 ∧ iter 191 15843813281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1760423698 ↔ P 15843813281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1760423698 ≠ iter k 15843813281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2984: u = 163 + 2984*2048 = 6111395, B = 3520163602, arrivals 97/135. -/
theorem cell10_arrivals :
    iter 97 3520163602 = 1 ∧ iter 135 31681472417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3520163602 ↔ P 31681472417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3520163602 = iter 134 31681472417 := by
  decide +kernel
/-- Cell 11 at j = 2984: u = 1187 + 2984*4096 = 12223651, B = 7040823058, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7040823058 = 1 ∧ iter 155 63367407521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7040823058 ↔ P 63367407521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 41817674. -/
theorem cell11_meet : iter 28 7040823058 = iter 28 63367407521 := by
  decide +kernel
/-- Cell 12 at j = 2984: u = 7331 + 2984*8192 = 24452259, B = 14084501266, arrivals 148/202. -/
theorem cell12_arrivals :
    iter 148 14084501266 = 1 ∧ iter 202 126760511393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14084501266 ↔ P 126760511393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 14084501266 = iter 201 126760511393 := by
  decide +kernel
/-- Cell 13 at j = 2984: u = 3235 + 2984*16384 = 48893091, B = 28162420498, arrivals 119/119. -/
theorem cell13_arrivals :
    iter 119 28162420498 = 1 ∧ iter 119 253461784481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28162420498 ↔ P 253461784481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 530435. -/
theorem cell13_meet : iter 68 28162420498 = iter 68 253461784481 := by
  decide +kernel
/-- Cell 14 at j = 2984: u = 11427 + 2984*32768 = 97791139, B = 56327696146, arrivals 158/196. -/
theorem cell14_arrivals :
    iter 158 56327696146 = 1 ∧ iter 196 506949265313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56327696146 ↔ P 506949265313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 56327696146 = iter 195 506949265313 := by
  decide +kernel
/-- Cell 16 at j = 2984: u = 27811 + 2984*131072 = 391146659, B = 225300475666, arrivals 122/168. -/
theorem cell16_arrivals :
    iter 122 225300475666 = 1 ∧ iter 168 2027704280993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225300475666 ↔ P 2027704280993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 225300475666 = iter 167 2027704280993 := by
  decide +kernel
/-- Cell 17 at j = 2984: u = 224419 + 2984*262144 = 782462115, B = 450698178322, arrivals 153/207. -/
theorem cell17_arrivals :
    iter 153 450698178322 = 1 ∧ iter 207 4056283604897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450698178322 ↔ P 4056283604897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 450698178322 = iter 206 4056283604897 := by
  decide +kernel
/-- Cell 18 at j = 2984: u = 93347 + 2984*524288 = 1564568739, B = 901191593746, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 901191593746 = 1 ∧ iter 154 8110724343713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901191593746 ↔ P 8110724343713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 235748. -/
theorem cell18_meet : iter 71 901191593746 = iter 71 8110724343713 := by
  decide +kernel
/-- Cell 28 at j = 2984: u = 409824419 + 2984*452984832 = 1352116563107, B = 778819140349714, arrivals 335/251. -/
theorem cell28_arrivals :
    iter 335 778819140349714 = 1 ∧ iter 251 7009372263147425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778819140349714 ↔ P 7009372263147425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 334, value 2. -/
theorem cell28_meet : iter 334 778819140349714 = iter 334 7009372263147425 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2984: [1, 4, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6875794 ≠ iter k 61882145 ∧
    iter k 55012114 ≠ iter k 495109025 ∧
    iter k 1760423698 ≠ iter k 15843813281 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ2984
