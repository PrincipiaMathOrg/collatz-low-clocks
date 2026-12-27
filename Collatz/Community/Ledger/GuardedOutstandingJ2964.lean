set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2964.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2964, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2964 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2964.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2964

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










/-- Cell 0 at j = 2964: u = 0 + 2964*2 = 5928, B = 3414610, arrivals 155/87. -/
theorem cell0_arrivals :
    iter 155 3414610 = 1 ∧ iter 87 30731489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3414610 ↔ P 30731489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3414610 = iter 154 30731489 := by
  decide +kernel
/-- Cell 1 at j = 2964: u = 1 + 2964*4 = 11857, B = 6829714, arrivals 88/145. -/
theorem cell1_arrivals :
    iter 88 6829714 = 1 ∧ iter 145 61467425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6829714 ↔ P 61467425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6829714 ≠ iter k 61467425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2964: u = 7 + 2964*8 = 23719, B = 13662226, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 13662226 = 1 ∧ iter 89 122960033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13662226 ↔ P 122960033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 329006. -/
theorem cell2_meet : iter 45 13662226 = iter 45 122960033 := by
  decide +kernel
/-- Cell 3 at j = 2964: u = 11 + 2964*16 = 47435, B = 27322642, arrivals 196/269. -/
theorem cell3_arrivals :
    iter 196 27322642 = 1 ∧ iter 269 245903777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27322642 ↔ P 245903777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27322642 ≠ iter k 245903777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2964: u = 19 + 2964*32 = 94867, B = 54643474, arrivals 75/91. -/
theorem cell4_arrivals :
    iter 75 54643474 = 1 ∧ iter 91 491791265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54643474 ↔ P 491791265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 90, value 2. -/
theorem cell4_meet : iter 90 54643474 = iter 90 491791265 := by
  decide +kernel
/-- Cell 5 at j = 2964: u = 3 + 2964*64 = 189699, B = 109266706, arrivals 149/160. -/
theorem cell5_arrivals :
    iter 149 109266706 = 1 ∧ iter 160 983400353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109266706 ↔ P 983400353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109266706 ≠ iter k 983400353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2964: u = 99 + 2964*128 = 379491, B = 218586898, arrivals 77/131. -/
theorem cell6_arrivals :
    iter 77 218586898 = 1 ∧ iter 131 1967282081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218586898 ↔ P 1967282081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 218586898 = iter 130 1967282081 := by
  decide +kernel
/-- Cell 7 at j = 2964: u = 35 + 2964*256 = 758819, B = 437079826, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 437079826 = 1 ∧ iter 86 3933718433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437079826 ↔ P 3933718433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43757336. -/
theorem cell7_meet : iter 16 437079826 = iter 16 3933718433 := by
  decide +kernel
/-- Cell 8 at j = 2964: u = 419 + 2964*512 = 1517987, B = 874360594, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 874360594 = 1 ∧ iter 133 7869245345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874360594 ↔ P 7869245345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 89, value 12521. -/
theorem cell8_meet : iter 89 874360594 = iter 89 7869245345 := by
  decide +kernel
/-- Cell 9 at j = 2964: u = 675 + 2964*1024 = 3035811, B = 1748627218, arrivals 148/145. -/
theorem cell9_arrivals :
    iter 148 1748627218 = 1 ∧ iter 145 15737644961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1748627218 ↔ P 15737644961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1748627218 ≠ iter k 15737644961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2964: u = 163 + 2964*2048 = 6070435, B = 3496570642, arrivals 65/154. -/
theorem cell10_arrivals :
    iter 65 3496570642 = 1 ∧ iter 154 31469135777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3496570642 ↔ P 31469135777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3496570642 ≠ iter k 31469135777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2964: u = 1187 + 2964*4096 = 12141731, B = 6993637138, arrivals 212/155. -/
theorem cell11_arrivals :
    iter 212 6993637138 = 1 ∧ iter 155 62942734241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6993637138 ↔ P 62942734241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6993637138 ≠ iter k 62942734241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2964: u = 7331 + 2964*8192 = 24288419, B = 13990129426, arrivals 99/151. -/
theorem cell12_arrivals :
    iter 99 13990129426 = 1 ∧ iter 151 125911164833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13990129426 ↔ P 125911164833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 13990129426 = iter 150 125911164833 := by
  decide +kernel
/-- Cell 13 at j = 2964: u = 3235 + 2964*16384 = 48565411, B = 27973676818, arrivals 152/149. -/
theorem cell13_arrivals :
    iter 152 27973676818 = 1 ∧ iter 149 251763091361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27973676818 ↔ P 251763091361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27973676818 ≠ iter k 251763091361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2964: u = 11427 + 2964*32768 = 97135779, B = 55950208786, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 55950208786 = 1 ∧ iter 169 503551879073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55950208786 ↔ P 503551879073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 112, value 1883. -/
theorem cell14_meet : iter 112 55950208786 = iter 112 503551879073 := by
  decide +kernel
/-- Cell 16 at j = 2964: u = 27811 + 2964*131072 = 388525219, B = 223790526226, arrivals 171/152. -/
theorem cell16_arrivals :
    iter 171 223790526226 = 1 ∧ iter 152 2014114736033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223790526226 ↔ P 2014114736033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 223790526226 ≠ iter k 2014114736033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2964: u = 224419 + 2964*262144 = 777219235, B = 447678279442, arrivals 88/245. -/
theorem cell17_arrivals :
    iter 88 447678279442 = 1 ∧ iter 245 4029104514977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447678279442 ↔ P 4029104514977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 447678279442 ≠ iter k 4029104514977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2964: u = 93347 + 2964*524288 = 1554082979, B = 895151795986, arrivals 173/227. -/
theorem cell18_arrivals :
    iter 173 895151795986 = 1 ∧ iter 227 8056366163873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895151795986 ↔ P 8056366163873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 895151795986 = iter 226 8056366163873 := by
  decide +kernel
/-- Cell 28 at j = 2964: u = 409824419 + 2964*452984832 = 1343056866467, B = 773600755085074, arrivals 346/178. -/
theorem cell28_arrivals :
    iter 346 773600755085074 = 1 ∧ iter 178 6962406795765665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773600755085074 ↔ P 6962406795765665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 345, value 2. -/
theorem cell28_meet : iter 345 773600755085074 = iter 345 6962406795765665 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2964: [1, 3, 5, 9, 10, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6829714 ≠ iter k 61467425 ∧
    iter k 27322642 ≠ iter k 245903777 ∧
    iter k 109266706 ≠ iter k 983400353 ∧
    iter k 1748627218 ≠ iter k 15737644961 ∧
    iter k 3496570642 ≠ iter k 31469135777 ∧
    iter k 6993637138 ≠ iter k 62942734241 ∧
    iter k 27973676818 ≠ iter k 251763091361 ∧
    iter k 223790526226 ≠ iter k 2014114736033 ∧
    iter k 447678279442 ≠ iter k 4029104514977 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2964
