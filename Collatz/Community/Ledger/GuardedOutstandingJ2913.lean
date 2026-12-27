set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2913.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2913, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2913 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2913.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2913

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










/-- Cell 0 at j = 2913: u = 0 + 2913*2 = 5826, B = 3355858, arrivals 117/106. -/
theorem cell0_arrivals :
    iter 117 3355858 = 1 ∧ iter 106 30202721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3355858 ↔ P 30202721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3355858 ≠ iter k 30202721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2913: u = 1 + 2913*4 = 11653, B = 6712210, arrivals 80/183. -/
theorem cell1_arrivals :
    iter 80 6712210 = 1 ∧ iter 183 60409889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6712210 ↔ P 60409889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6712210 ≠ iter k 60409889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2913: u = 7 + 2913*8 = 23311, B = 13427218, arrivals 146/165. -/
theorem cell2_arrivals :
    iter 146 13427218 = 1 ∧ iter 165 120844961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13427218 ↔ P 120844961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13427218 ≠ iter k 120844961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2913: u = 11 + 2913*16 = 46619, B = 26852626, arrivals 147/109. -/
theorem cell3_arrivals :
    iter 147 26852626 = 1 ∧ iter 109 241673633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26852626 ↔ P 241673633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 26852626 = iter 146 241673633 := by
  decide +kernel
/-- Cell 4 at j = 2913: u = 19 + 2913*32 = 93235, B = 53703442, arrivals 83/83. -/
theorem cell4_arrivals :
    iter 83 53703442 = 1 ∧ iter 83 483330977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53703442 ↔ P 483330977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 68, value 38. -/
theorem cell4_meet : iter 68 53703442 = iter 68 483330977 := by
  decide +kernel
/-- Cell 5 at j = 2913: u = 3 + 2913*64 = 186435, B = 107386642, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 107386642 = 1 ∧ iter 111 966479777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107386642 ↔ P 966479777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 76, value 641. -/
theorem cell5_meet : iter 76 107386642 = iter 76 966479777 := by
  decide +kernel
/-- Cell 6 at j = 2913: u = 99 + 2913*128 = 372963, B = 214826770, arrivals 188/188. -/
theorem cell6_arrivals :
    iter 188 214826770 = 1 ∧ iter 188 1933440929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214826770 ↔ P 1933440929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 6804929. -/
theorem cell6_meet : iter 24 214826770 = iter 24 1933440929 := by
  decide +kernel
/-- Cell 7 at j = 2913: u = 35 + 2913*256 = 745763, B = 429559570, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 429559570 = 1 ∧ iter 143 3866036129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429559570 ↔ P 3866036129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 64506692. -/
theorem cell7_meet : iter 17 429559570 = iter 17 3866036129 := by
  decide +kernel
/-- Cell 8 at j = 2913: u = 419 + 2913*512 = 1491875, B = 859320082, arrivals 228/87. -/
theorem cell8_arrivals :
    iter 228 859320082 = 1 ∧ iter 87 7733880737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859320082 ↔ P 7733880737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 859320082 ≠ iter k 7733880737 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2913: u = 675 + 2913*1024 = 2983587, B = 1718546194, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1718546194 = 1 ∧ iter 191 15466915745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1718546194 ↔ P 15466915745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 108874550. -/
theorem cell9_meet : iter 23 1718546194 = iter 23 15466915745 := by
  decide +kernel
/-- Cell 10 at j = 2913: u = 163 + 2913*2048 = 5965987, B = 3436408594, arrivals 89/238. -/
theorem cell10_arrivals :
    iter 89 3436408594 = 1 ∧ iter 238 30927677345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3436408594 ↔ P 30927677345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3436408594 ≠ iter k 30927677345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2913: u = 1187 + 2913*4096 = 11932835, B = 6873313042, arrivals 193/204. -/
theorem cell11_arrivals :
    iter 193 6873313042 = 1 ∧ iter 204 61859817377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6873313042 ↔ P 61859817377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6873313042 ≠ iter k 61859817377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2913: u = 7331 + 2913*8192 = 23870627, B = 13749481234, arrivals 175/110. -/
theorem cell12_arrivals :
    iter 175 13749481234 = 1 ∧ iter 110 123745331105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13749481234 ↔ P 123745331105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13749481234 ≠ iter k 123745331105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2913: u = 3235 + 2913*16384 = 47729827, B = 27492380434, arrivals 119/122. -/
theorem cell13_arrivals :
    iter 119 27492380434 = 1 ∧ iter 122 247431423905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27492380434 ↔ P 247431423905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27492380434 ≠ iter k 247431423905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2913: u = 11427 + 2913*32768 = 95464611, B = 54987616018, arrivals 234/234. -/
theorem cell14_arrivals :
    iter 234 54987616018 = 1 ∧ iter 234 494888544161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54987616018 ↔ P 494888544161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 372425141. -/
theorem cell14_meet : iter 50 54987616018 = iter 50 494888544161 := by
  decide +kernel
/-- Cell 16 at j = 2913: u = 27811 + 2913*131072 = 381840547, B = 219940155154, arrivals 125/171. -/
theorem cell16_arrivals :
    iter 125 219940155154 = 1 ∧ iter 171 1979461396385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219940155154 ↔ P 1979461396385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 219940155154 = iter 170 1979461396385 := by
  decide +kernel
/-- Cell 17 at j = 2913: u = 224419 + 2913*262144 = 763849891, B = 439977537298, arrivals 161/172. -/
theorem cell17_arrivals :
    iter 161 439977537298 = 1 ∧ iter 172 3959797835681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439977537298 ↔ P 3959797835681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 439977537298 ≠ iter k 3959797835681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2913: u = 93347 + 2913*524288 = 1527344291, B = 879750311698, arrivals 192/200. -/
theorem cell18_arrivals :
    iter 192 879750311698 = 1 ∧ iter 200 7917752805281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879750311698 ↔ P 7917752805281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 879750311698 = iter 199 7917752805281 := by
  decide +kernel
/-- Cell 28 at j = 2913: u = 409824419 + 2913*452984832 = 1319954640035, B = 760293872660242, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 760293872660242 = 1 ∧ iter 243 6842644853942177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760293872660242 ↔ P 6842644853942177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 87, value 537606569. -/
theorem cell28_meet : iter 87 760293872660242 = iter 87 6842644853942177 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2913: [0, 1, 2, 8, 10, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3355858 ≠ iter k 30202721 ∧
    iter k 6712210 ≠ iter k 60409889 ∧
    iter k 13427218 ≠ iter k 120844961 ∧
    iter k 859320082 ≠ iter k 7733880737 ∧
    iter k 3436408594 ≠ iter k 30927677345 ∧
    iter k 6873313042 ≠ iter k 61859817377 ∧
    iter k 13749481234 ≠ iter k 123745331105 ∧
    iter k 27492380434 ≠ iter k 247431423905 ∧
    iter k 439977537298 ≠ iter k 3959797835681 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2913
