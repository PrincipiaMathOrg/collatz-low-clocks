set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2383.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2383, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2383 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2383.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2383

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










/-- Cell 0 at j = 2383: u = 0 + 2383*2 = 4766, B = 2745298, arrivals 104/131. -/
theorem cell0_arrivals :
    iter 104 2745298 = 1 ∧ iter 131 24707681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2745298 ↔ P 24707681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2745298 ≠ iter k 24707681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2383: u = 1 + 2383*4 = 9533, B = 5491090, arrivals 143/113. -/
theorem cell1_arrivals :
    iter 143 5491090 = 1 ∧ iter 113 49419809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5491090 ↔ P 49419809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5491090 = iter 142 49419809 := by
  decide +kernel
/-- Cell 2 at j = 2383: u = 7 + 2383*8 = 19071, B = 10984978, arrivals 171/141. -/
theorem cell2_arrivals :
    iter 171 10984978 = 1 ∧ iter 141 98864801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10984978 ↔ P 98864801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 170, value 2. -/
theorem cell2_meet : iter 170 10984978 = iter 170 98864801 := by
  decide +kernel
/-- Cell 3 at j = 2383: u = 11 + 2383*16 = 38139, B = 21968146, arrivals 77/134. -/
theorem cell3_arrivals :
    iter 77 21968146 = 1 ∧ iter 134 197713313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21968146 ↔ P 197713313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21968146 ≠ iter k 197713313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2383: u = 19 + 2383*32 = 76275, B = 43934482, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 43934482 = 1 ∧ iter 135 395410337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43934482 ↔ P 395410337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 185768. -/
theorem cell4_meet : iter 38 43934482 = iter 38 395410337 := by
  decide +kernel
/-- Cell 5 at j = 2383: u = 3 + 2383*64 = 152515, B = 87848722, arrivals 155/98. -/
theorem cell5_arrivals :
    iter 155 87848722 = 1 ∧ iter 98 790638497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87848722 ↔ P 790638497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 87848722 ≠ iter k 790638497 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2383: u = 99 + 2383*128 = 305123, B = 175750930, arrivals 137/175. -/
theorem cell6_arrivals :
    iter 137 175750930 = 1 ∧ iter 175 1581758369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175750930 ↔ P 1581758369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 175750930 = iter 174 1581758369 := by
  decide +kernel
/-- Cell 7 at j = 2383: u = 35 + 2383*256 = 610083, B = 351407890, arrivals 241/241. -/
theorem cell7_arrivals :
    iter 241 351407890 = 1 ∧ iter 241 3162671009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351407890 ↔ P 3162671009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 79156055. -/
theorem cell7_meet : iter 18 351407890 = iter 18 3162671009 := by
  decide +kernel
/-- Cell 8 at j = 2383: u = 419 + 2383*512 = 1220515, B = 703016722, arrivals 204/166. -/
theorem cell8_arrivals :
    iter 204 703016722 = 1 ∧ iter 166 6327150497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703016722 ↔ P 6327150497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 203, value 2. -/
theorem cell8_meet : iter 203 703016722 = iter 203 6327150497 := by
  decide +kernel
/-- Cell 9 at j = 2383: u = 675 + 2383*1024 = 2440867, B = 1405939474, arrivals 224/148. -/
theorem cell9_arrivals :
    iter 224 1405939474 = 1 ∧ iter 148 12653455265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1405939474 ↔ P 12653455265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 223, value 2. -/
theorem cell9_meet : iter 223 1405939474 = iter 223 12653455265 := by
  decide +kernel
/-- Cell 10 at j = 2383: u = 163 + 2383*2048 = 4880547, B = 2811195154, arrivals 141/141. -/
theorem cell10_arrivals :
    iter 141 2811195154 = 1 ∧ iter 141 25300756385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2811195154 ↔ P 25300756385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 20. -/
theorem cell10_meet : iter 135 2811195154 = iter 135 25300756385 := by
  decide +kernel
/-- Cell 11 at j = 2383: u = 1187 + 2383*4096 = 9761955, B = 5622886162, arrivals 142/123. -/
theorem cell11_arrivals :
    iter 142 5622886162 = 1 ∧ iter 123 50605975457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5622886162 ↔ P 50605975457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5622886162 ≠ iter k 50605975457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2383: u = 7331 + 2383*8192 = 19528867, B = 11248627474, arrivals 170/208. -/
theorem cell12_arrivals :
    iter 170 11248627474 = 1 ∧ iter 208 101237647265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11248627474 ↔ P 101237647265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11248627474 = iter 207 101237647265 := by
  decide +kernel
/-- Cell 13 at j = 2383: u = 3235 + 2383*16384 = 39046307, B = 22490672914, arrivals 182/109. -/
theorem cell13_arrivals :
    iter 182 22490672914 = 1 ∧ iter 109 202416056225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22490672914 ↔ P 202416056225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22490672914 ≠ iter k 202416056225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2383: u = 11427 + 2383*32768 = 78097571, B = 44984200978, arrivals 145/286. -/
theorem cell14_arrivals :
    iter 145 44984200978 = 1 ∧ iter 286 404857808801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44984200978 ↔ P 404857808801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44984200978 ≠ iter k 404857808801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2383: u = 27811 + 2383*131072 = 312372387, B = 179926494994, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 179926494994 = 1 ∧ iter 174 1619338454945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179926494994 ↔ P 1619338454945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 338124476. -/
theorem cell16_meet : iter 36 179926494994 = iter 36 1619338454945 := by
  decide +kernel
/-- Cell 17 at j = 2383: u = 224419 + 2383*262144 = 624913571, B = 359950216978, arrivals 167/232. -/
theorem cell17_arrivals :
    iter 167 359950216978 = 1 ∧ iter 232 3239551952801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359950216978 ↔ P 3239551952801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 359950216978 ≠ iter k 3239551952801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2383: u = 93347 + 2383*524288 = 1249471651, B = 719695671058, arrivals 176/176. -/
theorem cell18_arrivals :
    iter 176 719695671058 = 1 ∧ iter 176 6477261039521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719695671058 ↔ P 6477261039521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 240712121. -/
theorem cell18_meet : iter 48 719695671058 = iter 48 6477261039521 := by
  decide +kernel
/-- Cell 28 at j = 2383: u = 409824419 + 2383*452984832 = 1079872679075, B = 622006663147282, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 622006663147282 = 1 ∧ iter 219 5598059968325537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622006663147282 ↔ P 5598059968325537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 2889426206. -/
theorem cell28_meet : iter 51 622006663147282 = iter 51 5598059968325537 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2383: [0, 3, 5, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2745298 ≠ iter k 24707681 ∧
    iter k 21968146 ≠ iter k 197713313 ∧
    iter k 87848722 ≠ iter k 790638497 ∧
    iter k 5622886162 ≠ iter k 50605975457 ∧
    iter k 22490672914 ≠ iter k 202416056225 ∧
    iter k 44984200978 ≠ iter k 404857808801 ∧
    iter k 359950216978 ≠ iter k 3239551952801 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2383
