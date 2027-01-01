set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4097.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4097, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4097 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4097.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4097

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










/-- Cell 0 at j = 4097: u = 0 + 4097*2 = 8194, B = 4719826, arrivals 70/119. -/
theorem cell0_arrivals :
    iter 70 4719826 = 1 ∧ iter 119 42478433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4719826 ↔ P 42478433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4719826 ≠ iter k 42478433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4097: u = 1 + 4097*4 = 16389, B = 9440146, arrivals 147/193. -/
theorem cell1_arrivals :
    iter 147 9440146 = 1 ∧ iter 193 84961313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9440146 ↔ P 84961313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 192, value 2. -/
theorem cell1_meet : iter 192 9440146 = iter 192 84961313 := by
  decide +kernel
/-- Cell 2 at j = 4097: u = 7 + 4097*8 = 32783, B = 18883090, arrivals 56/110. -/
theorem cell2_arrivals :
    iter 56 18883090 = 1 ∧ iter 110 169947809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18883090 ↔ P 169947809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 18883090 = iter 109 169947809 := by
  decide +kernel
/-- Cell 3 at j = 4097: u = 11 + 4097*16 = 65563, B = 37764370, arrivals 195/157. -/
theorem cell3_arrivals :
    iter 195 37764370 = 1 ∧ iter 157 339879329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37764370 ↔ P 339879329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 37764370 = iter 194 339879329 := by
  decide +kernel
/-- Cell 4 at j = 4097: u = 19 + 4097*32 = 131123, B = 75526930, arrivals 196/188. -/
theorem cell4_arrivals :
    iter 196 75526930 = 1 ∧ iter 188 679742369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75526930 ↔ P 679742369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 75526930 = iter 195 679742369 := by
  decide +kernel
/-- Cell 5 at j = 4097: u = 3 + 4097*64 = 262211, B = 151033618, arrivals 254/254. -/
theorem cell5_arrivals :
    iter 254 151033618 = 1 ∧ iter 254 1359302561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151033618 ↔ P 1359302561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 863102. -/
theorem cell5_meet : iter 55 151033618 = iter 55 1359302561 := by
  decide +kernel
/-- Cell 6 at j = 4097: u = 99 + 4097*128 = 524515, B = 302120722, arrivals 198/179. -/
theorem cell6_arrivals :
    iter 198 302120722 = 1 ∧ iter 179 2719086497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302120722 ↔ P 2719086497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 302120722 ≠ iter k 2719086497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4097: u = 35 + 4097*256 = 1048867, B = 604147474, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 604147474 = 1 ∧ iter 199 5437327265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604147474 ↔ P 5437327265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 90724448. -/
theorem cell7_meet : iter 17 604147474 = iter 17 5437327265 := by
  decide +kernel
/-- Cell 8 at j = 4097: u = 419 + 4097*512 = 2098083, B = 1208495890, arrivals 127/97. -/
theorem cell8_arrivals :
    iter 127 1208495890 = 1 ∧ iter 97 10876463009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208495890 ↔ P 10876463009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1208495890 = iter 126 10876463009 := by
  decide +kernel
/-- Cell 9 at j = 4097: u = 675 + 4097*1024 = 4196003, B = 2416897810, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2416897810 = 1 ∧ iter 117 21752080289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2416897810 ↔ P 21752080289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 229675520. -/
theorem cell9_meet : iter 24 2416897810 = iter 24 21752080289 := by
  decide +kernel
/-- Cell 10 at j = 4097: u = 163 + 4097*2048 = 8390819, B = 4833111826, arrivals 183/183. -/
theorem cell10_arrivals :
    iter 183 4833111826 = 1 ∧ iter 183 43498006433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4833111826 ↔ P 43498006433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 77, value 14402. -/
theorem cell10_meet : iter 77 4833111826 = iter 77 43498006433 := by
  decide +kernel
/-- Cell 11 at j = 4097: u = 1187 + 4097*4096 = 16782499, B = 9666719506, arrivals 157/130. -/
theorem cell11_arrivals :
    iter 157 9666719506 = 1 ∧ iter 130 87000475553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9666719506 ↔ P 87000475553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9666719506 ≠ iter k 87000475553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4097: u = 7331 + 4097*8192 = 33569955, B = 19336294162, arrivals 166/185. -/
theorem cell12_arrivals :
    iter 166 19336294162 = 1 ∧ iter 185 174026647457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19336294162 ↔ P 174026647457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19336294162 ≠ iter k 174026647457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4097: u = 3235 + 4097*16384 = 67128483, B = 38666006290, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 38666006290 = 1 ∧ iter 181 347994056609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38666006290 ↔ P 347994056609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 452. -/
theorem cell13_meet : iter 169 38666006290 = iter 169 347994056609 := by
  decide +kernel
/-- Cell 14 at j = 4097: u = 11427 + 4097*32768 = 134261923, B = 77334867730, arrivals 182/130. -/
theorem cell14_arrivals :
    iter 182 77334867730 = 1 ∧ iter 130 696013809569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77334867730 ↔ P 696013809569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 77334867730 = iter 181 696013809569 := by
  decide +kernel
/-- Cell 16 at j = 4097: u = 27811 + 4097*131072 = 537029795, B = 309329162002, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 309329162002 = 1 ∧ iter 184 2783962458017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309329162002 ↔ P 2783962458017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 34956974. -/
theorem cell16_meet : iter 67 309329162002 = iter 67 2783962458017 := by
  decide +kernel
/-- Cell 17 at j = 4097: u = 224419 + 4097*262144 = 1074228387, B = 618755550994, arrivals 136/217. -/
theorem cell17_arrivals :
    iter 136 618755550994 = 1 ∧ iter 217 5568799958945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618755550994 ↔ P 5568799958945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 618755550994 ≠ iter k 5568799958945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4097: u = 93347 + 4097*524288 = 2148101283, B = 1237306339090, arrivals 210/186. -/
theorem cell18_arrivals :
    iter 210 1237306339090 = 1 ∧ iter 186 11135757051809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237306339090 ↔ P 11135757051809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1237306339090 = iter 209 11135757051809 := by
  decide +kernel
/-- Cell 28 at j = 4097: u = 409824419 + 4097*452984832 = 1856288681123, B = 1069222280326930, arrivals 253/196. -/
theorem cell28_arrivals :
    iter 253 1069222280326930 = 1 ∧ iter 196 9623000522942369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069222280326930 ↔ P 9623000522942369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1069222280326930 ≠ iter k 9623000522942369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4097: [0, 6, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4719826 ≠ iter k 42478433 ∧
    iter k 302120722 ≠ iter k 2719086497 ∧
    iter k 9666719506 ≠ iter k 87000475553 ∧
    iter k 19336294162 ≠ iter k 174026647457 ∧
    iter k 618755550994 ≠ iter k 5568799958945 ∧
    iter k 1069222280326930 ≠ iter k 9623000522942369 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4097
