set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2222.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2222, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2222 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2222.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2222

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










/-- Cell 0 at j = 2222: u = 0 + 2222*2 = 4444, B = 2559826, arrivals 226/180. -/
theorem cell0_arrivals :
    iter 226 2559826 = 1 ∧ iter 180 23038433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2559826 ↔ P 23038433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 225, value 2. -/
theorem cell0_meet : iter 225 2559826 = iter 225 23038433 := by
  decide +kernel
/-- Cell 1 at j = 2222: u = 1 + 2222*4 = 8889, B = 5120146, arrivals 86/86. -/
theorem cell1_arrivals :
    iter 86 5120146 = 1 ∧ iter 86 46081313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5120146 ↔ P 46081313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 364925. -/
theorem cell1_meet : iter 26 5120146 = iter 26 46081313 := by
  decide +kernel
/-- Cell 2 at j = 2222: u = 7 + 2222*8 = 17783, B = 10243090, arrivals 71/209. -/
theorem cell2_arrivals :
    iter 71 10243090 = 1 ∧ iter 209 92187809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10243090 ↔ P 92187809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 208, value 2. -/
theorem cell2_meet : iter 208 10243090 = iter 208 92187809 := by
  decide +kernel
/-- Cell 3 at j = 2222: u = 11 + 2222*16 = 35563, B = 20484370, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 20484370 = 1 ∧ iter 99 184359329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20484370 ↔ P 184359329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 78041. -/
theorem cell3_meet : iter 54 20484370 = iter 54 184359329 := by
  decide +kernel
/-- Cell 4 at j = 2222: u = 19 + 2222*32 = 71123, B = 40966930, arrivals 89/230. -/
theorem cell4_arrivals :
    iter 89 40966930 = 1 ∧ iter 230 368702369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40966930 ↔ P 368702369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40966930 ≠ iter k 368702369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2222: u = 3 + 2222*64 = 142211, B = 81913618, arrivals 139/231. -/
theorem cell5_arrivals :
    iter 139 81913618 = 1 ∧ iter 231 737222561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81913618 ↔ P 737222561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 230, value 2. -/
theorem cell5_meet : iter 230 81913618 = iter 230 737222561 := by
  decide +kernel
/-- Cell 6 at j = 2222: u = 99 + 2222*128 = 284515, B = 163880722, arrivals 159/159. -/
theorem cell6_arrivals :
    iter 159 163880722 = 1 ∧ iter 159 1474926497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163880722 ↔ P 1474926497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 84, value 25031. -/
theorem cell6_meet : iter 84 163880722 = iter 84 1474926497 := by
  decide +kernel
/-- Cell 7 at j = 2222: u = 35 + 2222*256 = 568867, B = 327667474, arrivals 92/168. -/
theorem cell7_arrivals :
    iter 92 327667474 = 1 ∧ iter 168 2949007265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327667474 ↔ P 2949007265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 327667474 = iter 167 2949007265 := by
  decide +kernel
/-- Cell 8 at j = 2222: u = 419 + 2222*512 = 1138083, B = 655535890, arrivals 234/234. -/
theorem cell8_arrivals :
    iter 234 655535890 = 1 ∧ iter 234 5899823009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655535890 ↔ P 5899823009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 73831061. -/
theorem cell8_meet : iter 19 655535890 = iter 19 5899823009 := by
  decide +kernel
/-- Cell 9 at j = 2222: u = 675 + 2222*1024 = 2276003, B = 1310977810, arrivals 254/105. -/
theorem cell9_arrivals :
    iter 254 1310977810 = 1 ∧ iter 105 11798800289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1310977810 ↔ P 11798800289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1310977810 ≠ iter k 11798800289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2222: u = 163 + 2222*2048 = 4550819, B = 2621271826, arrivals 87/190. -/
theorem cell10_arrivals :
    iter 87 2621271826 = 1 ∧ iter 190 23591446433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2621271826 ↔ P 23591446433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2621271826 ≠ iter k 23591446433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2222: u = 1187 + 2222*4096 = 9102499, B = 5243039506, arrivals 237/148. -/
theorem cell11_arrivals :
    iter 237 5243039506 = 1 ∧ iter 148 47187355553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5243039506 ↔ P 47187355553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5243039506 ≠ iter k 47187355553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2222: u = 7331 + 2222*8192 = 18209955, B = 10488934162, arrivals 219/219. -/
theorem cell12_arrivals :
    iter 219 10488934162 = 1 ∧ iter 219 94400407457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10488934162 ↔ P 94400407457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 37, value 9855596. -/
theorem cell12_meet : iter 37 10488934162 = iter 37 94400407457 := by
  decide +kernel
/-- Cell 13 at j = 2222: u = 3235 + 2222*16384 = 36408483, B = 20971286290, arrivals 239/185. -/
theorem cell13_arrivals :
    iter 239 20971286290 = 1 ∧ iter 185 188741576609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20971286290 ↔ P 188741576609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 238, value 2. -/
theorem cell13_meet : iter 238 20971286290 = iter 238 188741576609 := by
  decide +kernel
/-- Cell 14 at j = 2222: u = 11427 + 2222*32768 = 72821923, B = 41945427730, arrivals 186/186. -/
theorem cell14_arrivals :
    iter 186 41945427730 = 1 ∧ iter 186 377508849569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41945427730 ↔ P 377508849569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 114, value 770519. -/
theorem cell14_meet : iter 114 41945427730 = iter 114 377508849569 := by
  decide +kernel
/-- Cell 16 at j = 2222: u = 27811 + 2222*131072 = 291269795, B = 167771402002, arrivals 196/196. -/
theorem cell16_arrivals :
    iter 196 167771402002 = 1 ∧ iter 196 1509942618017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167771402002 ↔ P 1509942618017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 5260637. -/
theorem cell16_meet : iter 53 167771402002 = iter 53 1509942618017 := by
  decide +kernel
/-- Cell 17 at j = 2222: u = 224419 + 2222*262144 = 582708387, B = 335640030994, arrivals 170/243. -/
theorem cell17_arrivals :
    iter 170 335640030994 = 1 ∧ iter 243 3020760278945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335640030994 ↔ P 3020760278945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 335640030994 ≠ iter k 3020760278945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2222: u = 93347 + 2222*524288 = 1165061283, B = 671075299090, arrivals 155/225. -/
theorem cell18_arrivals :
    iter 155 671075299090 = 1 ∧ iter 225 6039677691809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671075299090 ↔ P 6039677691809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 671075299090 = iter 224 6039677691809 := by
  decide +kernel
/-- Cell 28 at j = 2222: u = 409824419 + 2222*452984832 = 1006942121123, B = 579998661766930, arrivals 249/314. -/
theorem cell28_arrivals :
    iter 249 579998661766930 = 1 ∧ iter 314 5219987955902369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579998661766930 ↔ P 5219987955902369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 579998661766930 ≠ iter k 5219987955902369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2222: [4, 9, 10, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 40966930 ≠ iter k 368702369 ∧
    iter k 1310977810 ≠ iter k 11798800289 ∧
    iter k 2621271826 ≠ iter k 23591446433 ∧
    iter k 5243039506 ≠ iter k 47187355553 ∧
    iter k 335640030994 ≠ iter k 3020760278945 ∧
    iter k 579998661766930 ≠ iter k 5219987955902369 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2222
