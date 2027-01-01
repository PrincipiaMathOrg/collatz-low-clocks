set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3267.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3267, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3267 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3267.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3267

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










/-- Cell 0 at j = 3267: u = 0 + 3267*2 = 6534, B = 3763666, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 3763666 = 1 ∧ iter 133 33872993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3763666 ↔ P 33872993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 8498. -/
theorem cell0_meet : iter 50 3763666 = iter 50 33872993 := by
  decide +kernel
/-- Cell 1 at j = 3267: u = 1 + 3267*4 = 13069, B = 7527826, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 7527826 = 1 ∧ iter 104 67750433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7527826 ↔ P 67750433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 26858. -/
theorem cell1_meet : iter 43 7527826 = iter 43 67750433 := by
  decide +kernel
/-- Cell 2 at j = 3267: u = 7 + 3267*8 = 26143, B = 15058450, arrivals 219/108. -/
theorem cell2_arrivals :
    iter 219 15058450 = 1 ∧ iter 108 135526049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15058450 ↔ P 135526049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15058450 ≠ iter k 135526049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3267: u = 11 + 3267*16 = 52283, B = 30115090, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 30115090 = 1 ∧ iter 125 271035809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30115090 ↔ P 271035809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 4829303. -/
theorem cell3_meet : iter 28 30115090 = iter 28 271035809 := by
  decide +kernel
/-- Cell 4 at j = 3267: u = 19 + 3267*32 = 104563, B = 60228370, arrivals 118/110. -/
theorem cell4_arrivals :
    iter 118 60228370 = 1 ∧ iter 110 542055329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60228370 ↔ P 542055329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 60228370 = iter 117 542055329 := by
  decide +kernel
/-- Cell 5 at j = 3267: u = 3 + 3267*64 = 209091, B = 120436498, arrivals 146/111. -/
theorem cell5_arrivals :
    iter 146 120436498 = 1 ∧ iter 111 1083928481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120436498 ↔ P 1083928481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 120436498 ≠ iter k 1083928481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3267: u = 99 + 3267*128 = 418275, B = 240926482, arrivals 223/66. -/
theorem cell6_arrivals :
    iter 223 240926482 = 1 ∧ iter 66 2168338337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240926482 ↔ P 2168338337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 240926482 ≠ iter k 2168338337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3267: u = 35 + 3267*256 = 836387, B = 481758994, arrivals 167/110. -/
theorem cell7_arrivals :
    iter 167 481758994 = 1 ∧ iter 110 4335830945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481758994 ↔ P 4335830945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 481758994 ≠ iter k 4335830945 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3267: u = 419 + 3267*512 = 1673123, B = 963718930, arrivals 141/130. -/
theorem cell8_arrivals :
    iter 141 963718930 = 1 ∧ iter 130 8673470369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963718930 ↔ P 8673470369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 963718930 ≠ iter k 8673470369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3267: u = 675 + 3267*1024 = 3346083, B = 1927343890, arrivals 142/180. -/
theorem cell9_arrivals :
    iter 142 1927343890 = 1 ∧ iter 180 17346095009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1927343890 ↔ P 17346095009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1927343890 = iter 179 17346095009 := by
  decide +kernel
/-- Cell 10 at j = 3267: u = 163 + 3267*2048 = 6690979, B = 3854003986, arrivals 170/181. -/
theorem cell10_arrivals :
    iter 170 3854003986 = 1 ∧ iter 181 34686035873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3854003986 ↔ P 34686035873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3854003986 ≠ iter k 34686035873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3267: u = 1187 + 3267*4096 = 13382819, B = 7708503826, arrivals 144/182. -/
theorem cell11_arrivals :
    iter 144 7708503826 = 1 ∧ iter 182 69376534433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7708503826 ↔ P 69376534433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 7708503826 = iter 181 69376534433 := by
  decide +kernel
/-- Cell 12 at j = 3267: u = 7331 + 3267*8192 = 26770595, B = 15419862802, arrivals 118/172. -/
theorem cell12_arrivals :
    iter 118 15419862802 = 1 ∧ iter 172 138778765217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15419862802 ↔ P 138778765217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15419862802 = iter 171 138778765217 := by
  decide +kernel
/-- Cell 13 at j = 3267: u = 3235 + 3267*16384 = 53529763, B = 30833143570, arrivals 154/173. -/
theorem cell13_arrivals :
    iter 154 30833143570 = 1 ∧ iter 173 277498292129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30833143570 ↔ P 277498292129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30833143570 ≠ iter k 277498292129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3267: u = 11427 + 3267*32768 = 107064483, B = 61669142290, arrivals 193/120. -/
theorem cell14_arrivals :
    iter 193 61669142290 = 1 ∧ iter 120 555022280609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61669142290 ↔ P 555022280609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61669142290 ≠ iter k 555022280609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3267: u = 27811 + 3267*131072 = 428240035, B = 246666260242, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 246666260242 = 1 ∧ iter 138 2219996342177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246666260242 ↔ P 2219996342177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 57943037. -/
theorem cell16_meet : iter 39 246666260242 = iter 39 2219996342177 := by
  decide +kernel
/-- Cell 17 at j = 3267: u = 224419 + 3267*262144 = 856648867, B = 493429747474, arrivals 123/196. -/
theorem cell17_arrivals :
    iter 123 493429747474 = 1 ∧ iter 196 4440867727265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493429747474 ↔ P 4440867727265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 493429747474 ≠ iter k 4440867727265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3267: u = 93347 + 3267*524288 = 1712942243, B = 986654732050, arrivals 197/140. -/
theorem cell18_arrivals :
    iter 197 986654732050 = 1 ∧ iter 140 8879892588449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986654732050 ↔ P 8879892588449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 986654732050 ≠ iter k 8879892588449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3267: u = 409824419 + 3267*452984832 = 1480311270563, B = 852659291844370, arrivals 221/194. -/
theorem cell28_arrivals :
    iter 221 852659291844370 = 1 ∧ iter 194 7673933626599329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852659291844370 ↔ P 7673933626599329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 852659291844370 ≠ iter k 7673933626599329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3267: [2, 5, 6, 7, 8, 10, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15058450 ≠ iter k 135526049 ∧
    iter k 120436498 ≠ iter k 1083928481 ∧
    iter k 240926482 ≠ iter k 2168338337 ∧
    iter k 481758994 ≠ iter k 4335830945 ∧
    iter k 963718930 ≠ iter k 8673470369 ∧
    iter k 3854003986 ≠ iter k 34686035873 ∧
    iter k 30833143570 ≠ iter k 277498292129 ∧
    iter k 61669142290 ≠ iter k 555022280609 ∧
    iter k 493429747474 ≠ iter k 4440867727265 ∧
    iter k 986654732050 ≠ iter k 8879892588449 ∧
    iter k 852659291844370 ≠ iter k 7673933626599329 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3267
