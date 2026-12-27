set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3392.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3392, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3392 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3392.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3392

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










/-- Cell 0 at j = 3392: u = 0 + 3392*2 = 6784, B = 3907666, arrivals 103/84. -/
theorem cell0_arrivals :
    iter 103 3907666 = 1 ∧ iter 84 35168993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3907666 ↔ P 35168993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3907666 ≠ iter k 35168993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3392: u = 1 + 3392*4 = 13569, B = 7815826, arrivals 85/104. -/
theorem cell1_arrivals :
    iter 85 7815826 = 1 ∧ iter 104 70342433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7815826 ↔ P 70342433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7815826 ≠ iter k 70342433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3392: u = 7 + 3392*8 = 27143, B = 15634450, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 15634450 = 1 ∧ iter 143 140710049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15634450 ↔ P 140710049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 125. -/
theorem cell2_meet : iter 74 15634450 = iter 74 140710049 := by
  decide +kernel
/-- Cell 3 at j = 3392: u = 11 + 3392*16 = 54283, B = 31267090, arrivals 106/144. -/
theorem cell3_arrivals :
    iter 106 31267090 = 1 ∧ iter 144 281403809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31267090 ↔ P 281403809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 31267090 = iter 143 281403809 := by
  decide +kernel
/-- Cell 4 at j = 3392: u = 19 + 3392*32 = 108563, B = 62532370, arrivals 145/107. -/
theorem cell4_arrivals :
    iter 145 62532370 = 1 ∧ iter 107 562791329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62532370 ↔ P 562791329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 62532370 = iter 144 562791329 := by
  decide +kernel
/-- Cell 5 at j = 3392: u = 3 + 3392*64 = 217091, B = 125044498, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 125044498 = 1 ∧ iter 135 1125400481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125044498 ↔ P 1125400481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 14083391. -/
theorem cell5_meet : iter 19 125044498 = iter 19 1125400481 := by
  decide +kernel
/-- Cell 6 at j = 3392: u = 99 + 3392*128 = 434275, B = 250142482, arrivals 128/231. -/
theorem cell6_arrivals :
    iter 128 250142482 = 1 ∧ iter 231 2251282337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250142482 ↔ P 2251282337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 250142482 ≠ iter k 2251282337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3392: u = 35 + 3392*256 = 868387, B = 500190994, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 500190994 = 1 ∧ iter 175 4501718945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500190994 ↔ P 4501718945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50075579. -/
theorem cell7_meet : iter 16 500190994 = iter 16 4501718945 := by
  decide +kernel
/-- Cell 8 at j = 3392: u = 419 + 3392*512 = 1737123, B = 1000582930, arrivals 233/233. -/
theorem cell8_arrivals :
    iter 233 1000582930 = 1 ∧ iter 233 9005246369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000582930 ↔ P 9005246369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 75128456. -/
theorem cell8_meet : iter 18 1000582930 = iter 18 9005246369 := by
  decide +kernel
/-- Cell 9 at j = 3392: u = 675 + 3392*1024 = 3474083, B = 2001071890, arrivals 93/150. -/
theorem cell9_arrivals :
    iter 93 2001071890 = 1 ∧ iter 150 18009647009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2001071890 ↔ P 18009647009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2001071890 ≠ iter k 18009647009 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3392: u = 163 + 3392*2048 = 6946979, B = 4001459986, arrivals 140/178. -/
theorem cell10_arrivals :
    iter 140 4001459986 = 1 ∧ iter 178 36013139873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4001459986 ↔ P 36013139873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4001459986 = iter 177 36013139873 := by
  decide +kernel
/-- Cell 11 at j = 3392: u = 1187 + 3392*4096 = 13894819, B = 8003415826, arrivals 114/247. -/
theorem cell11_arrivals :
    iter 114 8003415826 = 1 ∧ iter 247 72030742433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8003415826 ↔ P 72030742433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8003415826 ≠ iter k 72030742433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3392: u = 7331 + 3392*8192 = 27794595, B = 16009686802, arrivals 153/153. -/
theorem cell12_arrivals :
    iter 153 16009686802 = 1 ∧ iter 153 144087181217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16009686802 ↔ P 144087181217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 84, value 125. -/
theorem cell12_meet : iter 84 16009686802 = iter 84 144087181217 := by
  decide +kernel
/-- Cell 13 at j = 3392: u = 3235 + 3392*16384 = 55577763, B = 32012791570, arrivals 211/135. -/
theorem cell13_arrivals :
    iter 211 32012791570 = 1 ∧ iter 135 288115124129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32012791570 ↔ P 288115124129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 32012791570 = iter 210 288115124129 := by
  decide +kernel
/-- Cell 14 at j = 3392: u = 11427 + 3392*32768 = 111160483, B = 64028438290, arrivals 228/163. -/
theorem cell14_arrivals :
    iter 228 64028438290 = 1 ∧ iter 163 576255944609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64028438290 ↔ P 576255944609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64028438290 ≠ iter k 576255944609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3392: u = 27811 + 3392*131072 = 444624035, B = 256103444242, arrivals 222/138. -/
theorem cell16_arrivals :
    iter 222 256103444242 = 1 ∧ iter 138 2304930998177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256103444242 ↔ P 2304930998177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 256103444242 = iter 221 2304930998177 := by
  decide +kernel
/-- Cell 17 at j = 3392: u = 224419 + 3392*262144 = 889416867, B = 512304115474, arrivals 158/307. -/
theorem cell17_arrivals :
    iter 158 512304115474 = 1 ∧ iter 307 4610737039265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512304115474 ↔ P 4610737039265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 512304115474 ≠ iter k 4610737039265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3392: u = 93347 + 3392*524288 = 1778478243, B = 1024403468050, arrivals 140/186. -/
theorem cell18_arrivals :
    iter 140 1024403468050 = 1 ∧ iter 186 9219631212449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024403468050 ↔ P 9219631212449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 1024403468050 = iter 185 9219631212449 := by
  decide +kernel
/-- Cell 28 at j = 3392: u = 409824419 + 3392*452984832 = 1536934374563, B = 885274199748370, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 885274199748370 = 1 ∧ iter 248 7967467797735329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885274199748370 ↔ P 7967467797735329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 1332414615413. -/
theorem cell28_meet : iter 49 885274199748370 = iter 49 7967467797735329 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3392: [0, 1, 6, 9, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3907666 ≠ iter k 35168993 ∧
    iter k 7815826 ≠ iter k 70342433 ∧
    iter k 250142482 ≠ iter k 2251282337 ∧
    iter k 2001071890 ≠ iter k 18009647009 ∧
    iter k 8003415826 ≠ iter k 72030742433 ∧
    iter k 64028438290 ≠ iter k 576255944609 ∧
    iter k 512304115474 ≠ iter k 4610737039265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3392
