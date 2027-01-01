set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3615.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3615, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3615 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3615.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3615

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










/-- Cell 0 at j = 3615: u = 0 + 3615*2 = 7230, B = 4164562, arrivals 130/92. -/
theorem cell0_arrivals :
    iter 130 4164562 = 1 ∧ iter 92 37481057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4164562 ↔ P 37481057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4164562 = iter 129 37481057 := by
  decide +kernel
/-- Cell 1 at j = 3615: u = 1 + 3615*4 = 14461, B = 8329618, arrivals 93/131. -/
theorem cell1_arrivals :
    iter 93 8329618 = 1 ∧ iter 131 74966561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8329618 ↔ P 74966561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8329618 = iter 130 74966561 := by
  decide +kernel
/-- Cell 2 at j = 3615: u = 7 + 3615*8 = 28927, B = 16662034, arrivals 94/108. -/
theorem cell2_arrivals :
    iter 94 16662034 = 1 ∧ iter 108 149958305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16662034 ↔ P 149958305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 16662034 = iter 107 149958305 := by
  decide +kernel
/-- Cell 3 at j = 3615: u = 11 + 3615*16 = 57851, B = 33322258, arrivals 76/206. -/
theorem cell3_arrivals :
    iter 76 33322258 = 1 ∧ iter 206 299900321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33322258 ↔ P 299900321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 33322258 = iter 205 299900321 := by
  decide +kernel
/-- Cell 4 at j = 3615: u = 19 + 3615*32 = 115699, B = 66642706, arrivals 110/96. -/
theorem cell4_arrivals :
    iter 110 66642706 = 1 ∧ iter 96 599784353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66642706 ↔ P 599784353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 66642706 = iter 109 599784353 := by
  decide +kernel
/-- Cell 5 at j = 3615: u = 3 + 3615*64 = 231363, B = 133265170, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 133265170 = 1 ∧ iter 135 1199386529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133265170 ↔ P 1199386529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 12664064. -/
theorem cell5_meet : iter 24 133265170 = iter 24 1199386529 := by
  decide +kernel
/-- Cell 6 at j = 3615: u = 99 + 3615*128 = 462819, B = 266583826, arrivals 79/112. -/
theorem cell6_arrivals :
    iter 79 266583826 = 1 ∧ iter 112 2399254433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266583826 ↔ P 2399254433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 266583826 ≠ iter k 2399254433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3615: u = 35 + 3615*256 = 925475, B = 533073682, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 533073682 = 1 ∧ iter 129 4797663137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533073682 ↔ P 4797663137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 120077012. -/
theorem cell7_meet : iter 18 533073682 = iter 18 4797663137 := by
  decide +kernel
/-- Cell 8 at j = 3615: u = 419 + 3615*512 = 1851299, B = 1066348306, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1066348306 = 1 ∧ iter 146 9597134753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066348306 ↔ P 9597134753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 38000279. -/
theorem cell8_meet : iter 27 1066348306 = iter 27 9597134753 := by
  decide +kernel
/-- Cell 9 at j = 3615: u = 675 + 3615*1024 = 3702435, B = 2132602642, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 2132602642 = 1 ∧ iter 115 19193423777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2132602642 ↔ P 19193423777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 104, value 227. -/
theorem cell9_meet : iter 104 2132602642 = iter 104 19193423777 := by
  decide +kernel
/-- Cell 10 at j = 3615: u = 163 + 3615*2048 = 7403683, B = 4264521490, arrivals 102/178. -/
theorem cell10_arrivals :
    iter 102 4264521490 = 1 ∧ iter 178 38380693409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4264521490 ↔ P 38380693409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4264521490 = iter 177 38380693409 := by
  decide +kernel
/-- Cell 11 at j = 3615: u = 1187 + 3615*4096 = 14808227, B = 8529538834, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8529538834 = 1 ∧ iter 149 76765849505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8529538834 ↔ P 76765849505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 73, value 135551. -/
theorem cell11_meet : iter 73 8529538834 = iter 73 76765849505 := by
  decide +kernel
/-- Cell 12 at j = 3615: u = 7331 + 3615*8192 = 29621411, B = 17061932818, arrivals 85/118. -/
theorem cell12_arrivals :
    iter 85 17061932818 = 1 ∧ iter 118 153557395361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17061932818 ↔ P 153557395361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17061932818 ≠ iter k 153557395361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3615: u = 3235 + 3615*16384 = 59231395, B = 34117283602, arrivals 143/173. -/
theorem cell13_arrivals :
    iter 143 34117283602 = 1 ∧ iter 173 307055552417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34117283602 ↔ P 307055552417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 34117283602 = iter 172 307055552417 := by
  decide +kernel
/-- Cell 14 at j = 3615: u = 11427 + 3615*32768 = 118467747, B = 68237422354, arrivals 136/209. -/
theorem cell14_arrivals :
    iter 136 68237422354 = 1 ∧ iter 209 614136801185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68237422354 ↔ P 614136801185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68237422354 ≠ iter k 614136801185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3615: u = 27811 + 3615*131072 = 473853091, B = 272939380498, arrivals 122/176. -/
theorem cell16_arrivals :
    iter 122 272939380498 = 1 ∧ iter 176 2456454424481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272939380498 ↔ P 2456454424481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 272939380498 = iter 175 2456454424481 := by
  decide +kernel
/-- Cell 17 at j = 3615: u = 224419 + 3615*262144 = 947874979, B = 545975987986, arrivals 123/250. -/
theorem cell17_arrivals :
    iter 123 545975987986 = 1 ∧ iter 250 4913783891873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545975987986 ↔ P 4913783891873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 545975987986 ≠ iter k 4913783891873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3615: u = 93347 + 3615*524288 = 1895394467, B = 1091747213074, arrivals 124/232. -/
theorem cell18_arrivals :
    iter 124 1091747213074 = 1 ∧ iter 232 9825724917665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091747213074 ↔ P 9825724917665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 1091747213074 = iter 231 9825724917665 := by
  decide +kernel
/-- Cell 28 at j = 3615: u = 409824419 + 3615*452984832 = 1637949992099, B = 943459195449106, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 943459195449106 = 1 ∧ iter 237 8491132759041953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943459195449106 ↔ P 8491132759041953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 23374289567. -/
theorem cell28_meet : iter 47 943459195449106 = iter 47 8491132759041953 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3615: [6, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 266583826 ≠ iter k 2399254433 ∧
    iter k 17061932818 ≠ iter k 153557395361 ∧
    iter k 68237422354 ≠ iter k 614136801185 ∧
    iter k 545975987986 ≠ iter k 4913783891873 :=
  ⟨cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3615
