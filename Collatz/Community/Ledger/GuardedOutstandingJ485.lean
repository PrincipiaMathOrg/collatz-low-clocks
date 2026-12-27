set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 485.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 485, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 485 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 485.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ485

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










/-- Cell 0 at j = 485: u = 0 + 485*2 = 970, B = 558802, arrivals 78/59. -/
theorem cell0_arrivals :
    iter 78 558802 = 1 ∧ iter 59 5029217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558802 ↔ P 5029217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 558802 ≠ iter k 5029217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 485: u = 1 + 485*4 = 1941, B = 1118098, arrivals 90/79. -/
theorem cell1_arrivals :
    iter 90 1118098 = 1 ∧ iter 79 10062881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118098 ↔ P 10062881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1118098 ≠ iter k 10062881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 485: u = 7 + 485*8 = 3887, B = 2238994, arrivals 137/80. -/
theorem cell2_arrivals :
    iter 137 2238994 = 1 ∧ iter 80 20150945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2238994 ↔ P 20150945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2238994 ≠ iter k 20150945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 485: u = 11 + 485*16 = 7771, B = 4476178, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 4476178 = 1 ∧ iter 92 40285601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4476178 ↔ P 40285601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 756209. -/
theorem cell3_meet : iter 20 4476178 = iter 20 40285601 := by
  decide +kernel
/-- Cell 4 at j = 485: u = 19 + 485*32 = 15539, B = 8950546, arrivals 82/185. -/
theorem cell4_arrivals :
    iter 82 8950546 = 1 ∧ iter 185 80554913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8950546 ↔ P 80554913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8950546 ≠ iter k 80554913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 485: u = 3 + 485*64 = 31043, B = 17880850, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 17880850 = 1 ∧ iter 140 160927649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17880850 ↔ P 160927649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 403229. -/
theorem cell5_meet : iter 34 17880850 = iter 34 160927649 := by
  decide +kernel
/-- Cell 6 at j = 485: u = 99 + 485*128 = 62179, B = 35815186, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 35815186 = 1 ∧ iter 111 322336673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35815186 ↔ P 322336673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 17057. -/
theorem cell6_meet : iter 57 35815186 = iter 57 322336673 := by
  decide +kernel
/-- Cell 7 at j = 485: u = 35 + 485*256 = 124195, B = 71536402, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 71536402 = 1 ∧ iter 123 643827617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71536402 ↔ P 643827617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 2266013. -/
theorem cell7_meet : iter 24 71536402 = iter 24 643827617 := by
  decide +kernel
/-- Cell 8 at j = 485: u = 419 + 485*512 = 248739, B = 143273746, arrivals 170/170. -/
theorem cell8_arrivals :
    iter 170 143273746 = 1 ∧ iter 170 1289463713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143273746 ↔ P 1289463713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 3403793. -/
theorem cell8_meet : iter 26 143273746 = iter 26 1289463713 := by
  decide +kernel
/-- Cell 9 at j = 485: u = 675 + 485*1024 = 497315, B = 286453522, arrivals 87/87. -/
theorem cell9_arrivals :
    iter 87 286453522 = 1 ∧ iter 87 2578081697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286453522 ↔ P 2578081697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 4536902. -/
theorem cell9_meet : iter 25 286453522 = iter 25 2578081697 := by
  decide +kernel
/-- Cell 10 at j = 485: u = 163 + 485*2048 = 993443, B = 572223250, arrivals 115/88. -/
theorem cell10_arrivals :
    iter 115 572223250 = 1 ∧ iter 88 5150009249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572223250 ↔ P 5150009249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 572223250 ≠ iter k 5150009249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 485: u = 1187 + 485*4096 = 1987747, B = 1144942354, arrivals 165/92. -/
theorem cell11_arrivals :
    iter 165 1144942354 = 1 ∧ iter 92 10304481185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144942354 ↔ P 10304481185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1144942354 ≠ iter k 10304481185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 485: u = 7331 + 485*8192 = 3980451, B = 2292739858, arrivals 117/147. -/
theorem cell12_arrivals :
    iter 117 2292739858 = 1 ∧ iter 147 20634658721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2292739858 ↔ P 20634658721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 2292739858 = iter 146 20634658721 := by
  decide +kernel
/-- Cell 13 at j = 485: u = 3235 + 485*16384 = 7949475, B = 4578897682, arrivals 156/91. -/
theorem cell13_arrivals :
    iter 156 4578897682 = 1 ∧ iter 91 41210079137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4578897682 ↔ P 41210079137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4578897682 ≠ iter k 41210079137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 485: u = 11427 + 485*32768 = 15903907, B = 9160650514, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 9160650514 = 1 ∧ iter 130 82445854625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9160650514 ↔ P 82445854625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 291161. -/
theorem cell14_meet : iter 72 9160650514 = iter 72 82445854625 := by
  decide +kernel
/-- Cell 16 at j = 485: u = 27811 + 485*131072 = 63597731, B = 36632293138, arrivals 124/159. -/
theorem cell16_arrivals :
    iter 124 36632293138 = 1 ∧ iter 159 329690638241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36632293138 ↔ P 329690638241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 36632293138 ≠ iter k 329690638241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 485: u = 224419 + 485*262144 = 127364259, B = 73361813266, arrivals 114/301. -/
theorem cell17_arrivals :
    iter 114 73361813266 = 1 ∧ iter 301 660256319393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73361813266 ↔ P 660256319393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 73361813266 ≠ iter k 660256319393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 485: u = 93347 + 485*524288 = 254373027, B = 146518863634, arrivals 99/145. -/
theorem cell18_arrivals :
    iter 99 146518863634 = 1 ∧ iter 145 1318669772705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146518863634 ↔ P 1318669772705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 146518863634 = iter 144 1318669772705 := by
  decide +kernel
/-- Cell 28 at j = 485: u = 409824419 + 485*452984832 = 220107467939, B = 126781901532946, arrivals 307/196. -/
theorem cell28_arrivals :
    iter 307 126781901532946 = 1 ∧ iter 196 1141037113796513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126781901532946 ↔ P 1141037113796513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 126781901532946 ≠ iter k 1141037113796513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 485: [0, 1, 2, 4, 10, 11, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 558802 ≠ iter k 5029217 ∧
    iter k 1118098 ≠ iter k 10062881 ∧
    iter k 2238994 ≠ iter k 20150945 ∧
    iter k 8950546 ≠ iter k 80554913 ∧
    iter k 572223250 ≠ iter k 5150009249 ∧
    iter k 1144942354 ≠ iter k 10304481185 ∧
    iter k 4578897682 ≠ iter k 41210079137 ∧
    iter k 36632293138 ≠ iter k 329690638241 ∧
    iter k 73361813266 ≠ iter k 660256319393 ∧
    iter k 126781901532946 ≠ iter k 1141037113796513 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ485
