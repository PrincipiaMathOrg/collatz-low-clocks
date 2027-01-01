set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2763.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2763, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2763 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2763.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2763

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










/-- Cell 0 at j = 2763: u = 0 + 2763*2 = 5526, B = 3183058, arrivals 174/128. -/
theorem cell0_arrivals :
    iter 174 3183058 = 1 ∧ iter 128 28647521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3183058 ↔ P 28647521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 173, value 2. -/
theorem cell0_meet : iter 173 3183058 = iter 173 28647521 := by
  decide +kernel
/-- Cell 1 at j = 2763: u = 1 + 2763*4 = 11053, B = 6366610, arrivals 53/156. -/
theorem cell1_arrivals :
    iter 53 6366610 = 1 ∧ iter 156 57299489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6366610 ↔ P 57299489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6366610 ≠ iter k 57299489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2763: u = 7 + 2763*8 = 22111, B = 12736018, arrivals 149/111. -/
theorem cell2_arrivals :
    iter 149 12736018 = 1 ∧ iter 111 114624161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12736018 ↔ P 114624161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12736018 = iter 148 114624161 := by
  decide +kernel
/-- Cell 3 at j = 2763: u = 11 + 2763*16 = 44219, B = 25470226, arrivals 74/139. -/
theorem cell3_arrivals :
    iter 74 25470226 = 1 ∧ iter 139 229232033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25470226 ↔ P 229232033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25470226 ≠ iter k 229232033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2763: u = 19 + 2763*32 = 88435, B = 50938642, arrivals 178/216. -/
theorem cell4_arrivals :
    iter 178 50938642 = 1 ∧ iter 216 458447777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50938642 ↔ P 458447777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 215, value 2. -/
theorem cell4_meet : iter 215 50938642 = iter 215 458447777 := by
  decide +kernel
/-- Cell 5 at j = 2763: u = 3 + 2763*64 = 176835, B = 101857042, arrivals 152/133. -/
theorem cell5_arrivals :
    iter 152 101857042 = 1 ∧ iter 133 916713377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101857042 ↔ P 916713377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101857042 ≠ iter k 916713377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2763: u = 99 + 2763*128 = 353763, B = 203767570, arrivals 218/180. -/
theorem cell6_arrivals :
    iter 218 203767570 = 1 ∧ iter 180 1833908129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203767570 ↔ P 1833908129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 217, value 2. -/
theorem cell6_meet : iter 217 203767570 = iter 217 1833908129 := by
  decide +kernel
/-- Cell 7 at j = 2763: u = 35 + 2763*256 = 707363, B = 407441170, arrivals 162/143. -/
theorem cell7_arrivals :
    iter 162 407441170 = 1 ∧ iter 143 3666970529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407441170 ↔ P 3666970529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 407441170 ≠ iter k 3666970529 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2763: u = 419 + 2763*512 = 1415075, B = 815083282, arrivals 266/155. -/
theorem cell8_arrivals :
    iter 266 815083282 = 1 ∧ iter 155 7335749537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815083282 ↔ P 7335749537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 815083282 ≠ iter k 7335749537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2763: u = 675 + 2763*1024 = 2829987, B = 1630072594, arrivals 248/183. -/
theorem cell9_arrivals :
    iter 248 1630072594 = 1 ∧ iter 183 14670653345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1630072594 ↔ P 14670653345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1630072594 ≠ iter k 14670653345 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2763: u = 163 + 2763*2048 = 5658787, B = 3259461394, arrivals 184/184. -/
theorem cell10_arrivals :
    iter 184 3259461394 = 1 ∧ iter 184 29335152545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3259461394 ↔ P 29335152545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 68, value 184175. -/
theorem cell10_meet : iter 68 3259461394 = iter 68 29335152545 := by
  decide +kernel
/-- Cell 11 at j = 2763: u = 1187 + 2763*4096 = 11318435, B = 6519418642, arrivals 185/147. -/
theorem cell11_arrivals :
    iter 185 6519418642 = 1 ∧ iter 147 58674767777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6519418642 ↔ P 58674767777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 6519418642 = iter 184 58674767777 := by
  decide +kernel
/-- Cell 12 at j = 2763: u = 7331 + 2763*8192 = 22641827, B = 13041692434, arrivals 186/186. -/
theorem cell12_arrivals :
    iter 186 13041692434 = 1 ∧ iter 186 117375231905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13041692434 ↔ P 117375231905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 40, value 41357972. -/
theorem cell12_meet : iter 40 13041692434 = iter 40 117375231905 := by
  decide +kernel
/-- Cell 13 at j = 2763: u = 3235 + 2763*16384 = 45272227, B = 26076802834, arrivals 160/122. -/
theorem cell13_arrivals :
    iter 160 26076802834 = 1 ∧ iter 122 234691225505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26076802834 ↔ P 234691225505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 26076802834 = iter 159 234691225505 := by
  decide +kernel
/-- Cell 14 at j = 2763: u = 11427 + 2763*32768 = 90549411, B = 52156460818, arrivals 112/169. -/
theorem cell14_arrivals :
    iter 112 52156460818 = 1 ∧ iter 169 469408147361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52156460818 ↔ P 469408147361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52156460818 ≠ iter k 469408147361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2763: u = 27811 + 2763*131072 = 362179747, B = 208615534354, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 208615534354 = 1 ∧ iter 125 1877539809185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208615534354 ↔ P 1877539809185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 294028481. -/
theorem cell16_meet : iter 38 208615534354 = iter 38 1877539809185 := by
  decide +kernel
/-- Cell 17 at j = 2763: u = 224419 + 2763*262144 = 724528291, B = 417328295698, arrivals 199/199. -/
theorem cell17_arrivals :
    iter 199 417328295698 = 1 ∧ iter 199 3755954661281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417328295698 ↔ P 3755954661281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 53, value 353314892. -/
theorem cell17_meet : iter 53 417328295698 = iter 53 3755954661281 := by
  decide +kernel
/-- Cell 18 at j = 2763: u = 93347 + 2763*524288 = 1448701091, B = 834451828498, arrivals 154/119. -/
theorem cell18_arrivals :
    iter 154 834451828498 = 1 ∧ iter 119 7510066456481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834451828498 ↔ P 7510066456481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 834451828498 ≠ iter k 7510066456481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2763: u = 409824419 + 2763*452984832 = 1252006915235, B = 721155983175442, arrivals 178/178. -/
theorem cell28_arrivals :
    iter 178 721155983175442 = 1 ∧ iter 178 6490403848578977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721155983175442 ↔ P 6490403848578977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 153, value 1424. -/
theorem cell28_meet : iter 153 721155983175442 = iter 153 6490403848578977 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2763: [1, 3, 5, 7, 8, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6366610 ≠ iter k 57299489 ∧
    iter k 25470226 ≠ iter k 229232033 ∧
    iter k 101857042 ≠ iter k 916713377 ∧
    iter k 407441170 ≠ iter k 3666970529 ∧
    iter k 815083282 ≠ iter k 7335749537 ∧
    iter k 1630072594 ≠ iter k 14670653345 ∧
    iter k 52156460818 ≠ iter k 469408147361 ∧
    iter k 834451828498 ≠ iter k 7510066456481 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2763
