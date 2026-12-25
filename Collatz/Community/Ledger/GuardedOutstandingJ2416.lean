set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2416.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2416, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2416 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2416.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2416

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










/-- Cell 0 at j = 2416: u = 0 + 2416*2 = 4832, B = 2783314, arrivals 131/120. -/
theorem cell0_arrivals :
    iter 131 2783314 = 1 ∧ iter 120 25049825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2783314 ↔ P 25049825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2783314 ≠ iter k 25049825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2416: u = 1 + 2416*4 = 9665, B = 5567122, arrivals 151/151. -/
theorem cell1_arrivals :
    iter 151 5567122 = 1 ∧ iter 151 50104097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5567122 ↔ P 50104097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 5303. -/
theorem cell1_meet : iter 56 5567122 = iter 56 50104097 := by
  decide +kernel
/-- Cell 2 at j = 2416: u = 7 + 2416*8 = 19335, B = 11137042, arrivals 152/255. -/
theorem cell2_arrivals :
    iter 152 11137042 = 1 ∧ iter 255 100233377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11137042 ↔ P 100233377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11137042 ≠ iter k 100233377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2416: u = 11 + 2416*16 = 38667, B = 22272274, arrivals 199/123. -/
theorem cell3_arrivals :
    iter 199 22272274 = 1 ∧ iter 123 200450465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22272274 ↔ P 200450465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 198, value 2. -/
theorem cell3_meet : iter 198 22272274 = iter 198 200450465 := by
  decide +kernel
/-- Cell 4 at j = 2416: u = 19 + 2416*32 = 77331, B = 44542738, arrivals 116/124. -/
theorem cell4_arrivals :
    iter 116 44542738 = 1 ∧ iter 124 400884641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44542738 ↔ P 400884641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 44542738 = iter 123 400884641 := by
  decide +kernel
/-- Cell 5 at j = 2416: u = 3 + 2416*64 = 154627, B = 89065234, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 89065234 = 1 ∧ iter 144 801587105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89065234 ↔ P 801587105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 11285048. -/
theorem cell5_meet : iter 22 89065234 = iter 22 801587105 := by
  decide +kernel
/-- Cell 6 at j = 2416: u = 99 + 2416*128 = 309347, B = 178183954, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 178183954 = 1 ∧ iter 99 1603655585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178183954 ↔ P 1603655585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 36163784. -/
theorem cell6_meet : iter 34 178183954 = iter 34 1603655585 := by
  decide +kernel
/-- Cell 7 at j = 2416: u = 35 + 2416*256 = 618531, B = 356273938, arrivals 184/184. -/
theorem cell7_arrivals :
    iter 184 356273938 = 1 ∧ iter 184 3206465441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356273938 ↔ P 3206465441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35667623. -/
theorem cell7_meet : iter 16 356273938 = iter 16 3206465441 := by
  decide +kernel
/-- Cell 8 at j = 2416: u = 419 + 2416*512 = 1237411, B = 712748818, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 712748818 = 1 ∧ iter 131 6414739361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712748818 ↔ P 6414739361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 53516522. -/
theorem cell8_meet : iter 18 712748818 = iter 18 6414739361 := by
  decide +kernel
/-- Cell 9 at j = 2416: u = 675 + 2416*1024 = 2474659, B = 1425403666, arrivals 140/129. -/
theorem cell9_arrivals :
    iter 140 1425403666 = 1 ∧ iter 129 12828632993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1425403666 ↔ P 12828632993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1425403666 ≠ iter k 12828632993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2416: u = 163 + 2416*2048 = 4948131, B = 2850123538, arrivals 84/187. -/
theorem cell10_arrivals :
    iter 84 2850123538 = 1 ∧ iter 187 25651111841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2850123538 ↔ P 25651111841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2850123538 ≠ iter k 25651111841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2416: u = 1187 + 2416*4096 = 9897123, B = 5700742930, arrivals 150/169. -/
theorem cell11_arrivals :
    iter 150 5700742930 = 1 ∧ iter 169 51306686369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5700742930 ↔ P 51306686369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5700742930 ≠ iter k 51306686369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2416: u = 7331 + 2416*8192 = 19799203, B = 11404341010, arrivals 86/181. -/
theorem cell12_arrivals :
    iter 86 11404341010 = 1 ∧ iter 181 102639069089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11404341010 ↔ P 102639069089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11404341010 ≠ iter k 102639069089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2416: u = 3235 + 2416*16384 = 39586979, B = 22802099986, arrivals 120/217. -/
theorem cell13_arrivals :
    iter 120 22802099986 = 1 ∧ iter 217 205218899873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22802099986 ↔ P 205218899873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22802099986 ≠ iter k 205218899873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2416: u = 11427 + 2416*32768 = 79178915, B = 45607055122, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 45607055122 = 1 ∧ iter 153 410463496097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45607055122 ↔ P 410463496097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 407693. -/
theorem cell14_meet : iter 77 45607055122 = iter 77 410463496097 := by
  decide +kernel
/-- Cell 16 at j = 2416: u = 27811 + 2416*131072 = 316697763, B = 182417911570, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 182417911570 = 1 ∧ iter 155 1641761204129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182417911570 ↔ P 1641761204129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 80, value 203834. -/
theorem cell16_meet : iter 80 182417911570 = iter 80 1641761204129 := by
  decide +kernel
/-- Cell 17 at j = 2416: u = 224419 + 2416*262144 = 633564323, B = 364933050130, arrivals 137/197. -/
theorem cell17_arrivals :
    iter 137 364933050130 = 1 ∧ iter 197 3284397451169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364933050130 ↔ P 3284397451169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 364933050130 = iter 196 3284397451169 := by
  decide +kernel
/-- Cell 18 at j = 2416: u = 93347 + 2416*524288 = 1266773155, B = 729661337362, arrivals 214/195. -/
theorem cell18_arrivals :
    iter 214 729661337362 = 1 ∧ iter 195 6566952036257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729661337362 ↔ P 6566952036257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 729661337362 ≠ iter k 6566952036257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2416: u = 409824419 + 2416*452984832 = 1094821178531, B = 630616998833938, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 630616998833938 = 1 ∧ iter 181 5675552989505441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630616998833938 ↔ P 5675552989505441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 167216843. -/
theorem cell28_meet : iter 90 630616998833938 = iter 90 5675552989505441 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2416: [0, 2, 9, 10, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2783314 ≠ iter k 25049825 ∧
    iter k 11137042 ≠ iter k 100233377 ∧
    iter k 1425403666 ≠ iter k 12828632993 ∧
    iter k 2850123538 ≠ iter k 25651111841 ∧
    iter k 5700742930 ≠ iter k 51306686369 ∧
    iter k 11404341010 ≠ iter k 102639069089 ∧
    iter k 22802099986 ≠ iter k 205218899873 ∧
    iter k 729661337362 ≠ iter k 6566952036257 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2416
