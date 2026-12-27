set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2291.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2291, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2291 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2291.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2291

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










/-- Cell 0 at j = 2291: u = 0 + 2291*2 = 4582, B = 2639314, arrivals 85/115. -/
theorem cell0_arrivals :
    iter 85 2639314 = 1 ∧ iter 115 23753825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2639314 ↔ P 23753825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2639314 = iter 114 23753825 := by
  decide +kernel
/-- Cell 1 at j = 2291: u = 1 + 2291*4 = 9165, B = 5279122, arrivals 143/124. -/
theorem cell1_arrivals :
    iter 143 5279122 = 1 ∧ iter 124 47512097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5279122 ↔ P 47512097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5279122 ≠ iter k 47512097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2291: u = 7 + 2291*8 = 18335, B = 10561042, arrivals 68/152. -/
theorem cell2_arrivals :
    iter 68 10561042 = 1 ∧ iter 152 95049377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10561042 ↔ P 95049377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10561042 = iter 151 95049377 := by
  decide +kernel
/-- Cell 3 at j = 2291: u = 11 + 2291*16 = 36667, B = 21120274, arrivals 88/53. -/
theorem cell3_arrivals :
    iter 88 21120274 = 1 ∧ iter 53 190082465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21120274 ↔ P 190082465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21120274 ≠ iter k 190082465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2291: u = 19 + 2291*32 = 73331, B = 42238738, arrivals 135/173. -/
theorem cell4_arrivals :
    iter 135 42238738 = 1 ∧ iter 173 380148641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42238738 ↔ P 380148641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 42238738 = iter 172 380148641 := by
  decide +kernel
/-- Cell 5 at j = 2291: u = 3 + 2291*64 = 146627, B = 84457234, arrivals 120/231. -/
theorem cell5_arrivals :
    iter 120 84457234 = 1 ∧ iter 231 760115105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84457234 ↔ P 760115105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84457234 ≠ iter k 760115105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2291: u = 99 + 2291*128 = 293347, B = 168967954, arrivals 186/91. -/
theorem cell6_arrivals :
    iter 186 168967954 = 1 ∧ iter 91 1520711585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168967954 ↔ P 1520711585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 168967954 ≠ iter k 1520711585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2291: u = 35 + 2291*256 = 586531, B = 337841938, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 337841938 = 1 ∧ iter 119 3040577441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337841938 ↔ P 3040577441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 114150404. -/
theorem cell7_meet : iter 19 337841938 = iter 19 3040577441 := by
  decide +kernel
/-- Cell 8 at j = 2291: u = 419 + 2291*512 = 1173411, B = 675884818, arrivals 120/93. -/
theorem cell8_arrivals :
    iter 120 675884818 = 1 ∧ iter 93 6082963361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675884818 ↔ P 6082963361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 675884818 ≠ iter k 6082963361 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2291: u = 675 + 2291*1024 = 2346659, B = 1351675666, arrivals 78/197. -/
theorem cell9_arrivals :
    iter 78 1351675666 = 1 ∧ iter 197 12165080993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1351675666 ↔ P 12165080993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1351675666 ≠ iter k 12165080993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2291: u = 163 + 2291*2048 = 4692131, B = 2702667538, arrivals 95/95. -/
theorem cell10_arrivals :
    iter 95 2702667538 = 1 ∧ iter 95 24324007841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2702667538 ↔ P 24324007841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 71504. -/
theorem cell10_meet : iter 58 2702667538 = iter 58 24324007841 := by
  decide +kernel
/-- Cell 11 at j = 2291: u = 1187 + 2291*4096 = 9385123, B = 5405830930, arrivals 142/180. -/
theorem cell11_arrivals :
    iter 142 5405830930 = 1 ∧ iter 180 48652478369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5405830930 ↔ P 48652478369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 2. -/
theorem cell11_meet : iter 179 5405830930 = iter 179 48652478369 := by
  decide +kernel
/-- Cell 12 at j = 2291: u = 7331 + 2291*8192 = 18775203, B = 10814517010, arrivals 162/192. -/
theorem cell12_arrivals :
    iter 162 10814517010 = 1 ∧ iter 192 97330653089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10814517010 ↔ P 97330653089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 10814517010 = iter 191 97330653089 := by
  decide +kernel
/-- Cell 13 at j = 2291: u = 3235 + 2291*16384 = 37538979, B = 21622451986, arrivals 112/112. -/
theorem cell13_arrivals :
    iter 112 21622451986 = 1 ∧ iter 112 194602067873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21622451986 ↔ P 194602067873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 38570276. -/
theorem cell13_meet : iter 44 21622451986 = iter 44 194602067873 := by
  decide +kernel
/-- Cell 14 at j = 2291: u = 11427 + 2291*32768 = 75082915, B = 43247759122, arrivals 113/267. -/
theorem cell14_arrivals :
    iter 113 43247759122 = 1 ∧ iter 267 389229832097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43247759122 ↔ P 389229832097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 266, value 2. -/
theorem cell14_meet : iter 266 43247759122 = iter 266 389229832097 := by
  decide +kernel
/-- Cell 16 at j = 2291: u = 27811 + 2291*131072 = 300313763, B = 172980727570, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 172980727570 = 1 ∧ iter 147 1556826548129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172980727570 ↔ P 1556826548129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 1287137. -/
theorem cell16_meet : iter 63 172980727570 = iter 63 1556826548129 := by
  decide +kernel
/-- Cell 17 at j = 2291: u = 224419 + 2291*262144 = 600796323, B = 346058682130, arrivals 197/289. -/
theorem cell17_arrivals :
    iter 197 346058682130 = 1 ∧ iter 289 3114528139169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346058682130 ↔ P 3114528139169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 288, value 2. -/
theorem cell17_meet : iter 288 346058682130 = iter 288 3114528139169 := by
  decide +kernel
/-- Cell 18 at j = 2291: u = 93347 + 2291*524288 = 1201237155, B = 691912601362, arrivals 141/244. -/
theorem cell18_arrivals :
    iter 141 691912601362 = 1 ∧ iter 244 6227213412257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691912601362 ↔ P 6227213412257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 691912601362 ≠ iter k 6227213412257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2291: u = 409824419 + 2291*452984832 = 1038198074531, B = 598002090929938, arrivals 176/203. -/
theorem cell28_arrivals :
    iter 176 598002090929938 = 1 ∧ iter 203 5382018818369441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598002090929938 ↔ P 5382018818369441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 598002090929938 ≠ iter k 5382018818369441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2291: [1, 3, 5, 6, 8, 9, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5279122 ≠ iter k 47512097 ∧
    iter k 21120274 ≠ iter k 190082465 ∧
    iter k 84457234 ≠ iter k 760115105 ∧
    iter k 168967954 ≠ iter k 1520711585 ∧
    iter k 675884818 ≠ iter k 6082963361 ∧
    iter k 1351675666 ≠ iter k 12165080993 ∧
    iter k 691912601362 ≠ iter k 6227213412257 ∧
    iter k 598002090929938 ≠ iter k 5382018818369441 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2291
