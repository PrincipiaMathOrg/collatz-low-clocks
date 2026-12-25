set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2745.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2745, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2745 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2745.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2745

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










/-- Cell 0 at j = 2745: u = 0 + 2745*2 = 5490, B = 3162322, arrivals 101/201. -/
theorem cell0_arrivals :
    iter 101 3162322 = 1 ∧ iter 201 28460897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3162322 ↔ P 28460897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 200, value 2. -/
theorem cell0_meet : iter 200 3162322 = iter 200 28460897 := by
  decide +kernel
/-- Cell 1 at j = 2745: u = 1 + 2745*4 = 10981, B = 6325138, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 6325138 = 1 ∧ iter 118 56926241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6325138 ↔ P 56926241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 56351. -/
theorem cell1_meet : iter 29 6325138 = iter 29 56926241 := by
  decide +kernel
/-- Cell 2 at j = 2745: u = 7 + 2745*8 = 21967, B = 12653074, arrivals 73/176. -/
theorem cell2_arrivals :
    iter 73 12653074 = 1 ∧ iter 176 113877665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12653074 ↔ P 113877665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12653074 ≠ iter k 113877665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2745: u = 11 + 2745*16 = 43931, B = 25304338, arrivals 142/77. -/
theorem cell3_arrivals :
    iter 142 25304338 = 1 ∧ iter 77 227739041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25304338 ↔ P 227739041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25304338 ≠ iter k 227739041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2745: u = 19 + 2745*32 = 87859, B = 50606866, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 50606866 = 1 ∧ iter 121 455461793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50606866 ↔ P 455461793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 79, value 1019. -/
theorem cell4_meet : iter 79 50606866 = iter 79 455461793 := by
  decide +kernel
/-- Cell 5 at j = 2745: u = 3 + 2745*64 = 175683, B = 101193490, arrivals 198/79. -/
theorem cell5_arrivals :
    iter 198 101193490 = 1 ∧ iter 79 910741409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101193490 ↔ P 910741409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101193490 ≠ iter k 910741409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2745: u = 99 + 2745*128 = 351459, B = 202440466, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 202440466 = 1 ∧ iter 80 1821964193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202440466 ↔ P 1821964193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 22800269. -/
theorem cell6_meet : iter 19 202440466 = iter 19 1821964193 := by
  decide +kernel
/-- Cell 7 at j = 2745: u = 35 + 2745*256 = 702755, B = 404786962, arrivals 208/208. -/
theorem cell7_arrivals :
    iter 208 404786962 = 1 ∧ iter 208 3643082657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404786962 ↔ P 3643082657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 60786605. -/
theorem cell7_meet : iter 17 404786962 = iter 17 3643082657 := by
  decide +kernel
/-- Cell 8 at j = 2745: u = 419 + 2745*512 = 1405859, B = 809774866, arrivals 182/209. -/
theorem cell8_arrivals :
    iter 182 809774866 = 1 ∧ iter 209 7287973793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809774866 ↔ P 7287973793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 809774866 ≠ iter k 7287973793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2745: u = 675 + 2745*1024 = 2811555, B = 1619455762, arrivals 183/126. -/
theorem cell9_arrivals :
    iter 183 1619455762 = 1 ∧ iter 126 14575101857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1619455762 ↔ P 14575101857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1619455762 ≠ iter k 14575101857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2745: u = 163 + 2745*2048 = 5621923, B = 3238227730, arrivals 84/95. -/
theorem cell10_arrivals :
    iter 84 3238227730 = 1 ∧ iter 95 29144049569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3238227730 ↔ P 29144049569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3238227730 ≠ iter k 29144049569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2745: u = 1187 + 2745*4096 = 11244707, B = 6476951314, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 6476951314 = 1 ∧ iter 128 58292561825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6476951314 ↔ P 58292561825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 1542224. -/
theorem cell11_meet : iter 58 6476951314 = iter 58 58292561825 := by
  decide +kernel
/-- Cell 12 at j = 2745: u = 7331 + 2745*8192 = 22494371, B = 12956757778, arrivals 97/83. -/
theorem cell12_arrivals :
    iter 97 12956757778 = 1 ∧ iter 83 116610820001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12956757778 ↔ P 116610820001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 96, value 2. -/
theorem cell12_meet : iter 96 12956757778 = iter 96 116610820001 := by
  decide +kernel
/-- Cell 13 at j = 2745: u = 3235 + 2745*16384 = 44977315, B = 25906933522, arrivals 214/130. -/
theorem cell13_arrivals :
    iter 214 25906933522 = 1 ∧ iter 130 233162401697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25906933522 ↔ P 233162401697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 25906933522 = iter 213 233162401697 := by
  decide +kernel
/-- Cell 14 at j = 2745: u = 11427 + 2745*32768 = 89959587, B = 51816722194, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 51816722194 = 1 ∧ iter 153 466350499745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51816722194 ↔ P 466350499745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 100, value 7130819. -/
theorem cell14_meet : iter 100 51816722194 = iter 100 466350499745 := by
  decide +kernel
/-- Cell 16 at j = 2745: u = 27811 + 2745*131072 = 359820451, B = 207256579858, arrivals 125/255. -/
theorem cell16_arrivals :
    iter 125 207256579858 = 1 ∧ iter 255 1865309218721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207256579858 ↔ P 1865309218721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 254, value 2. -/
theorem cell16_meet : iter 254 207256579858 = iter 254 1865309218721 := by
  decide +kernel
/-- Cell 17 at j = 2745: u = 224419 + 2745*262144 = 719809699, B = 414610386706, arrivals 191/210. -/
theorem cell17_arrivals :
    iter 191 414610386706 = 1 ∧ iter 210 3731493480353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414610386706 ↔ P 3731493480353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 414610386706 ≠ iter k 3731493480353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2745: u = 93347 + 2745*524288 = 1439263907, B = 829016010514, arrivals 219/154. -/
theorem cell18_arrivals :
    iter 219 829016010514 = 1 ∧ iter 154 7461144094625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829016010514 ↔ P 7461144094625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 829016010514 ≠ iter k 7461144094625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2745: u = 409824419 + 2745*452984832 = 1243853188259, B = 716459436437266, arrivals 289/289. -/
theorem cell28_arrivals :
    iter 289 716459436437266 = 1 ∧ iter 289 6448134927935393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716459436437266 ↔ P 6448134927935393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 79876572140. -/
theorem cell28_meet : iter 48 716459436437266 = iter 48 6448134927935393 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2745: [2, 3, 5, 8, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12653074 ≠ iter k 113877665 ∧
    iter k 25304338 ≠ iter k 227739041 ∧
    iter k 101193490 ≠ iter k 910741409 ∧
    iter k 809774866 ≠ iter k 7287973793 ∧
    iter k 1619455762 ≠ iter k 14575101857 ∧
    iter k 3238227730 ≠ iter k 29144049569 ∧
    iter k 414610386706 ≠ iter k 3731493480353 ∧
    iter k 829016010514 ≠ iter k 7461144094625 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2745
