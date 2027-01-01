set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3211.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3211, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3211 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3211.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3211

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










/-- Cell 0 at j = 3211: u = 0 + 3211*2 = 6422, B = 3699154, arrivals 133/236. -/
theorem cell0_arrivals :
    iter 133 3699154 = 1 ∧ iter 236 33292385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3699154 ↔ P 33292385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3699154 ≠ iter k 33292385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3211: u = 1 + 3211*4 = 12845, B = 7398802, arrivals 191/161. -/
theorem cell1_arrivals :
    iter 191 7398802 = 1 ∧ iter 161 66589217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7398802 ↔ P 66589217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 7398802 = iter 190 66589217 := by
  decide +kernel
/-- Cell 2 at j = 3211: u = 7 + 3211*8 = 25695, B = 14800402, arrivals 135/97. -/
theorem cell2_arrivals :
    iter 135 14800402 = 1 ∧ iter 97 133203617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14800402 ↔ P 133203617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14800402 = iter 134 133203617 := by
  decide +kernel
/-- Cell 3 at j = 3211: u = 11 + 3211*16 = 51387, B = 29598994, arrivals 79/163. -/
theorem cell3_arrivals :
    iter 79 29598994 = 1 ∧ iter 163 266390945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29598994 ↔ P 266390945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 29598994 = iter 162 266390945 := by
  decide +kernel
/-- Cell 4 at j = 3211: u = 19 + 3211*32 = 102771, B = 59196178, arrivals 202/197. -/
theorem cell4_arrivals :
    iter 202 59196178 = 1 ∧ iter 197 532765601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59196178 ↔ P 532765601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59196178 ≠ iter k 532765601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3211: u = 3 + 3211*64 = 205507, B = 118372114, arrivals 130/114. -/
theorem cell5_arrivals :
    iter 130 118372114 = 1 ∧ iter 114 1065349025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118372114 ↔ P 1065349025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 118372114 = iter 129 1065349025 := by
  decide +kernel
/-- Cell 6 at j = 3211: u = 99 + 3211*128 = 411107, B = 236797714, arrivals 242/104. -/
theorem cell6_arrivals :
    iter 242 236797714 = 1 ∧ iter 104 2131179425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236797714 ↔ P 2131179425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 241, value 2. -/
theorem cell6_meet : iter 241 236797714 = iter 241 2131179425 := by
  decide +kernel
/-- Cell 7 at j = 3211: u = 35 + 3211*256 = 822051, B = 473501458, arrivals 148/205. -/
theorem cell7_arrivals :
    iter 148 473501458 = 1 ∧ iter 205 4261513121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473501458 ↔ P 4261513121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 473501458 ≠ iter k 4261513121 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3211: u = 419 + 3211*512 = 1644451, B = 947203858, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 947203858 = 1 ∧ iter 149 8524834721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947203858 ↔ P 8524834721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 11251487. -/
theorem cell8_meet : iter 27 947203858 = iter 27 8524834721 := by
  decide +kernel
/-- Cell 9 at j = 3211: u = 675 + 3211*1024 = 3288739, B = 1894313746, arrivals 207/142. -/
theorem cell9_arrivals :
    iter 207 1894313746 = 1 ∧ iter 142 17048823713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1894313746 ↔ P 17048823713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1894313746 ≠ iter k 17048823713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3211: u = 163 + 3211*2048 = 6576291, B = 3787943698, arrivals 119/208. -/
theorem cell10_arrivals :
    iter 119 3787943698 = 1 ∧ iter 208 34091493281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3787943698 ↔ P 34091493281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3787943698 ≠ iter k 34091493281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3211: u = 1187 + 3211*4096 = 13153443, B = 7576383250, arrivals 171/109. -/
theorem cell11_arrivals :
    iter 171 7576383250 = 1 ∧ iter 109 68187449249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7576383250 ↔ P 68187449249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 7576383250 = iter 170 68187449249 := by
  decide +kernel
/-- Cell 12 at j = 3211: u = 7331 + 3211*8192 = 26311843, B = 15155621650, arrivals 107/172. -/
theorem cell12_arrivals :
    iter 107 15155621650 = 1 ∧ iter 172 136400594849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15155621650 ↔ P 136400594849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15155621650 ≠ iter k 136400594849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3211: u = 3235 + 3211*16384 = 52612259, B = 30304661266, arrivals 146/154. -/
theorem cell13_arrivals :
    iter 146 30304661266 = 1 ∧ iter 154 272741951393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30304661266 ↔ P 272741951393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30304661266 = iter 153 272741951393 := by
  decide +kernel
/-- Cell 14 at j = 3211: u = 11427 + 3211*32768 = 105229475, B = 60612177682, arrivals 212/109. -/
theorem cell14_arrivals :
    iter 212 60612177682 = 1 ∧ iter 109 545509599137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60612177682 ↔ P 545509599137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60612177682 ≠ iter k 545509599137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3211: u = 27811 + 3211*131072 = 420900003, B = 242438401810, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 242438401810 = 1 ∧ iter 214 2181945616289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242438401810 ↔ P 2181945616289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 450992. -/
theorem cell16_meet : iter 65 242438401810 = iter 65 2181945616289 := by
  decide +kernel
/-- Cell 17 at j = 3211: u = 224419 + 3211*262144 = 841968803, B = 484974030610, arrivals 234/242. -/
theorem cell17_arrivals :
    iter 234 484974030610 = 1 ∧ iter 242 4364766275489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484974030610 ↔ P 4364766275489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 484974030610 = iter 241 4364766275489 := by
  decide +kernel
/-- Cell 18 at j = 3211: u = 93347 + 3211*524288 = 1683582115, B = 969743298322, arrivals 254/254. -/
theorem cell18_arrivals :
    iter 254 969743298322 = 1 ∧ iter 254 8727689684897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969743298322 ↔ P 8727689684897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 109, value 781949. -/
theorem cell18_meet : iter 109 969743298322 = iter 109 8727689684897 := by
  decide +kernel
/-- Cell 28 at j = 3211: u = 409824419 + 3211*452984832 = 1454944119971, B = 838047813103378, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 838047813103378 = 1 ∧ iter 248 7542430317930401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838047813103378 ↔ P 7542430317930401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 106, value 16218129944. -/
theorem cell28_meet : iter 106 838047813103378 = iter 106 7542430317930401 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3211: [0, 4, 7, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3699154 ≠ iter k 33292385 ∧
    iter k 59196178 ≠ iter k 532765601 ∧
    iter k 473501458 ≠ iter k 4261513121 ∧
    iter k 1894313746 ≠ iter k 17048823713 ∧
    iter k 3787943698 ≠ iter k 34091493281 ∧
    iter k 15155621650 ≠ iter k 136400594849 ∧
    iter k 60612177682 ≠ iter k 545509599137 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3211
