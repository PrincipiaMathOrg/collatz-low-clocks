set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1182.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1182, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1182 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1182.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1182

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










/-- Cell 0 at j = 1182: u = 0 + 1182*2 = 2364, B = 1361746, arrivals 111/84. -/
theorem cell0_arrivals :
    iter 111 1361746 = 1 ∧ iter 84 12255713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1361746 ↔ P 12255713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1361746 ≠ iter k 12255713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1182: u = 1 + 1182*4 = 4729, B = 2723986, arrivals 50/112. -/
theorem cell1_arrivals :
    iter 50 2723986 = 1 ∧ iter 112 24515873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2723986 ↔ P 24515873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2723986 = iter 111 24515873 := by
  decide +kernel
/-- Cell 2 at j = 1182: u = 7 + 1182*8 = 9463, B = 5450770, arrivals 132/78. -/
theorem cell2_arrivals :
    iter 132 5450770 = 1 ∧ iter 78 49056929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5450770 ↔ P 49056929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 5450770 = iter 131 49056929 := by
  decide +kernel
/-- Cell 3 at j = 1182: u = 11 + 1182*16 = 18923, B = 10899730, arrivals 190/190. -/
theorem cell3_arrivals :
    iter 190 10899730 = 1 ∧ iter 190 98097569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10899730 ↔ P 98097569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 11798318. -/
theorem cell3_meet : iter 30 10899730 = iter 30 98097569 := by
  decide +kernel
/-- Cell 4 at j = 1182: u = 19 + 1182*32 = 37843, B = 21797650, arrivals 134/153. -/
theorem cell4_arrivals :
    iter 134 21797650 = 1 ∧ iter 153 196178849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21797650 ↔ P 196178849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21797650 ≠ iter k 196178849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1182: u = 3 + 1182*64 = 75651, B = 43575058, arrivals 127/54. -/
theorem cell5_arrivals :
    iter 127 43575058 = 1 ∧ iter 54 392175521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43575058 ↔ P 392175521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 43575058 ≠ iter k 392175521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1182: u = 99 + 1182*128 = 151395, B = 87203602, arrivals 193/128. -/
theorem cell6_arrivals :
    iter 193 87203602 = 1 ∧ iter 128 784832417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87203602 ↔ P 784832417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 87203602 ≠ iter k 784832417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1182: u = 35 + 1182*256 = 302627, B = 174313234, arrivals 148/80. -/
theorem cell7_arrivals :
    iter 148 174313234 = 1 ∧ iter 80 1568819105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174313234 ↔ P 1568819105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 174313234 = iter 147 1568819105 := by
  decide +kernel
/-- Cell 8 at j = 1182: u = 419 + 1182*512 = 605603, B = 348827410, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 348827410 = 1 ∧ iter 133 3139446689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348827410 ↔ P 3139446689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 39287396. -/
theorem cell8_meet : iter 19 348827410 = iter 19 3139446689 := by
  decide +kernel
/-- Cell 9 at j = 1182: u = 675 + 1182*1024 = 1211043, B = 697560850, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 697560850 = 1 ∧ iter 158 6278047649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697560850 ↔ P 6278047649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 983162. -/
theorem cell9_meet : iter 38 697560850 = iter 38 6278047649 := by
  decide +kernel
/-- Cell 10 at j = 1182: u = 163 + 1182*2048 = 2420899, B = 1394437906, arrivals 132/281. -/
theorem cell10_arrivals :
    iter 132 1394437906 = 1 ∧ iter 281 12549941153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1394437906 ↔ P 12549941153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1394437906 ≠ iter k 12549941153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1182: u = 1187 + 1182*4096 = 4842659, B = 2789371666, arrivals 87/122. -/
theorem cell11_arrivals :
    iter 87 2789371666 = 1 ∧ iter 122 25104344993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2789371666 ↔ P 25104344993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2789371666 ≠ iter k 25104344993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1182: u = 7331 + 1182*8192 = 9690275, B = 5581598482, arrivals 153/115. -/
theorem cell12_arrivals :
    iter 153 5581598482 = 1 ∧ iter 115 50234386337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5581598482 ↔ P 50234386337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 5581598482 = iter 152 50234386337 := by
  decide +kernel
/-- Cell 13 at j = 1182: u = 3235 + 1182*16384 = 19369123, B = 11156614930, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 11156614930 = 1 ∧ iter 162 100409534369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11156614930 ↔ P 100409534369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 100750052. -/
theorem cell13_meet : iter 48 11156614930 = iter 48 100409534369 := by
  decide +kernel
/-- Cell 14 at j = 1182: u = 11427 + 1182*32768 = 38743203, B = 22316085010, arrivals 125/155. -/
theorem cell14_arrivals :
    iter 125 22316085010 = 1 ∧ iter 155 200844765089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22316085010 ↔ P 200844765089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 22316085010 = iter 154 200844765089 := by
  decide +kernel
/-- Cell 16 at j = 1182: u = 27811 + 1182*131072 = 154954915, B = 89254031122, arrivals 230/230. -/
theorem cell16_arrivals :
    iter 230 89254031122 = 1 ∧ iter 230 803286280097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89254031122 ↔ P 803286280097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 5977190. -/
theorem cell16_meet : iter 63 89254031122 = iter 63 803286280097 := by
  decide +kernel
/-- Cell 17 at j = 1182: u = 224419 + 1182*262144 = 310078627, B = 178605289234, arrivals 166/231. -/
theorem cell17_arrivals :
    iter 166 178605289234 = 1 ∧ iter 231 1607447603105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178605289234 ↔ P 1607447603105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 178605289234 ≠ iter k 1607447603105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1182: u = 93347 + 1182*524288 = 619801763, B = 357005815570, arrivals 178/186. -/
theorem cell18_arrivals :
    iter 178 357005815570 = 1 ∧ iter 186 3213052340129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357005815570 ↔ P 3213052340129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 357005815570 = iter 185 3213052340129 := by
  decide +kernel
/-- Cell 28 at j = 1182: u = 409824419 + 1182*452984832 = 535837895843, B = 308642628005650, arrivals 153/153. -/
theorem cell28_arrivals :
    iter 153 308642628005650 = 1 ∧ iter 153 2777783652050849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308642628005650 ↔ P 2777783652050849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 9311672621. -/
theorem cell28_meet : iter 80 308642628005650 = iter 80 2777783652050849 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1182: [0, 4, 5, 6, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1361746 ≠ iter k 12255713 ∧
    iter k 21797650 ≠ iter k 196178849 ∧
    iter k 43575058 ≠ iter k 392175521 ∧
    iter k 87203602 ≠ iter k 784832417 ∧
    iter k 1394437906 ≠ iter k 12549941153 ∧
    iter k 2789371666 ≠ iter k 25104344993 ∧
    iter k 178605289234 ≠ iter k 1607447603105 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1182
