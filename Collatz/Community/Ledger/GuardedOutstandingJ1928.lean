set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1928.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1928, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1928 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1928.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1928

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










/-- Cell 0 at j = 1928: u = 0 + 1928*2 = 3856, B = 2221138, arrivals 126/80. -/
theorem cell0_arrivals :
    iter 126 2221138 = 1 ∧ iter 80 19990241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2221138 ↔ P 19990241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2221138 = iter 125 19990241 := by
  decide +kernel
/-- Cell 1 at j = 1928: u = 1 + 1928*4 = 7713, B = 4442770, arrivals 111/119. -/
theorem cell1_arrivals :
    iter 111 4442770 = 1 ∧ iter 119 39984929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4442770 ↔ P 39984929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4442770 = iter 118 39984929 := by
  decide +kernel
/-- Cell 2 at j = 1928: u = 7 + 1928*8 = 15431, B = 8888338, arrivals 185/128. -/
theorem cell2_arrivals :
    iter 185 8888338 = 1 ∧ iter 128 79995041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8888338 ↔ P 79995041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8888338 ≠ iter k 79995041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1928: u = 11 + 1928*16 = 30859, B = 17774866, arrivals 129/86. -/
theorem cell3_arrivals :
    iter 129 17774866 = 1 ∧ iter 86 159973793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17774866 ↔ P 159973793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17774866 ≠ iter k 159973793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1928: u = 19 + 1928*32 = 61715, B = 35547922, arrivals 225/130. -/
theorem cell4_arrivals :
    iter 225 35547922 = 1 ∧ iter 130 319931297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35547922 ↔ P 319931297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35547922 ≠ iter k 319931297 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1928: u = 3 + 1928*64 = 123395, B = 71075602, arrivals 58/131. -/
theorem cell5_arrivals :
    iter 58 71075602 = 1 ∧ iter 131 639680417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71075602 ↔ P 639680417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71075602 ≠ iter k 639680417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1928: u = 99 + 1928*128 = 246883, B = 142204690, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 142204690 = 1 ∧ iter 86 1279842209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142204690 ↔ P 1279842209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 6006035. -/
theorem cell6_meet : iter 22 142204690 = iter 22 1279842209 := by
  decide +kernel
/-- Cell 7 at j = 1928: u = 35 + 1928*256 = 493603, B = 284315410, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 284315410 = 1 ∧ iter 155 2558838689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284315410 ↔ P 2558838689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28463645. -/
theorem cell7_meet : iter 16 284315410 = iter 16 2558838689 := by
  decide +kernel
/-- Cell 8 at j = 1928: u = 419 + 1928*512 = 987555, B = 568831762, arrivals 191/191. -/
theorem cell8_arrivals :
    iter 191 568831762 = 1 ∧ iter 191 5119485857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568831762 ↔ P 5119485857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 42710555. -/
theorem cell8_meet : iter 18 568831762 = iter 18 5119485857 := by
  decide +kernel
/-- Cell 9 at j = 1928: u = 675 + 1928*1024 = 1974947, B = 1137569554, arrivals 92/92. -/
theorem cell9_arrivals :
    iter 92 1137569554 = 1 ∧ iter 92 10238125985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137569554 ↔ P 10238125985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 24022703. -/
theorem cell9_meet : iter 23 1137569554 = iter 23 10238125985 := by
  decide +kernel
/-- Cell 10 at j = 1928: u = 163 + 1928*2048 = 3948707, B = 2274455314, arrivals 93/158. -/
theorem cell10_arrivals :
    iter 93 2274455314 = 1 ∧ iter 158 20470097825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2274455314 ↔ P 20470097825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2274455314 ≠ iter k 20470097825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1928: u = 1187 + 1928*4096 = 7898275, B = 4549406482, arrivals 121/129. -/
theorem cell11_arrivals :
    iter 121 4549406482 = 1 ∧ iter 129 40944658337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4549406482 ↔ P 40944658337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 128, value 2. -/
theorem cell11_meet : iter 128 4549406482 = iter 128 40944658337 := by
  decide +kernel
/-- Cell 12 at j = 1928: u = 7331 + 1928*8192 = 15801507, B = 9101668114, arrivals 195/176. -/
theorem cell12_arrivals :
    iter 195 9101668114 = 1 ∧ iter 176 81915013025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9101668114 ↔ P 81915013025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9101668114 ≠ iter k 81915013025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1928: u = 3235 + 1928*16384 = 31591587, B = 18196754194, arrivals 142/139. -/
theorem cell13_arrivals :
    iter 142 18196754194 = 1 ∧ iter 139 163770787745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18196754194 ↔ P 163770787745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18196754194 ≠ iter k 163770787745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1928: u = 11427 + 1928*32768 = 63188131, B = 36396363538, arrivals 140/140. -/
theorem cell14_arrivals :
    iter 140 36396363538 = 1 ∧ iter 140 327567271841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36396363538 ↔ P 327567271841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 243190694. -/
theorem cell14_meet : iter 31 36396363538 = iter 31 327567271841 := by
  decide +kernel
/-- Cell 16 at j = 1928: u = 27811 + 1928*131072 = 252734627, B = 145575145234, arrivals 110/226. -/
theorem cell16_arrivals :
    iter 110 145575145234 = 1 ∧ iter 226 1310176307105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145575145234 ↔ P 1310176307105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 225, value 2. -/
theorem cell16_meet : iter 225 145575145234 = iter 225 1310176307105 := by
  decide +kernel
/-- Cell 17 at j = 1928: u = 224419 + 1928*262144 = 505638051, B = 291247517458, arrivals 97/127. -/
theorem cell17_arrivals :
    iter 97 291247517458 = 1 ∧ iter 127 2621227657121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291247517458 ↔ P 2621227657121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 126, value 2. -/
theorem cell17_meet : iter 126 291247517458 = iter 126 2621227657121 := by
  decide +kernel
/-- Cell 18 at j = 1928: u = 93347 + 1928*524288 = 1010920611, B = 582290272018, arrivals 144/166. -/
theorem cell18_arrivals :
    iter 144 582290272018 = 1 ∧ iter 166 5240612448161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582290272018 ↔ P 5240612448161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 2. -/
theorem cell18_meet : iter 165 582290272018 = iter 165 5240612448161 := by
  decide +kernel
/-- Cell 28 at j = 1928: u = 409824419 + 1928*452984832 = 873764580515, B = 503288398376722, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 503288398376722 = 1 ∧ iter 225 4529595585390497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503288398376722 ↔ P 4529595585390497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 49876068053. -/
theorem cell28_meet : iter 45 503288398376722 = iter 45 4529595585390497 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1928: [2, 3, 4, 5, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8888338 ≠ iter k 79995041 ∧
    iter k 17774866 ≠ iter k 159973793 ∧
    iter k 35547922 ≠ iter k 319931297 ∧
    iter k 71075602 ≠ iter k 639680417 ∧
    iter k 2274455314 ≠ iter k 20470097825 ∧
    iter k 9101668114 ≠ iter k 81915013025 ∧
    iter k 18196754194 ≠ iter k 163770787745 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1928
