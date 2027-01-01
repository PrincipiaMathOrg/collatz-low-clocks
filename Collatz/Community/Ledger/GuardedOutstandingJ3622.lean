set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3622.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3622, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3622 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3622.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3622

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










/-- Cell 0 at j = 3622: u = 0 + 3622*2 = 7244, B = 4172626, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4172626 = 1 ∧ iter 92 37553633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4172626 ↔ P 37553633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 59546. -/
theorem cell0_meet : iter 41 4172626 = iter 41 37553633 := by
  decide +kernel
/-- Cell 1 at j = 3622: u = 1 + 3622*4 = 14489, B = 8345746, arrivals 77/158. -/
theorem cell1_arrivals :
    iter 77 8345746 = 1 ∧ iter 158 75111713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8345746 ↔ P 75111713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8345746 ≠ iter k 75111713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3622: u = 7 + 3622*8 = 28983, B = 16694290, arrivals 132/140. -/
theorem cell2_arrivals :
    iter 132 16694290 = 1 ∧ iter 140 150248609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16694290 ↔ P 150248609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 16694290 = iter 139 150248609 := by
  decide +kernel
/-- Cell 3 at j = 3622: u = 11 + 3622*16 = 57963, B = 33386770, arrivals 141/76. -/
theorem cell3_arrivals :
    iter 141 33386770 = 1 ∧ iter 76 300480929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33386770 ↔ P 300480929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33386770 ≠ iter k 300480929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3622: u = 19 + 3622*32 = 115923, B = 66771730, arrivals 161/142. -/
theorem cell4_arrivals :
    iter 161 66771730 = 1 ∧ iter 142 600945569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66771730 ↔ P 600945569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66771730 ≠ iter k 600945569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3622: u = 3 + 3622*64 = 231811, B = 133523218, arrivals 124/81. -/
theorem cell5_arrivals :
    iter 124 133523218 = 1 ∧ iter 81 1201708961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133523218 ↔ P 1201708961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 133523218 ≠ iter k 1201708961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3622: u = 99 + 3622*128 = 463715, B = 267099922, arrivals 79/117. -/
theorem cell6_arrivals :
    iter 79 267099922 = 1 ∧ iter 117 2403899297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267099922 ↔ P 2403899297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 2. -/
theorem cell6_meet : iter 116 267099922 = iter 116 2403899297 := by
  decide +kernel
/-- Cell 7 at j = 3622: u = 35 + 3622*256 = 927267, B = 534105874, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 534105874 = 1 ∧ iter 99 4806952865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534105874 ↔ P 4806952865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 71, value 3773. -/
theorem cell7_meet : iter 71 534105874 = iter 71 4806952865 := by
  decide +kernel
/-- Cell 8 at j = 3622: u = 419 + 3622*512 = 1854883, B = 1068412690, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1068412690 = 1 ∧ iter 146 9615714209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068412690 ↔ P 9615714209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 57, value 508799. -/
theorem cell8_meet : iter 57 1068412690 = iter 57 9615714209 := by
  decide +kernel
/-- Cell 9 at j = 3622: u = 675 + 3622*1024 = 3709603, B = 2136731410, arrivals 166/147. -/
theorem cell9_arrivals :
    iter 166 2136731410 = 1 ∧ iter 147 19230582689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2136731410 ↔ P 19230582689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2136731410 ≠ iter k 19230582689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3622: u = 163 + 3622*2048 = 7418019, B = 4272779026, arrivals 102/186. -/
theorem cell10_arrivals :
    iter 102 4272779026 = 1 ∧ iter 186 38455011233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4272779026 ↔ P 38455011233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4272779026 = iter 185 38455011233 := by
  decide +kernel
/-- Cell 11 at j = 3622: u = 1187 + 3622*4096 = 14836899, B = 8546053906, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 8546053906 = 1 ∧ iter 168 76914485153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8546053906 ↔ P 76914485153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 103, value 5447. -/
theorem cell11_meet : iter 103 8546053906 = iter 103 76914485153 := by
  decide +kernel
/-- Cell 12 at j = 3622: u = 7331 + 3622*8192 = 29678755, B = 17094962962, arrivals 85/199. -/
theorem cell12_arrivals :
    iter 85 17094962962 = 1 ∧ iter 199 153854666657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17094962962 ↔ P 153854666657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 17094962962 = iter 198 153854666657 := by
  decide +kernel
/-- Cell 13 at j = 3622: u = 3235 + 3622*16384 = 59346083, B = 34183343890, arrivals 105/273. -/
theorem cell13_arrivals :
    iter 105 34183343890 = 1 ∧ iter 273 307650095009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34183343890 ↔ P 307650095009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 34183343890 = iter 272 307650095009 := by
  decide +kernel
/-- Cell 14 at j = 3622: u = 11427 + 3622*32768 = 118697123, B = 68369542930, arrivals 201/209. -/
theorem cell14_arrivals :
    iter 201 68369542930 = 1 ∧ iter 209 615325886369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68369542930 ↔ P 615325886369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 68369542930 = iter 208 615325886369 := by
  decide +kernel
/-- Cell 16 at j = 3622: u = 27811 + 3622*131072 = 474770595, B = 273467862802, arrivals 241/154. -/
theorem cell16_arrivals :
    iter 241 273467862802 = 1 ∧ iter 154 2461210765217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273467862802 ↔ P 2461210765217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 273467862802 ≠ iter k 2461210765217 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3622: u = 224419 + 3622*262144 = 949709987, B = 547032952594, arrivals 155/174. -/
theorem cell17_arrivals :
    iter 155 547032952594 = 1 ∧ iter 174 4923296573345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547032952594 ↔ P 4923296573345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 547032952594 ≠ iter k 4923296573345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3622: u = 93347 + 3622*524288 = 1899064483, B = 1093861142290, arrivals 110/140. -/
theorem cell18_arrivals :
    iter 110 1093861142290 = 1 ∧ iter 140 9844750280609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093861142290 ↔ P 9844750280609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 139, value 2. -/
theorem cell18_meet : iter 139 1093861142290 = iter 139 9844750280609 := by
  decide +kernel
/-- Cell 28 at j = 3622: u = 409824419 + 3622*452984832 = 1641120885923, B = 945285630291730, arrivals 229/248. -/
theorem cell28_arrivals :
    iter 229 945285630291730 = 1 ∧ iter 248 8507570672625569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945285630291730 ↔ P 8507570672625569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 945285630291730 ≠ iter k 8507570672625569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3622: [1, 3, 4, 5, 9, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8345746 ≠ iter k 75111713 ∧
    iter k 33386770 ≠ iter k 300480929 ∧
    iter k 66771730 ≠ iter k 600945569 ∧
    iter k 133523218 ≠ iter k 1201708961 ∧
    iter k 2136731410 ≠ iter k 19230582689 ∧
    iter k 273467862802 ≠ iter k 2461210765217 ∧
    iter k 547032952594 ≠ iter k 4923296573345 ∧
    iter k 945285630291730 ≠ iter k 8507570672625569 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3622
