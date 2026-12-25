set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1102.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1102, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1102 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1102.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1102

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










/-- Cell 0 at j = 1102: u = 0 + 1102*2 = 2204, B = 1269586, arrivals 141/87. -/
theorem cell0_arrivals :
    iter 141 1269586 = 1 ∧ iter 87 11426273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1269586 ↔ P 11426273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 1269586 = iter 140 11426273 := by
  decide +kernel
/-- Cell 1 at j = 1102: u = 1 + 1102*4 = 4409, B = 2539666, arrivals 88/58. -/
theorem cell1_arrivals :
    iter 88 2539666 = 1 ∧ iter 58 22856993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2539666 ↔ P 22856993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 2539666 = iter 87 22856993 := by
  decide +kernel
/-- Cell 2 at j = 1102: u = 7 + 1102*8 = 8823, B = 5082130, arrivals 97/181. -/
theorem cell2_arrivals :
    iter 97 5082130 = 1 ∧ iter 181 45739169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5082130 ↔ P 45739169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 5082130 = iter 180 45739169 := by
  decide +kernel
/-- Cell 3 at j = 1102: u = 11 + 1102*16 = 17643, B = 10162450, arrivals 106/163. -/
theorem cell3_arrivals :
    iter 106 10162450 = 1 ∧ iter 163 91462049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10162450 ↔ P 91462049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10162450 ≠ iter k 91462049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1102: u = 19 + 1102*32 = 35283, B = 20323090, arrivals 107/137. -/
theorem cell4_arrivals :
    iter 107 20323090 = 1 ∧ iter 137 182907809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20323090 ↔ P 182907809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 20323090 = iter 136 182907809 := by
  decide +kernel
/-- Cell 5 at j = 1102: u = 3 + 1102*64 = 70531, B = 40625938, arrivals 203/100. -/
theorem cell5_arrivals :
    iter 203 40625938 = 1 ∧ iter 100 365633441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40625938 ↔ P 365633441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 40625938 ≠ iter k 365633441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1102: u = 99 + 1102*128 = 141155, B = 81305362, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 81305362 = 1 ∧ iter 128 731748257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81305362 ↔ P 731748257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 63, value 5447. -/
theorem cell6_meet : iter 63 81305362 = iter 63 731748257 := by
  decide +kernel
/-- Cell 7 at j = 1102: u = 35 + 1102*256 = 282147, B = 162516754, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 162516754 = 1 ∧ iter 102 1462650785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162516754 ↔ P 1462650785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 2287973. -/
theorem cell7_meet : iter 22 162516754 = iter 22 1462650785 := by
  decide +kernel
/-- Cell 8 at j = 1102: u = 419 + 1102*512 = 564643, B = 325234450, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 325234450 = 1 ∧ iter 111 2927110049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325234450 ↔ P 2927110049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 36630191. -/
theorem cell8_meet : iter 19 325234450 = iter 19 2927110049 := by
  decide +kernel
/-- Cell 9 at j = 1102: u = 675 + 1102*1024 = 1129123, B = 650374930, arrivals 188/112. -/
theorem cell9_arrivals :
    iter 188 650374930 = 1 ∧ iter 112 5853374369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650374930 ↔ P 5853374369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 650374930 = iter 187 5853374369 := by
  decide +kernel
/-- Cell 10 at j = 1102: u = 163 + 1102*2048 = 2257059, B = 1300066066, arrivals 81/208. -/
theorem cell10_arrivals :
    iter 81 1300066066 = 1 ∧ iter 208 11700594593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1300066066 ↔ P 11700594593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1300066066 ≠ iter k 11700594593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1102: u = 1187 + 1102*4096 = 4514979, B = 2600627986, arrivals 114/82. -/
theorem cell11_arrivals :
    iter 114 2600627986 = 1 ∧ iter 82 23405651873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2600627986 ↔ P 23405651873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 113, value 2. -/
theorem cell11_meet : iter 113 2600627986 = iter 113 23405651873 := by
  decide +kernel
/-- Cell 12 at j = 1102: u = 7331 + 1102*8192 = 9034915, B = 5204111122, arrivals 107/164. -/
theorem cell12_arrivals :
    iter 107 5204111122 = 1 ∧ iter 164 46837000097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5204111122 ↔ P 46837000097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5204111122 ≠ iter k 46837000097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1102: u = 3235 + 1102*16384 = 18058403, B = 10401640210, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 10401640210 = 1 ∧ iter 154 93614761889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10401640210 ↔ P 93614761889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 24739355. -/
theorem cell13_meet : iter 42 10401640210 = iter 42 93614761889 := by
  decide +kernel
/-- Cell 14 at j = 1102: u = 11427 + 1102*32768 = 36121763, B = 20806135570, arrivals 193/174. -/
theorem cell14_arrivals :
    iter 193 20806135570 = 1 ∧ iter 174 187255220129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20806135570 ↔ P 187255220129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20806135570 ≠ iter k 187255220129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1102: u = 27811 + 1102*131072 = 144469155, B = 83214233362, arrivals 214/187. -/
theorem cell16_arrivals :
    iter 214 83214233362 = 1 ∧ iter 187 748928100257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83214233362 ↔ P 748928100257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 83214233362 ≠ iter k 748928100257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1102: u = 224419 + 1102*262144 = 289107107, B = 166525693714, arrivals 112/185. -/
theorem cell17_arrivals :
    iter 112 166525693714 = 1 ∧ iter 185 1498731243425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166525693714 ↔ P 1498731243425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 166525693714 ≠ iter k 1498731243425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1102: u = 93347 + 1102*524288 = 577858723, B = 332846624530, arrivals 89/262. -/
theorem cell18_arrivals :
    iter 89 332846624530 = 1 ∧ iter 262 2995619620769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332846624530 ↔ P 2995619620769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 332846624530 ≠ iter k 2995619620769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1102: u = 409824419 + 1102*452984832 = 499599109283, B = 287769086947090, arrivals 191/370. -/
theorem cell28_arrivals :
    iter 191 287769086947090 = 1 ∧ iter 370 2589921782523809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287769086947090 ↔ P 2589921782523809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 287769086947090 ≠ iter k 2589921782523809 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1102: [3, 5, 10, 12, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10162450 ≠ iter k 91462049 ∧
    iter k 40625938 ≠ iter k 365633441 ∧
    iter k 1300066066 ≠ iter k 11700594593 ∧
    iter k 5204111122 ≠ iter k 46837000097 ∧
    iter k 20806135570 ≠ iter k 187255220129 ∧
    iter k 83214233362 ≠ iter k 748928100257 ∧
    iter k 166525693714 ≠ iter k 1498731243425 ∧
    iter k 332846624530 ≠ iter k 2995619620769 ∧
    iter k 287769086947090 ≠ iter k 2589921782523809 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1102
