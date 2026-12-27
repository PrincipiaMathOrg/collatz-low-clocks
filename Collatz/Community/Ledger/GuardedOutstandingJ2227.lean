set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2227.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2227, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2227 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2227.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2227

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










/-- Cell 0 at j = 2227: u = 0 + 2227*2 = 4454, B = 2565586, arrivals 153/142. -/
theorem cell0_arrivals :
    iter 153 2565586 = 1 ∧ iter 142 23090273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2565586 ↔ P 23090273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2565586 ≠ iter k 23090273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2227: u = 1 + 2227*4 = 8909, B = 5131666, arrivals 143/143. -/
theorem cell1_arrivals :
    iter 143 5131666 = 1 ∧ iter 143 46184993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5131666 ↔ P 46184993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 47. -/
theorem cell1_meet : iter 77 5131666 = iter 77 46184993 := by
  decide +kernel
/-- Cell 2 at j = 2227: u = 7 + 2227*8 = 17823, B = 10266130, arrivals 90/117. -/
theorem cell2_arrivals :
    iter 90 10266130 = 1 ∧ iter 117 92395169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10266130 ↔ P 92395169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10266130 ≠ iter k 92395169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2227: u = 11 + 2227*16 = 35643, B = 20530450, arrivals 145/156. -/
theorem cell3_arrivals :
    iter 145 20530450 = 1 ∧ iter 156 184774049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20530450 ↔ P 184774049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20530450 ≠ iter k 184774049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2227: u = 19 + 2227*32 = 71283, B = 41059090, arrivals 157/108. -/
theorem cell4_arrivals :
    iter 157 41059090 = 1 ∧ iter 108 369531809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41059090 ↔ P 369531809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41059090 ≠ iter k 369531809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2227: u = 3 + 2227*64 = 142531, B = 82097938, arrivals 93/147. -/
theorem cell5_arrivals :
    iter 93 82097938 = 1 ∧ iter 147 738881441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82097938 ↔ P 738881441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 82097938 = iter 146 738881441 := by
  decide +kernel
/-- Cell 6 at j = 2227: u = 99 + 2227*128 = 285155, B = 164249362, arrivals 110/64. -/
theorem cell6_arrivals :
    iter 110 164249362 = 1 ∧ iter 64 1478244257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164249362 ↔ P 1478244257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 2. -/
theorem cell6_meet : iter 109 164249362 = iter 109 1478244257 := by
  decide +kernel
/-- Cell 7 at j = 2227: u = 35 + 2227*256 = 570147, B = 328404754, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 328404754 = 1 ∧ iter 130 2955642785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328404754 ↔ P 2955642785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 110961758. -/
theorem cell7_meet : iter 19 328404754 = iter 19 2955642785 := by
  decide +kernel
/-- Cell 8 at j = 2227: u = 419 + 2227*512 = 1140643, B = 657010450, arrivals 123/161. -/
theorem cell8_arrivals :
    iter 123 657010450 = 1 ∧ iter 161 5913094049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657010450 ↔ P 5913094049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 657010450 = iter 160 5913094049 := by
  decide +kernel
/-- Cell 9 at j = 2227: u = 675 + 2227*1024 = 2281123, B = 1313926930, arrivals 113/132. -/
theorem cell9_arrivals :
    iter 113 1313926930 = 1 ∧ iter 132 11825342369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1313926930 ↔ P 11825342369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1313926930 ≠ iter k 11825342369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2227: u = 163 + 2227*2048 = 4561059, B = 2627170066, arrivals 152/133. -/
theorem cell10_arrivals :
    iter 152 2627170066 = 1 ∧ iter 133 23644530593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2627170066 ↔ P 23644530593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2627170066 ≠ iter k 23644530593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2227: u = 1187 + 2227*4096 = 9122979, B = 5254835986, arrivals 96/237. -/
theorem cell11_arrivals :
    iter 96 5254835986 = 1 ∧ iter 237 47293523873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5254835986 ↔ P 47293523873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5254835986 ≠ iter k 47293523873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2227: u = 7331 + 2227*8192 = 18250915, B = 10512527122, arrivals 100/146. -/
theorem cell12_arrivals :
    iter 100 10512527122 = 1 ∧ iter 146 94612744097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10512527122 ↔ P 94612744097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 10512527122 = iter 145 94612744097 := by
  decide +kernel
/-- Cell 13 at j = 2227: u = 3235 + 2227*16384 = 36490403, B = 21018472210, arrivals 136/182. -/
theorem cell13_arrivals :
    iter 136 21018472210 = 1 ∧ iter 182 189166249889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21018472210 ↔ P 189166249889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 21018472210 = iter 181 189166249889 := by
  decide +kernel
/-- Cell 14 at j = 2227: u = 11427 + 2227*32768 = 72985763, B = 42039799570, arrivals 156/259. -/
theorem cell14_arrivals :
    iter 156 42039799570 = 1 ∧ iter 259 378358196129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42039799570 ↔ P 378358196129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42039799570 ≠ iter k 378358196129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2227: u = 27811 + 2227*131072 = 291925155, B = 168148889362, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 168148889362 = 1 ∧ iter 139 1513340004257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168148889362 ↔ P 1513340004257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 3791898785. -/
theorem cell16_meet : iter 34 168148889362 = iter 34 1513340004257 := by
  decide +kernel
/-- Cell 17 at j = 2227: u = 224419 + 2227*262144 = 584019107, B = 336395005714, arrivals 105/154. -/
theorem cell17_arrivals :
    iter 105 336395005714 = 1 ∧ iter 154 3027555051425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336395005714 ↔ P 3027555051425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 336395005714 ≠ iter k 3027555051425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2227: u = 93347 + 2227*524288 = 1167682723, B = 672585248530, arrivals 160/141. -/
theorem cell18_arrivals :
    iter 160 672585248530 = 1 ∧ iter 141 6053267236769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672585248530 ↔ P 6053267236769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 672585248530 ≠ iter k 6053267236769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2227: u = 409824419 + 2227*452984832 = 1009207045283, B = 581303258083090, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 581303258083090 = 1 ∧ iter 192 5231729322747809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581303258083090 ↔ P 5231729322747809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 99, value 658409249. -/
theorem cell28_meet : iter 99 581303258083090 = iter 99 5231729322747809 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2227: [0, 2, 3, 4, 9, 10, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2565586 ≠ iter k 23090273 ∧
    iter k 10266130 ≠ iter k 92395169 ∧
    iter k 20530450 ≠ iter k 184774049 ∧
    iter k 41059090 ≠ iter k 369531809 ∧
    iter k 1313926930 ≠ iter k 11825342369 ∧
    iter k 2627170066 ≠ iter k 23644530593 ∧
    iter k 5254835986 ≠ iter k 47293523873 ∧
    iter k 42039799570 ≠ iter k 378358196129 ∧
    iter k 336395005714 ≠ iter k 3027555051425 ∧
    iter k 672585248530 ≠ iter k 6053267236769 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2227
