set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1476.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1476, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1476 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1476.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1476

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










/-- Cell 0 at j = 1476: u = 0 + 1476*2 = 2952, B = 1700434, arrivals 62/86. -/
theorem cell0_arrivals :
    iter 62 1700434 = 1 ∧ iter 86 15303905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1700434 ↔ P 15303905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 2. -/
theorem cell0_meet : iter 85 1700434 = iter 85 15303905 := by
  decide +kernel
/-- Cell 1 at j = 1476: u = 1 + 1476*4 = 5905, B = 3401362, arrivals 87/201. -/
theorem cell1_arrivals :
    iter 87 3401362 = 1 ∧ iter 201 30612257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3401362 ↔ P 30612257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 200, value 2. -/
theorem cell1_meet : iter 200 3401362 = iter 200 30612257 := by
  decide +kernel
/-- Cell 2 at j = 1476: u = 7 + 1476*8 = 11815, B = 6805522, arrivals 145/145. -/
theorem cell2_arrivals :
    iter 145 6805522 = 1 ∧ iter 145 61249697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6805522 ↔ P 61249697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 24, value 646724. -/
theorem cell2_meet : iter 24 6805522 = iter 24 61249697 := by
  decide +kernel
/-- Cell 3 at j = 1476: u = 11 + 1476*16 = 23627, B = 13609234, arrivals 211/165. -/
theorem cell3_arrivals :
    iter 211 13609234 = 1 ∧ iter 165 122483105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13609234 ↔ P 122483105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 210, value 2. -/
theorem cell3_meet : iter 210 13609234 = iter 210 122483105 := by
  decide +kernel
/-- Cell 4 at j = 1476: u = 19 + 1476*32 = 47251, B = 27216658, arrivals 166/166. -/
theorem cell4_arrivals :
    iter 166 27216658 = 1 ∧ iter 166 244949921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27216658 ↔ P 244949921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 345242. -/
theorem cell4_meet : iter 38 27216658 = iter 38 244949921 := by
  decide +kernel
/-- Cell 5 at j = 1476: u = 3 + 1476*64 = 94467, B = 54413074, arrivals 186/159. -/
theorem cell5_arrivals :
    iter 186 54413074 = 1 ∧ iter 159 489717665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54413074 ↔ P 489717665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54413074 ≠ iter k 489717665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1476: u = 99 + 1476*128 = 189027, B = 108879634, arrivals 130/168. -/
theorem cell6_arrivals :
    iter 130 108879634 = 1 ∧ iter 168 979916705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108879634 ↔ P 979916705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 167, value 2. -/
theorem cell6_meet : iter 167 108879634 = iter 167 979916705 := by
  decide +kernel
/-- Cell 7 at j = 1476: u = 35 + 1476*256 = 377891, B = 217665298, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 217665298 = 1 ∧ iter 142 1958987681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217665298 ↔ P 1958987681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21791108. -/
theorem cell7_meet : iter 16 217665298 = iter 16 1958987681 := by
  decide +kernel
/-- Cell 8 at j = 1476: u = 419 + 1476*512 = 756131, B = 435531538, arrivals 86/124. -/
theorem cell8_arrivals :
    iter 86 435531538 = 1 ∧ iter 124 3919783841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435531538 ↔ P 3919783841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 123, value 2. -/
theorem cell8_meet : iter 123 435531538 = iter 123 3919783841 := by
  decide +kernel
/-- Cell 9 at j = 1476: u = 675 + 1476*1024 = 1512099, B = 870969106, arrivals 217/274. -/
theorem cell9_arrivals :
    iter 217 870969106 = 1 ∧ iter 274 7838721953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870969106 ↔ P 7838721953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 870969106 ≠ iter k 7838721953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1476: u = 163 + 1476*2048 = 3023011, B = 1741254418, arrivals 134/172. -/
theorem cell10_arrivals :
    iter 134 1741254418 = 1 ∧ iter 172 15671289761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1741254418 ↔ P 15671289761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1741254418 = iter 171 15671289761 := by
  decide +kernel
/-- Cell 11 at j = 1476: u = 1187 + 1476*4096 = 6046883, B = 3483004690, arrivals 173/211. -/
theorem cell11_arrivals :
    iter 173 3483004690 = 1 ∧ iter 211 31347042209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3483004690 ↔ P 31347042209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 210, value 2. -/
theorem cell11_meet : iter 210 3483004690 = iter 210 31347042209 := by
  decide +kernel
/-- Cell 12 at j = 1476: u = 7331 + 1476*8192 = 12098723, B = 6968864530, arrivals 155/174. -/
theorem cell12_arrivals :
    iter 155 6968864530 = 1 ∧ iter 174 62719780769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6968864530 ↔ P 62719780769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6968864530 ≠ iter k 62719780769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1476: u = 3235 + 1476*16384 = 24186019, B = 13931147026, arrivals 175/240. -/
theorem cell13_arrivals :
    iter 175 13931147026 = 1 ∧ iter 240 125380323233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13931147026 ↔ P 125380323233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13931147026 ≠ iter k 125380323233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1476: u = 11427 + 1476*32768 = 48376995, B = 27865149202, arrivals 176/176. -/
theorem cell14_arrivals :
    iter 176 27865149202 = 1 ∧ iter 176 250786342817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27865149202 ↔ P 250786342817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 829370. -/
theorem cell14_meet : iter 61 27865149202 = iter 61 250786342817 := by
  decide +kernel
/-- Cell 16 at j = 1476: u = 27811 + 1476*131072 = 193490083, B = 111450287890, arrivals 140/262. -/
theorem cell16_arrivals :
    iter 140 111450287890 = 1 ∧ iter 262 1003052591009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111450287890 ↔ P 1003052591009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 261, value 2. -/
theorem cell16_meet : iter 261 111450287890 = iter 261 1003052591009 := by
  decide +kernel
/-- Cell 17 at j = 1476: u = 224419 + 1476*262144 = 387148963, B = 222997802770, arrivals 263/217. -/
theorem cell17_arrivals :
    iter 263 222997802770 = 1 ∧ iter 217 2006980224929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222997802770 ↔ P 2006980224929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 262, value 2. -/
theorem cell17_meet : iter 262 222997802770 = iter 262 2006980224929 := by
  decide +kernel
/-- Cell 18 at j = 1476: u = 93347 + 1476*524288 = 773942435, B = 445790842642, arrivals 264/226. -/
theorem cell18_arrivals :
    iter 264 445790842642 = 1 ∧ iter 226 4012117583777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445790842642 ↔ P 4012117583777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 263, value 2. -/
theorem cell18_meet : iter 263 445790842642 = iter 263 4012117583777 := by
  decide +kernel
/-- Cell 28 at j = 1476: u = 409824419 + 1476*452984832 = 669015436451, B = 385352891395858, arrivals 250/193. -/
theorem cell28_arrivals :
    iter 250 385352891395858 = 1 ∧ iter 193 3468176022562721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385352891395858 ↔ P 3468176022562721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 385352891395858 ≠ iter k 3468176022562721 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1476: [5, 9, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 54413074 ≠ iter k 489717665 ∧
    iter k 870969106 ≠ iter k 7838721953 ∧
    iter k 6968864530 ≠ iter k 62719780769 ∧
    iter k 13931147026 ≠ iter k 125380323233 ∧
    iter k 385352891395858 ≠ iter k 3468176022562721 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1476
