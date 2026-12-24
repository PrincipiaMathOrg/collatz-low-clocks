set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2316.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2316, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2316 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2316.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2316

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










/-- Cell 0 at j = 2316: u = 0 + 2316*2 = 4632, B = 2668114, arrivals 234/134. -/
theorem cell0_arrivals :
    iter 234 2668114 = 1 ∧ iter 134 24013025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2668114 ↔ P 24013025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 233, value 2. -/
theorem cell0_meet : iter 233 2668114 = iter 233 24013025 := by
  decide +kernel
/-- Cell 1 at j = 2316: u = 1 + 2316*4 = 9265, B = 5336722, arrivals 70/197. -/
theorem cell1_arrivals :
    iter 70 5336722 = 1 ∧ iter 197 48030497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5336722 ↔ P 48030497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5336722 ≠ iter k 48030497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2316: u = 7 + 2316*8 = 18535, B = 10676242, arrivals 71/71. -/
theorem cell2_arrivals :
    iter 71 10676242 = 1 ∧ iter 71 96086177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10676242 ↔ P 96086177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 58, value 848. -/
theorem cell2_meet : iter 58 10676242 = iter 58 96086177 := by
  decide +kernel
/-- Cell 3 at j = 2316: u = 11 + 2316*16 = 37067, B = 21350674, arrivals 221/199. -/
theorem cell3_arrivals :
    iter 221 21350674 = 1 ∧ iter 199 192156065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21350674 ↔ P 192156065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 220, value 2. -/
theorem cell3_meet : iter 220 21350674 = iter 220 192156065 := by
  decide +kernel
/-- Cell 4 at j = 2316: u = 19 + 2316*32 = 74131, B = 42699538, arrivals 73/173. -/
theorem cell4_arrivals :
    iter 73 42699538 = 1 ∧ iter 173 384295841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42699538 ↔ P 384295841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 42699538 = iter 172 384295841 := by
  decide +kernel
/-- Cell 5 at j = 2316: u = 3 + 2316*64 = 148227, B = 85378834, arrivals 71/201. -/
theorem cell5_arrivals :
    iter 71 85378834 = 1 ∧ iter 201 768409505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85378834 ↔ P 768409505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 200, value 2. -/
theorem cell5_meet : iter 200 85378834 = iter 200 768409505 := by
  decide +kernel
/-- Cell 6 at j = 2316: u = 99 + 2316*128 = 296547, B = 170811154, arrivals 72/72. -/
theorem cell6_arrivals :
    iter 72 170811154 = 1 ∧ iter 72 1537300385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170811154 ↔ P 1537300385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 9618977. -/
theorem cell6_meet : iter 20 170811154 = iter 20 1537300385 := by
  decide +kernel
/-- Cell 7 at j = 2316: u = 35 + 2316*256 = 592931, B = 341528338, arrivals 241/241. -/
theorem cell7_arrivals :
    iter 241 341528338 = 1 ∧ iter 241 3073755041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341528338 ↔ P 3073755041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34191398. -/
theorem cell7_meet : iter 16 341528338 = iter 16 3073755041 := by
  decide +kernel
/-- Cell 8 at j = 2316: u = 419 + 2316*512 = 1186211, B = 683257618, arrivals 196/104. -/
theorem cell8_arrivals :
    iter 196 683257618 = 1 ∧ iter 104 6149318561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683257618 ↔ P 6149318561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 195, value 2. -/
theorem cell8_meet : iter 195 683257618 = iter 195 6149318561 := by
  decide +kernel
/-- Cell 9 at j = 2316: u = 675 + 2316*1024 = 2372259, B = 1366421266, arrivals 75/178. -/
theorem cell9_arrivals :
    iter 75 1366421266 = 1 ∧ iter 178 12297791393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1366421266 ↔ P 12297791393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1366421266 ≠ iter k 12297791393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2316: u = 163 + 2316*2048 = 4743331, B = 2732158738, arrivals 244/217. -/
theorem cell10_arrivals :
    iter 244 2732158738 = 1 ∧ iter 217 24589428641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2732158738 ↔ P 24589428641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2732158738 ≠ iter k 24589428641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2316: u = 1187 + 2316*4096 = 9487523, B = 5464813330, arrivals 80/161. -/
theorem cell11_arrivals :
    iter 80 5464813330 = 1 ∧ iter 161 49183319969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5464813330 ↔ P 49183319969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5464813330 ≠ iter k 49183319969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2316: u = 7331 + 2316*8192 = 18980003, B = 10932481810, arrivals 116/284. -/
theorem cell12_arrivals :
    iter 116 10932481810 = 1 ∧ iter 284 98392336289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10932481810 ↔ P 98392336289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 283, value 2. -/
theorem cell12_meet : iter 283 10932481810 = iter 283 98392336289 := by
  decide +kernel
/-- Cell 13 at j = 2316: u = 3235 + 2316*16384 = 37948579, B = 21858381586, arrivals 209/209. -/
theorem cell13_arrivals :
    iter 209 21858381586 = 1 ∧ iter 209 196725434273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21858381586 ↔ P 196725434273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 6677054. -/
theorem cell13_meet : iter 83 21858381586 = iter 83 196725434273 := by
  decide +kernel
/-- Cell 14 at j = 2316: u = 11427 + 2316*32768 = 75902115, B = 43719618322, arrivals 118/213. -/
theorem cell14_arrivals :
    iter 118 43719618322 = 1 ∧ iter 213 393476564897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43719618322 ↔ P 393476564897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43719618322 ≠ iter k 393476564897 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2316: u = 27811 + 2316*131072 = 303590563, B = 174868164370, arrivals 212/150. -/
theorem cell16_arrivals :
    iter 212 174868164370 = 1 ∧ iter 150 1573813479329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174868164370 ↔ P 1573813479329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 211, value 2. -/
theorem cell16_meet : iter 211 174868164370 = iter 211 1573813479329 := by
  decide +kernel
/-- Cell 17 at j = 2316: u = 224419 + 2316*262144 = 607349923, B = 349833555730, arrivals 97/151. -/
theorem cell17_arrivals :
    iter 97 349833555730 = 1 ∧ iter 151 3148502001569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349833555730 ↔ P 3148502001569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 150, value 2. -/
theorem cell17_meet : iter 150 349833555730 = iter 150 3148502001569 := by
  decide +kernel
/-- Cell 18 at j = 2316: u = 93347 + 2316*524288 = 1214344355, B = 699462348562, arrivals 152/152. -/
theorem cell18_arrivals :
    iter 152 699462348562 = 1 ∧ iter 152 6295161137057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699462348562 ↔ P 6295161137057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 497. -/
theorem cell18_meet : iter 135 699462348562 = iter 135 6295161137057 := by
  decide +kernel
/-- Cell 28 at j = 2316: u = 409824419 + 2316*452984832 = 1049522695331, B = 604525072510738, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 604525072510738 = 1 ∧ iter 211 5440725652596641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604525072510738 ↔ P 5440725652596641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 164, value 34391. -/
theorem cell28_meet : iter 164 604525072510738 = iter 164 5440725652596641 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2316: [1, 9, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5336722 ≠ iter k 48030497 ∧
    iter k 1366421266 ≠ iter k 12297791393 ∧
    iter k 2732158738 ≠ iter k 24589428641 ∧
    iter k 5464813330 ≠ iter k 49183319969 ∧
    iter k 43719618322 ≠ iter k 393476564897 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2316
