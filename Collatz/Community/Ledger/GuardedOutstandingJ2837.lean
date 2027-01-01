set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2837.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2837, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2837 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2837.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2837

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










/-- Cell 0 at j = 2837: u = 0 + 2837*2 = 5674, B = 3268306, arrivals 117/201. -/
theorem cell0_arrivals :
    iter 117 3268306 = 1 ∧ iter 201 29414753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3268306 ↔ P 29414753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 200, value 2. -/
theorem cell0_meet : iter 200 3268306 = iter 200 29414753 := by
  decide +kernel
/-- Cell 1 at j = 2837: u = 1 + 2837*4 = 11349, B = 6537106, arrivals 64/80. -/
theorem cell1_arrivals :
    iter 64 6537106 = 1 ∧ iter 80 58833953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6537106 ↔ P 58833953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 79, value 2. -/
theorem cell1_meet : iter 79 6537106 = iter 79 58833953 := by
  decide +kernel
/-- Cell 2 at j = 2837: u = 7 + 2837*8 = 22703, B = 13077010, arrivals 119/195. -/
theorem cell2_arrivals :
    iter 119 13077010 = 1 ∧ iter 195 117693089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13077010 ↔ P 117693089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 194, value 2. -/
theorem cell2_meet : iter 194 13077010 = iter 194 117693089 := by
  decide +kernel
/-- Cell 3 at j = 2837: u = 11 + 2837*16 = 45403, B = 26152210, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 26152210 = 1 ∧ iter 158 235369889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26152210 ↔ P 235369889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 58, value 56045. -/
theorem cell3_meet : iter 58 26152210 = iter 58 235369889 := by
  decide +kernel
/-- Cell 4 at j = 2837: u = 19 + 2837*32 = 90803, B = 52302610, arrivals 121/151. -/
theorem cell4_arrivals :
    iter 121 52302610 = 1 ∧ iter 151 470723489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52302610 ↔ P 470723489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 52302610 = iter 150 470723489 := by
  decide +kernel
/-- Cell 5 at j = 2837: u = 3 + 2837*64 = 181571, B = 104584978, arrivals 206/149. -/
theorem cell5_arrivals :
    iter 206 104584978 = 1 ∧ iter 149 941264801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104584978 ↔ P 941264801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 104584978 ≠ iter k 941264801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2837: u = 99 + 2837*128 = 363235, B = 209223442, arrivals 188/161. -/
theorem cell6_arrivals :
    iter 188 209223442 = 1 ∧ iter 161 1883010977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209223442 ↔ P 1883010977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 209223442 ≠ iter k 1883010977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2837: u = 35 + 2837*256 = 726307, B = 418352914, arrivals 143/89. -/
theorem cell7_arrivals :
    iter 143 418352914 = 1 ∧ iter 89 3765176225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418352914 ↔ P 3765176225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 418352914 = iter 142 3765176225 := by
  decide +kernel
/-- Cell 8 at j = 2837: u = 419 + 2837*512 = 1452963, B = 836906770, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 836906770 = 1 ∧ iter 144 7532160929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836906770 ↔ P 7532160929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 35346872. -/
theorem cell8_meet : iter 22 836906770 = iter 22 7532160929 := by
  decide +kernel
/-- Cell 9 at j = 2837: u = 675 + 2837*1024 = 2905763, B = 1673719570, arrivals 126/88. -/
theorem cell9_arrivals :
    iter 126 1673719570 = 1 ∧ iter 88 15063476129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1673719570 ↔ P 15063476129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1673719570 = iter 125 15063476129 := by
  decide +kernel
/-- Cell 10 at j = 2837: u = 163 + 2837*2048 = 5810339, B = 3346755346, arrivals 154/211. -/
theorem cell10_arrivals :
    iter 154 3346755346 = 1 ∧ iter 211 30120798113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3346755346 ↔ P 30120798113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3346755346 ≠ iter k 30120798113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2837: u = 1187 + 2837*4096 = 11621539, B = 6694006546, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6694006546 = 1 ∧ iter 166 60246058913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6694006546 ↔ P 60246058913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 4781720. -/
theorem cell11_meet : iter 58 6694006546 = iter 58 60246058913 := by
  decide +kernel
/-- Cell 12 at j = 2837: u = 7331 + 2837*8192 = 23248035, B = 13390868242, arrivals 129/129. -/
theorem cell12_arrivals :
    iter 129 13390868242 = 1 ∧ iter 129 120517814177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13390868242 ↔ P 120517814177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 114, value 38. -/
theorem cell12_meet : iter 114 13390868242 = iter 114 120517814177 := by
  decide +kernel
/-- Cell 13 at j = 2837: u = 3235 + 2837*16384 = 46484643, B = 26775154450, arrivals 149/168. -/
theorem cell13_arrivals :
    iter 149 26775154450 = 1 ∧ iter 168 240976390049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26775154450 ↔ P 240976390049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26775154450 ≠ iter k 240976390049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2837: u = 11427 + 2837*32768 = 92974243, B = 53553164050, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 53553164050 = 1 ∧ iter 188 481978476449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53553164050 ↔ P 481978476449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 268370858. -/
theorem cell14_meet : iter 33 53553164050 = iter 33 481978476449 := by
  decide +kernel
/-- Cell 16 at j = 2837: u = 27811 + 2837*131072 = 371879075, B = 214202347282, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 214202347282 = 1 ∧ iter 152 1927821125537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214202347282 ↔ P 1927821125537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 5667068. -/
theorem cell16_meet : iter 58 214202347282 = iter 58 1927821125537 := by
  decide +kernel
/-- Cell 17 at j = 2837: u = 224419 + 2837*262144 = 743926947, B = 428501921554, arrivals 153/218. -/
theorem cell17_arrivals :
    iter 153 428501921554 = 1 ∧ iter 218 3856517293985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428501921554 ↔ P 3856517293985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 428501921554 ≠ iter k 3856517293985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2837: u = 93347 + 2837*524288 = 1487498403, B = 856799080210, arrivals 162/162. -/
theorem cell18_arrivals :
    iter 162 856799080210 = 1 ∧ iter 162 7711191721889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856799080210 ↔ P 7711191721889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 73, value 4538720. -/
theorem cell18_meet : iter 73 856799080210 = iter 73 7711191721889 := by
  decide +kernel
/-- Cell 28 at j = 2837: u = 409824419 + 2837*452984832 = 1285527792803, B = 740464008654610, arrivals 140/219. -/
theorem cell28_arrivals :
    iter 140 740464008654610 = 1 ∧ iter 219 6664176077891489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740464008654610 ↔ P 6664176077891489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 740464008654610 ≠ iter k 6664176077891489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2837: [5, 6, 10, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 104584978 ≠ iter k 941264801 ∧
    iter k 209223442 ≠ iter k 1883010977 ∧
    iter k 3346755346 ≠ iter k 30120798113 ∧
    iter k 26775154450 ≠ iter k 240976390049 ∧
    iter k 428501921554 ≠ iter k 3856517293985 ∧
    iter k 740464008654610 ≠ iter k 6664176077891489 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2837
