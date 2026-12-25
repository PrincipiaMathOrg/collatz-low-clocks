set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2432.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2432, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2432 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2432.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2432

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










/-- Cell 0 at j = 2432: u = 0 + 2432*2 = 4864, B = 2801746, arrivals 93/177. -/
theorem cell0_arrivals :
    iter 93 2801746 = 1 ∧ iter 177 25215713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2801746 ↔ P 25215713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 2801746 = iter 176 25215713 := by
  decide +kernel
/-- Cell 1 at j = 2432: u = 1 + 2432*4 = 9729, B = 5603986, arrivals 151/216. -/
theorem cell1_arrivals :
    iter 151 5603986 = 1 ∧ iter 216 50435873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5603986 ↔ P 50435873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5603986 ≠ iter k 50435873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2432: u = 7 + 2432*8 = 19463, B = 11210770, arrivals 76/171. -/
theorem cell2_arrivals :
    iter 76 11210770 = 1 ∧ iter 171 100896929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11210770 ↔ P 100896929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11210770 ≠ iter k 100896929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2432: u = 11 + 2432*16 = 38923, B = 22419730, arrivals 199/115. -/
theorem cell3_arrivals :
    iter 199 22419730 = 1 ∧ iter 115 201777569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22419730 ↔ P 201777569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 198, value 2. -/
theorem cell3_meet : iter 198 22419730 = iter 198 201777569 := by
  decide +kernel
/-- Cell 4 at j = 2432: u = 19 + 2432*32 = 77843, B = 44837650, arrivals 92/124. -/
theorem cell4_arrivals :
    iter 92 44837650 = 1 ∧ iter 124 403538849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44837650 ↔ P 403538849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 44837650 = iter 123 403538849 := by
  decide +kernel
/-- Cell 5 at j = 2432: u = 3 + 2432*64 = 155651, B = 89655058, arrivals 71/71. -/
theorem cell5_arrivals :
    iter 71 89655058 = 1 ∧ iter 71 806895521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89655058 ↔ P 806895521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 53, value 938. -/
theorem cell5_meet : iter 53 89655058 = iter 53 806895521 := by
  decide +kernel
/-- Cell 6 at j = 2432: u = 99 + 2432*128 = 311395, B = 179363602, arrivals 110/183. -/
theorem cell6_arrivals :
    iter 110 179363602 = 1 ∧ iter 183 1614272417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179363602 ↔ P 1614272417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 179363602 ≠ iter k 1614272417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2432: u = 35 + 2432*256 = 622627, B = 358633234, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 358633234 = 1 ∧ iter 195 3227699105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358633234 ↔ P 3227699105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35903819. -/
theorem cell7_meet : iter 16 358633234 = iter 16 3227699105 := by
  decide +kernel
/-- Cell 8 at j = 2432: u = 419 + 2432*512 = 1245603, B = 717467410, arrivals 74/74. -/
theorem cell8_arrivals :
    iter 74 717467410 = 1 ∧ iter 74 6457206689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717467410 ↔ P 6457206689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 53870816. -/
theorem cell8_meet : iter 18 717467410 = iter 18 6457206689 := by
  decide +kernel
/-- Cell 9 at j = 2432: u = 675 + 2432*1024 = 2491043, B = 1434840850, arrivals 75/216. -/
theorem cell9_arrivals :
    iter 75 1434840850 = 1 ∧ iter 216 12913567649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1434840850 ↔ P 12913567649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1434840850 ≠ iter k 12913567649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2432: u = 163 + 2432*2048 = 4980899, B = 2868997906, arrivals 76/225. -/
theorem cell10_arrivals :
    iter 76 2868997906 = 1 ∧ iter 225 25820981153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2868997906 ↔ P 25820981153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2868997906 ≠ iter k 25820981153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2432: u = 1187 + 2432*4096 = 9962659, B = 5738491666, arrivals 226/226. -/
theorem cell11_arrivals :
    iter 226 5738491666 = 1 ∧ iter 226 51646424993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5738491666 ↔ P 51646424993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 110, value 62471. -/
theorem cell11_meet : iter 110 5738491666 = iter 110 51646424993 := by
  decide +kernel
/-- Cell 12 at j = 2432: u = 7331 + 2432*8192 = 19930275, B = 11479838482, arrivals 189/132. -/
theorem cell12_arrivals :
    iter 189 11479838482 = 1 ∧ iter 132 103318546337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11479838482 ↔ P 103318546337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11479838482 ≠ iter k 103318546337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2432: u = 3235 + 2432*16384 = 39849123, B = 22953094930, arrivals 136/101. -/
theorem cell13_arrivals :
    iter 136 22953094930 = 1 ∧ iter 101 206577854369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22953094930 ↔ P 206577854369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22953094930 ≠ iter k 206577854369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2432: u = 11427 + 2432*32768 = 79703203, B = 45909045010, arrivals 210/210. -/
theorem cell14_arrivals :
    iter 210 45909045010 = 1 ∧ iter 210 413181405089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45909045010 ↔ P 413181405089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 41087. -/
theorem cell14_meet : iter 93 45909045010 = iter 93 413181405089 := by
  decide +kernel
/-- Cell 16 at j = 2432: u = 27811 + 2432*131072 = 318794915, B = 183625871122, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 183625871122 = 1 ∧ iter 128 1652632840097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183625871122 ↔ P 1652632840097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 155459756. -/
theorem cell16_meet : iter 53 183625871122 = iter 53 1652632840097 := by
  decide +kernel
/-- Cell 17 at j = 2432: u = 224419 + 2432*262144 = 637758627, B = 367348969234, arrivals 186/278. -/
theorem cell17_arrivals :
    iter 186 367348969234 = 1 ∧ iter 278 3306140723105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367348969234 ↔ P 3306140723105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 277, value 2. -/
theorem cell17_meet : iter 277 367348969234 = iter 277 3306140723105 := by
  decide +kernel
/-- Cell 18 at j = 2432: u = 93347 + 2432*524288 = 1275161763, B = 734493175570, arrivals 141/206. -/
theorem cell18_arrivals :
    iter 141 734493175570 = 1 ∧ iter 206 6610438580129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734493175570 ↔ P 6610438580129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 734493175570 ≠ iter k 6610438580129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2432: u = 409824419 + 2432*452984832 = 1102068935843, B = 634791707045650, arrivals 192/284. -/
theorem cell28_arrivals :
    iter 192 634791707045650 = 1 ∧ iter 284 5713125363410849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634791707045650 ↔ P 5713125363410849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 283, value 2. -/
theorem cell28_meet : iter 283 634791707045650 = iter 283 5713125363410849 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2432: [1, 2, 6, 9, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5603986 ≠ iter k 50435873 ∧
    iter k 11210770 ≠ iter k 100896929 ∧
    iter k 179363602 ≠ iter k 1614272417 ∧
    iter k 1434840850 ≠ iter k 12913567649 ∧
    iter k 2868997906 ≠ iter k 25820981153 ∧
    iter k 11479838482 ≠ iter k 103318546337 ∧
    iter k 22953094930 ≠ iter k 206577854369 ∧
    iter k 734493175570 ≠ iter k 6610438580129 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2432
