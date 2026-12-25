set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2736.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2736, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2736 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2736.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2736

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










/-- Cell 0 at j = 2736: u = 0 + 2736*2 = 5472, B = 3151954, arrivals 193/193. -/
theorem cell0_arrivals :
    iter 193 3151954 = 1 ∧ iter 193 28367585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3151954 ↔ P 28367585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 539759. -/
theorem cell0_meet : iter 39 3151954 = iter 39 28367585 := by
  decide +kernel
/-- Cell 1 at j = 2736: u = 1 + 2736*4 = 10945, B = 6304402, arrivals 64/102. -/
theorem cell1_arrivals :
    iter 64 6304402 = 1 ∧ iter 102 56739617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6304402 ↔ P 56739617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 6304402 = iter 101 56739617 := by
  decide +kernel
/-- Cell 2 at j = 2736: u = 7 + 2736*8 = 21895, B = 12611602, arrivals 87/195. -/
theorem cell2_arrivals :
    iter 87 12611602 = 1 ∧ iter 195 113504417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12611602 ↔ P 113504417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 194, value 2. -/
theorem cell2_meet : iter 194 12611602 = iter 194 113504417 := by
  decide +kernel
/-- Cell 3 at j = 2736: u = 11 + 2736*16 = 43787, B = 25221394, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 25221394 = 1 ∧ iter 104 226992545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25221394 ↔ P 226992545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 23699. -/
theorem cell3_meet : iter 37 25221394 = iter 37 226992545 := by
  decide +kernel
/-- Cell 4 at j = 2736: u = 19 + 2736*32 = 87571, B = 50440978, arrivals 105/189. -/
theorem cell4_arrivals :
    iter 105 50440978 = 1 ∧ iter 189 453968801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50440978 ↔ P 453968801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 50440978 = iter 188 453968801 := by
  decide +kernel
/-- Cell 5 at j = 2736: u = 3 + 2736*64 = 175107, B = 100861714, arrivals 95/198. -/
theorem cell5_arrivals :
    iter 95 100861714 = 1 ∧ iter 198 907755425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100861714 ↔ P 907755425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100861714 ≠ iter k 907755425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2736: u = 99 + 2736*128 = 350307, B = 201776914, arrivals 91/161. -/
theorem cell6_arrivals :
    iter 91 201776914 = 1 ∧ iter 161 1815992225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201776914 ↔ P 1815992225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 201776914 = iter 160 1815992225 := by
  decide +kernel
/-- Cell 7 at j = 2736: u = 35 + 2736*256 = 700451, B = 403459858, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 403459858 = 1 ∧ iter 92 3631138721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403459858 ↔ P 3631138721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40391543. -/
theorem cell7_meet : iter 16 403459858 = iter 16 3631138721 := by
  decide +kernel
/-- Cell 8 at j = 2736: u = 419 + 2736*512 = 1401251, B = 807120658, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 807120658 = 1 ∧ iter 93 7264085921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807120658 ↔ P 7264085921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 60602402. -/
theorem cell8_meet : iter 18 807120658 = iter 18 7264085921 := by
  decide +kernel
/-- Cell 9 at j = 2736: u = 675 + 2736*1024 = 2802339, B = 1614147346, arrivals 94/183. -/
theorem cell9_arrivals :
    iter 94 1614147346 = 1 ∧ iter 183 14527326113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1614147346 ↔ P 14527326113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1614147346 ≠ iter k 14527326113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2736: u = 163 + 2736*2048 = 5603491, B = 3227610898, arrivals 100/184. -/
theorem cell10_arrivals :
    iter 100 3227610898 = 1 ∧ iter 184 29048498081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3227610898 ↔ P 29048498081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3227610898 = iter 183 29048498081 := by
  decide +kernel
/-- Cell 11 at j = 2736: u = 1187 + 2736*4096 = 11207843, B = 6455717650, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 6455717650 = 1 ∧ iter 112 58101458849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6455717650 ↔ P 58101458849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 28856. -/
theorem cell11_meet : iter 78 6455717650 = iter 78 58101458849 := by
  decide +kernel
/-- Cell 12 at j = 2736: u = 7331 + 2736*8192 = 22420643, B = 12914290450, arrivals 159/181. -/
theorem cell12_arrivals :
    iter 159 12914290450 = 1 ∧ iter 181 116228614049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12914290450 ↔ P 116228614049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 12914290450 = iter 180 116228614049 := by
  decide +kernel
/-- Cell 13 at j = 2736: u = 3235 + 2736*16384 = 44829859, B = 25821998866, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 25821998866 = 1 ∧ iter 133 232397989793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25821998866 ↔ P 232397989793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 27668081. -/
theorem cell13_meet : iter 59 25821998866 = iter 59 232397989793 := by
  decide +kernel
/-- Cell 14 at j = 2736: u = 11427 + 2736*32768 = 89664675, B = 51646852882, arrivals 99/99. -/
theorem cell14_arrivals :
    iter 99 51646852882 = 1 ∧ iter 99 464821675937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51646852882 ↔ P 464821675937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 115030118. -/
theorem cell14_meet : iter 31 51646852882 = iter 31 464821675937 := by
  decide +kernel
/-- Cell 16 at j = 2736: u = 27811 + 2736*131072 = 358640803, B = 206577102610, arrivals 136/209. -/
theorem cell16_arrivals :
    iter 136 206577102610 = 1 ∧ iter 209 1859193923489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206577102610 ↔ P 1859193923489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 206577102610 ≠ iter k 1859193923489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2736: u = 224419 + 2736*262144 = 717450403, B = 413251432210, arrivals 164/275. -/
theorem cell17_arrivals :
    iter 164 413251432210 = 1 ∧ iter 275 3719262889889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413251432210 ↔ P 3719262889889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 413251432210 ≠ iter k 3719262889889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2736: u = 93347 + 2736*524288 = 1434545315, B = 826298101522, arrivals 192/230. -/
theorem cell18_arrivals :
    iter 192 826298101522 = 1 ∧ iter 230 7436682913697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826298101522 ↔ P 7436682913697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 826298101522 = iter 229 7436682913697 := by
  decide +kernel
/-- Cell 28 at j = 2736: u = 409824419 + 2736*452984832 = 1239776324771, B = 714111163068178, arrivals 262/262. -/
theorem cell28_arrivals :
    iter 262 714111163068178 = 1 ∧ iter 262 6427000467613601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714111163068178 ↔ P 6427000467613601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 101, value 7489199. -/
theorem cell28_meet : iter 101 714111163068178 = iter 101 6427000467613601 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2736: [5, 9, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 100861714 ≠ iter k 907755425 ∧
    iter k 1614147346 ≠ iter k 14527326113 ∧
    iter k 206577102610 ≠ iter k 1859193923489 ∧
    iter k 413251432210 ≠ iter k 3719262889889 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2736
