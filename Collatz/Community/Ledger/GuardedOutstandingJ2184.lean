set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2184.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2184, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2184 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2184.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2184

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










/-- Cell 0 at j = 2184: u = 0 + 2184*2 = 4368, B = 2516050, arrivals 218/104. -/
theorem cell0_arrivals :
    iter 218 2516050 = 1 ∧ iter 104 22644449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2516050 ↔ P 22644449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 217, value 2. -/
theorem cell0_meet : iter 217 2516050 = iter 217 22644449 := by
  decide +kernel
/-- Cell 1 at j = 2184: u = 1 + 2184*4 = 8737, B = 5032594, arrivals 105/78. -/
theorem cell1_arrivals :
    iter 105 5032594 = 1 ∧ iter 78 45293345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5032594 ↔ P 45293345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5032594 ≠ iter k 45293345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2184: u = 7 + 2184*8 = 17479, B = 10067986, arrivals 155/106. -/
theorem cell2_arrivals :
    iter 155 10067986 = 1 ∧ iter 106 90611873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10067986 ↔ P 90611873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10067986 ≠ iter k 90611873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2184: u = 11 + 2184*16 = 34955, B = 20134162, arrivals 221/175. -/
theorem cell3_arrivals :
    iter 221 20134162 = 1 ∧ iter 175 181207457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20134162 ↔ P 181207457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 220, value 2. -/
theorem cell3_meet : iter 220 20134162 = iter 220 181207457 := by
  decide +kernel
/-- Cell 4 at j = 2184: u = 19 + 2184*32 = 69907, B = 40266514, arrivals 184/184. -/
theorem cell4_arrivals :
    iter 184 40266514 = 1 ∧ iter 184 362398625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40266514 ↔ P 362398625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 62, value 436853. -/
theorem cell4_meet : iter 62 40266514 = iter 62 362398625 := by
  decide +kernel
/-- Cell 5 at j = 2184: u = 3 + 2184*64 = 139779, B = 80512786, arrivals 158/109. -/
theorem cell5_arrivals :
    iter 158 80512786 = 1 ∧ iter 109 724615073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80512786 ↔ P 724615073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80512786 ≠ iter k 724615073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2184: u = 99 + 2184*128 = 279651, B = 161079058, arrivals 140/83. -/
theorem cell6_arrivals :
    iter 140 161079058 = 1 ∧ iter 83 1449711521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161079058 ↔ P 1449711521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 161079058 ≠ iter k 1449711521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2184: u = 35 + 2184*256 = 559139, B = 322064146, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 322064146 = 1 ∧ iter 111 2898577313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322064146 ↔ P 2898577313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32242781. -/
theorem cell7_meet : iter 16 322064146 = iter 16 2898577313 := by
  decide +kernel
/-- Cell 8 at j = 2184: u = 419 + 2184*512 = 1118627, B = 644329234, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 644329234 = 1 ∧ iter 150 5798963105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644329234 ↔ P 5798963105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 48379259. -/
theorem cell8_meet : iter 18 644329234 = iter 18 5798963105 := by
  decide +kernel
/-- Cell 9 at j = 2184: u = 675 + 2184*1024 = 2237091, B = 1288564498, arrivals 86/86. -/
theorem cell9_arrivals :
    iter 86 1288564498 = 1 ∧ iter 86 11597080481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1288564498 ↔ P 11597080481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 27211349. -/
theorem cell9_meet : iter 23 1288564498 = iter 23 11597080481 := by
  decide +kernel
/-- Cell 10 at j = 2184: u = 163 + 2184*2048 = 4472995, B = 2576445202, arrivals 152/163. -/
theorem cell10_arrivals :
    iter 152 2576445202 = 1 ∧ iter 163 23188006817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2576445202 ↔ P 23188006817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2576445202 ≠ iter k 23188006817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2184: u = 1187 + 2184*4096 = 8946851, B = 5153386258, arrivals 183/115. -/
theorem cell11_arrivals :
    iter 183 5153386258 = 1 ∧ iter 115 46380476321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5153386258 ↔ P 46380476321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 5153386258 = iter 182 46380476321 := by
  decide +kernel
/-- Cell 12 at j = 2184: u = 7331 + 2184*8192 = 17898659, B = 10309627666, arrivals 165/116. -/
theorem cell12_arrivals :
    iter 165 10309627666 = 1 ∧ iter 116 92786648993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10309627666 ↔ P 92786648993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10309627666 ≠ iter k 92786648993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2184: u = 3235 + 2184*16384 = 35785891, B = 20612673298, arrivals 117/166. -/
theorem cell13_arrivals :
    iter 117 20612673298 = 1 ∧ iter 166 185514059681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20612673298 ↔ P 185514059681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20612673298 ≠ iter k 185514059681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2184: u = 11427 + 2184*32768 = 71576739, B = 41228201746, arrivals 316/259. -/
theorem cell14_arrivals :
    iter 316 41228201746 = 1 ∧ iter 259 371053815713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41228201746 ↔ P 371053815713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41228201746 ≠ iter k 371053815713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2184: u = 27811 + 2184*131072 = 286289059, B = 164902498066, arrivals 96/234. -/
theorem cell16_arrivals :
    iter 96 164902498066 = 1 ∧ iter 234 1484122482593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164902498066 ↔ P 1484122482593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 164902498066 = iter 233 1484122482593 := by
  decide +kernel
/-- Cell 17 at j = 2184: u = 224419 + 2184*262144 = 572746915, B = 329902223122, arrivals 262/327. -/
theorem cell17_arrivals :
    iter 262 329902223122 = 1 ∧ iter 327 2969120008097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329902223122 ↔ P 2969120008097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 329902223122 ≠ iter k 2969120008097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2184: u = 93347 + 2184*524288 = 1145138339, B = 659599683346, arrivals 171/160. -/
theorem cell18_arrivals :
    iter 171 659599683346 = 1 ∧ iter 160 5936397150113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659599683346 ↔ P 5936397150113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 659599683346 ≠ iter k 5936397150113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2184: u = 409824419 + 2184*452984832 = 989728697507, B = 570083729764114, arrivals 306/195. -/
theorem cell28_arrivals :
    iter 306 570083729764114 = 1 ∧ iter 195 5130753567877025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570083729764114 ↔ P 5130753567877025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 570083729764114 ≠ iter k 5130753567877025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2184: [1, 2, 5, 6, 10, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5032594 ≠ iter k 45293345 ∧
    iter k 10067986 ≠ iter k 90611873 ∧
    iter k 80512786 ≠ iter k 724615073 ∧
    iter k 161079058 ≠ iter k 1449711521 ∧
    iter k 2576445202 ≠ iter k 23188006817 ∧
    iter k 10309627666 ≠ iter k 92786648993 ∧
    iter k 20612673298 ≠ iter k 185514059681 ∧
    iter k 41228201746 ≠ iter k 371053815713 ∧
    iter k 329902223122 ≠ iter k 2969120008097 ∧
    iter k 659599683346 ≠ iter k 5936397150113 ∧
    iter k 570083729764114 ≠ iter k 5130753567877025 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2184
