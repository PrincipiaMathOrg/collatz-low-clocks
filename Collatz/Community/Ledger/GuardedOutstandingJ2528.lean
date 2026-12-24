set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2528.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2528, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2528 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2528.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2528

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










/-- Cell 0 at j = 2528: u = 0 + 2528*2 = 5056, B = 2912338, arrivals 66/177. -/
theorem cell0_arrivals :
    iter 66 2912338 = 1 ∧ iter 177 26211041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2912338 ↔ P 26211041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2912338 ≠ iter k 26211041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2528: u = 1 + 2528*4 = 10113, B = 5825170, arrivals 121/205. -/
theorem cell1_arrivals :
    iter 121 5825170 = 1 ∧ iter 205 52426529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5825170 ↔ P 52426529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 204, value 2. -/
theorem cell1_meet : iter 204 5825170 = iter 204 52426529 := by
  decide +kernel
/-- Cell 2 at j = 2528: u = 7 + 2528*8 = 20231, B = 11653138, arrivals 68/187. -/
theorem cell2_arrivals :
    iter 68 11653138 = 1 ∧ iter 187 104878241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11653138 ↔ P 104878241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11653138 ≠ iter k 104878241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2528: u = 11 + 2528*16 = 40459, B = 23304466, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 23304466 = 1 ∧ iter 142 209740193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23304466 ↔ P 209740193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 1660952. -/
theorem cell3_meet : iter 26 23304466 = iter 26 209740193 := by
  decide +kernel
/-- Cell 4 at j = 2528: u = 19 + 2528*32 = 80915, B = 46607122, arrivals 119/143. -/
theorem cell4_arrivals :
    iter 119 46607122 = 1 ∧ iter 143 419464097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46607122 ↔ P 419464097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 46607122 = iter 142 419464097 := by
  decide +kernel
/-- Cell 5 at j = 2528: u = 3 + 2528*64 = 161795, B = 93194002, arrivals 136/182. -/
theorem cell5_arrivals :
    iter 136 93194002 = 1 ∧ iter 182 838746017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93194002 ↔ P 838746017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 93194002 = iter 181 838746017 := by
  decide +kernel
/-- Cell 6 at j = 2528: u = 99 + 2528*128 = 323683, B = 186441490, arrivals 145/121. -/
theorem cell6_arrivals :
    iter 145 186441490 = 1 ∧ iter 121 1677973409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186441490 ↔ P 1677973409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 186441490 = iter 144 1677973409 := by
  decide +kernel
/-- Cell 7 at j = 2528: u = 35 + 2528*256 = 647203, B = 372789010, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 372789010 = 1 ∧ iter 138 3355101089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372789010 ↔ P 3355101089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37320995. -/
theorem cell7_meet : iter 16 372789010 = iter 16 3355101089 := by
  decide +kernel
/-- Cell 8 at j = 2528: u = 419 + 2528*512 = 1294755, B = 745778962, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 745778962 = 1 ∧ iter 123 6712010657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745778962 ↔ P 6712010657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 55996580. -/
theorem cell8_meet : iter 18 745778962 = iter 18 6712010657 := by
  decide +kernel
/-- Cell 9 at j = 2528: u = 675 + 2528*1024 = 2589347, B = 1491463954, arrivals 110/140. -/
theorem cell9_arrivals :
    iter 110 1491463954 = 1 ∧ iter 140 13423175585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1491463954 ↔ P 13423175585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 139, value 2. -/
theorem cell9_meet : iter 139 1491463954 = iter 139 13423175585 := by
  decide +kernel
/-- Cell 10 at j = 2528: u = 163 + 2528*2048 = 5177507, B = 2982244114, arrivals 76/206. -/
theorem cell10_arrivals :
    iter 76 2982244114 = 1 ∧ iter 206 26840197025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2982244114 ↔ P 26840197025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 2982244114 = iter 205 26840197025 := by
  decide +kernel
/-- Cell 11 at j = 2528: u = 1187 + 2528*4096 = 10355875, B = 5964984082, arrivals 196/123. -/
theorem cell11_arrivals :
    iter 196 5964984082 = 1 ∧ iter 123 53684856737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5964984082 ↔ P 53684856737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5964984082 ≠ iter k 53684856737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2528: u = 7331 + 2528*8192 = 20716707, B = 11932823314, arrivals 151/127. -/
theorem cell12_arrivals :
    iter 151 11932823314 = 1 ∧ iter 127 107395409825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11932823314 ↔ P 107395409825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11932823314 = iter 150 107395409825 := by
  decide +kernel
/-- Cell 13 at j = 2528: u = 3235 + 2528*16384 = 41421987, B = 23859064594, arrivals 128/128. -/
theorem cell13_arrivals :
    iter 128 23859064594 = 1 ∧ iter 128 214731581345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23859064594 ↔ P 214731581345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 85, value 67484. -/
theorem cell13_meet : iter 85 23859064594 = iter 85 214731581345 := by
  decide +kernel
/-- Cell 14 at j = 2528: u = 11427 + 2528*32768 = 82848931, B = 47720984338, arrivals 145/145. -/
theorem cell14_arrivals :
    iter 145 47720984338 = 1 ∧ iter 145 429488859041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47720984338 ↔ P 429488859041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 18916670. -/
theorem cell14_meet : iter 43 47720984338 = iter 43 429488859041 := by
  decide +kernel
/-- Cell 16 at j = 2528: u = 27811 + 2528*131072 = 331377827, B = 190873628434, arrivals 136/258. -/
theorem cell16_arrivals :
    iter 136 190873628434 = 1 ∧ iter 258 1717862655905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190873628434 ↔ P 1717862655905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 257, value 2. -/
theorem cell16_meet : iter 257 190873628434 = iter 257 1717862655905 := by
  decide +kernel
/-- Cell 17 at j = 2528: u = 224419 + 2528*262144 = 662924451, B = 381844483858, arrivals 83/213. -/
theorem cell17_arrivals :
    iter 83 381844483858 = 1 ∧ iter 213 3436600354721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381844483858 ↔ P 3436600354721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 381844483858 = iter 212 3436600354721 := by
  decide +kernel
/-- Cell 18 at j = 2528: u = 93347 + 2528*524288 = 1325493411, B = 763484204818, arrivals 165/214. -/
theorem cell18_arrivals :
    iter 165 763484204818 = 1 ∧ iter 214 6871357843361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763484204818 ↔ P 6871357843361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 763484204818 ≠ iter k 6871357843361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2528: u = 409824419 + 2528*452984832 = 1145555479715, B = 659839956315922, arrivals 311/138. -/
theorem cell28_arrivals :
    iter 311 659839956315922 = 1 ∧ iter 138 5938559606843297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659839956315922 ↔ P 5938559606843297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 659839956315922 ≠ iter k 5938559606843297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2528: [0, 2, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2912338 ≠ iter k 26211041 ∧
    iter k 11653138 ≠ iter k 104878241 ∧
    iter k 5964984082 ≠ iter k 53684856737 ∧
    iter k 763484204818 ≠ iter k 6871357843361 ∧
    iter k 659839956315922 ≠ iter k 5938559606843297 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2528
