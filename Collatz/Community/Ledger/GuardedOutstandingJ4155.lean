set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4155.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4155, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4155 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4155.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4155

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










/-- Cell 0 at j = 4155: u = 0 + 4155*2 = 8310, B = 4786642, arrivals 127/154. -/
theorem cell0_arrivals :
    iter 127 4786642 = 1 ∧ iter 154 43079777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4786642 ↔ P 43079777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4786642 ≠ iter k 43079777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4155: u = 1 + 4155*4 = 16621, B = 9573778, arrivals 36/250. -/
theorem cell1_arrivals :
    iter 36 9573778 = 1 ∧ iter 250 86164001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9573778 ↔ P 86164001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 249, value 2. -/
theorem cell1_meet : iter 249 9573778 = iter 249 86164001 := by
  decide +kernel
/-- Cell 2 at j = 4155: u = 7 + 4155*8 = 33247, B = 19150354, arrivals 129/156. -/
theorem cell2_arrivals :
    iter 129 19150354 = 1 ∧ iter 156 172353185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19150354 ↔ P 172353185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19150354 ≠ iter k 172353185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4155: u = 11 + 4155*16 = 66491, B = 38298898, arrivals 157/157. -/
theorem cell3_arrivals :
    iter 157 38298898 = 1 ∧ iter 157 344690081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38298898 ↔ P 344690081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 15546107. -/
theorem cell3_meet : iter 33 38298898 = iter 33 344690081 := by
  decide +kernel
/-- Cell 4 at j = 4155: u = 19 + 4155*32 = 132979, B = 76595986, arrivals 131/177. -/
theorem cell4_arrivals :
    iter 131 76595986 = 1 ∧ iter 177 689363873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76595986 ↔ P 689363873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 76595986 = iter 176 689363873 := by
  decide +kernel
/-- Cell 5 at j = 4155: u = 3 + 4155*64 = 265923, B = 153171730, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 153171730 = 1 ∧ iter 178 1378545569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153171730 ↔ P 1378545569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 3112247. -/
theorem cell5_meet : iter 50 153171730 = iter 50 1378545569 := by
  decide +kernel
/-- Cell 6 at j = 4155: u = 99 + 4155*128 = 531939, B = 306396946, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 306396946 = 1 ∧ iter 141 2757572513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306396946 ↔ P 2757572513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 209. -/
theorem cell6_meet : iter 114 306396946 = iter 114 2757572513 := by
  decide +kernel
/-- Cell 7 at j = 4155: u = 35 + 4155*256 = 1063715, B = 612699922, arrivals 245/142. -/
theorem cell7_arrivals :
    iter 245 612699922 = 1 ∧ iter 142 5514299297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612699922 ↔ P 5514299297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 612699922 ≠ iter k 5514299297 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4155: u = 419 + 4155*512 = 2127779, B = 1225600786, arrivals 227/162. -/
theorem cell8_arrivals :
    iter 227 1225600786 = 1 ∧ iter 162 11030407073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225600786 ↔ P 11030407073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1225600786 ≠ iter k 11030407073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4155: u = 675 + 4155*1024 = 4255395, B = 2451107602, arrivals 182/228. -/
theorem cell9_arrivals :
    iter 182 2451107602 = 1 ∧ iter 228 22059968417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2451107602 ↔ P 22059968417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 227, value 2. -/
theorem cell9_meet : iter 227 2451107602 = iter 227 22059968417 := by
  decide +kernel
/-- Cell 10 at j = 4155: u = 163 + 4155*2048 = 8509603, B = 4901531410, arrivals 80/110. -/
theorem cell10_arrivals :
    iter 80 4901531410 = 1 ∧ iter 110 44113782689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4901531410 ↔ P 44113782689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 2. -/
theorem cell10_meet : iter 109 4901531410 = iter 109 44113782689 := by
  decide +kernel
/-- Cell 11 at j = 4155: u = 1187 + 4155*4096 = 17020067, B = 9803558674, arrivals 111/176. -/
theorem cell11_arrivals :
    iter 111 9803558674 = 1 ∧ iter 176 88232028065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9803558674 ↔ P 88232028065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9803558674 ≠ iter k 88232028065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4155: u = 7331 + 4155*8192 = 34045091, B = 19609972498, arrivals 139/147. -/
theorem cell12_arrivals :
    iter 139 19609972498 = 1 ∧ iter 147 176489752481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19609972498 ↔ P 176489752481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 19609972498 = iter 146 176489752481 := by
  decide +kernel
/-- Cell 13 at j = 4155: u = 3235 + 4155*16384 = 68078755, B = 39213362962, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 39213362962 = 1 ∧ iter 148 352920266657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39213362962 ↔ P 352920266657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 121, value 209. -/
theorem cell13_meet : iter 121 39213362962 = iter 121 352920266657 := by
  decide +kernel
/-- Cell 14 at j = 4155: u = 11427 + 4155*32768 = 136162467, B = 78429581074, arrivals 114/233. -/
theorem cell14_arrivals :
    iter 114 78429581074 = 1 ∧ iter 233 705866229665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78429581074 ↔ P 705866229665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78429581074 ≠ iter k 705866229665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4155: u = 27811 + 4155*131072 = 544631971, B = 313708015378, arrivals 86/86. -/
theorem cell16_arrivals :
    iter 86 313708015378 = 1 ∧ iter 86 2823372138401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313708015378 ↔ P 2823372138401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 621070346. -/
theorem cell16_meet : iter 28 313708015378 = iter 28 2823372138401 := by
  decide +kernel
/-- Cell 17 at j = 4155: u = 224419 + 4155*262144 = 1089432739, B = 627513257746, arrivals 198/117. -/
theorem cell17_arrivals :
    iter 198 627513257746 = 1 ∧ iter 117 5647619319713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627513257746 ↔ P 5647619319713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 627513257746 ≠ iter k 5647619319713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4155: u = 93347 + 4155*524288 = 2178509987, B = 1254821752594, arrivals 153/199. -/
theorem cell18_arrivals :
    iter 153 1254821752594 = 1 ∧ iter 199 11293395773345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1254821752594 ↔ P 11293395773345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 1254821752594 = iter 198 11293395773345 := by
  decide +kernel
/-- Cell 28 at j = 4155: u = 409824419 + 4155*452984832 = 1882561801379, B = 1084355597594386, arrivals 318/253. -/
theorem cell28_arrivals :
    iter 318 1084355597594386 = 1 ∧ iter 253 9759200378349473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084355597594386 ↔ P 9759200378349473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1084355597594386 ≠ iter k 9759200378349473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4155: [0, 2, 7, 8, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4786642 ≠ iter k 43079777 ∧
    iter k 19150354 ≠ iter k 172353185 ∧
    iter k 612699922 ≠ iter k 5514299297 ∧
    iter k 1225600786 ≠ iter k 11030407073 ∧
    iter k 9803558674 ≠ iter k 88232028065 ∧
    iter k 78429581074 ≠ iter k 705866229665 ∧
    iter k 627513257746 ≠ iter k 5647619319713 ∧
    iter k 1084355597594386 ≠ iter k 9759200378349473 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4155
