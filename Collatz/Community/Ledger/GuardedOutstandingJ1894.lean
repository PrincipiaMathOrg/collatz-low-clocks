set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1894.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1894, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1894 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1894.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1894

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










/-- Cell 0 at j = 1894: u = 0 + 1894*2 = 3788, B = 2181970, arrivals 129/99. -/
theorem cell0_arrivals :
    iter 129 2181970 = 1 ∧ iter 99 19637729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2181970 ↔ P 19637729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 2181970 = iter 128 19637729 := by
  decide +kernel
/-- Cell 1 at j = 1894: u = 1 + 1894*4 = 7577, B = 4364434, arrivals 138/184. -/
theorem cell1_arrivals :
    iter 138 4364434 = 1 ∧ iter 184 39279905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4364434 ↔ P 39279905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 183, value 2. -/
theorem cell1_meet : iter 183 4364434 = iter 183 39279905 := by
  decide +kernel
/-- Cell 2 at j = 1894: u = 7 + 1894*8 = 15159, B = 8731666, arrivals 120/177. -/
theorem cell2_arrivals :
    iter 120 8731666 = 1 ∧ iter 177 78584993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8731666 ↔ P 78584993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8731666 ≠ iter k 78584993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1894: u = 11 + 1894*16 = 30315, B = 17461522, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 17461522 = 1 ∧ iter 140 157153697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17461522 ↔ P 157153697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 974. -/
theorem cell3_meet : iter 49 17461522 = iter 49 157153697 := by
  decide +kernel
/-- Cell 4 at j = 1894: u = 19 + 1894*32 = 60627, B = 34921234, arrivals 95/225. -/
theorem cell4_arrivals :
    iter 95 34921234 = 1 ∧ iter 225 314291105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34921234 ↔ P 314291105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 224, value 2. -/
theorem cell4_meet : iter 224 34921234 = iter 224 314291105 := by
  decide +kernel
/-- Cell 5 at j = 1894: u = 3 + 1894*64 = 121219, B = 69822226, arrivals 180/134. -/
theorem cell5_arrivals :
    iter 180 69822226 = 1 ∧ iter 134 628400033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69822226 ↔ P 628400033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 179, value 2. -/
theorem cell5_meet : iter 179 69822226 = iter 179 628400033 := by
  decide +kernel
/-- Cell 6 at j = 1894: u = 99 + 1894*128 = 242531, B = 139697938, arrivals 135/200. -/
theorem cell6_arrivals :
    iter 135 139697938 = 1 ∧ iter 200 1257281441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139697938 ↔ P 1257281441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 139697938 ≠ iter k 1257281441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1894: u = 35 + 1894*256 = 484899, B = 279301906, arrivals 106/44. -/
theorem cell7_arrivals :
    iter 106 279301906 = 1 ∧ iter 44 2513717153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279301906 ↔ P 2513717153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 105, value 2. -/
theorem cell7_meet : iter 105 279301906 = iter 105 2513717153 := by
  decide +kernel
/-- Cell 8 at j = 1894: u = 419 + 1894*512 = 970147, B = 558804754, arrivals 191/99. -/
theorem cell8_arrivals :
    iter 191 558804754 = 1 ∧ iter 99 5029242785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558804754 ↔ P 5029242785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 190, value 2. -/
theorem cell8_meet : iter 190 558804754 = iter 190 5029242785 := by
  decide +kernel
/-- Cell 9 at j = 1894: u = 675 + 1894*1024 = 1940131, B = 1117515538, arrivals 184/108. -/
theorem cell9_arrivals :
    iter 184 1117515538 = 1 ∧ iter 108 10057639841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117515538 ↔ P 10057639841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 1117515538 = iter 183 10057639841 := by
  decide +kernel
/-- Cell 10 at j = 1894: u = 163 + 1894*2048 = 3879075, B = 2234347282, arrivals 139/139. -/
theorem cell10_arrivals :
    iter 139 2234347282 = 1 ∧ iter 139 20109125537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2234347282 ↔ P 20109125537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 81, value 3746. -/
theorem cell10_meet : iter 81 2234347282 = iter 81 20109125537 := by
  decide +kernel
/-- Cell 11 at j = 1894: u = 1187 + 1894*4096 = 7759011, B = 4469190418, arrivals 232/232. -/
theorem cell11_arrivals :
    iter 232 4469190418 = 1 ∧ iter 232 40222713761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4469190418 ↔ P 40222713761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 17937389. -/
theorem cell11_meet : iter 46 4469190418 = iter 46 40222713761 := by
  decide +kernel
/-- Cell 12 at j = 1894: u = 7331 + 1894*8192 = 15522979, B = 8941235986, arrivals 209/209. -/
theorem cell12_arrivals :
    iter 209 8941235986 = 1 ∧ iter 209 80471123873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8941235986 ↔ P 80471123873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 53, value 204383351. -/
theorem cell12_meet : iter 53 8941235986 = iter 53 80471123873 := by
  decide +kernel
/-- Cell 13 at j = 1894: u = 3235 + 1894*16384 = 31034531, B = 17875889938, arrivals 123/215. -/
theorem cell13_arrivals :
    iter 123 17875889938 = 1 ∧ iter 215 160883009441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17875889938 ↔ P 160883009441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 17875889938 = iter 214 160883009441 := by
  decide +kernel
/-- Cell 14 at j = 1894: u = 11427 + 1894*32768 = 62074019, B = 35754635026, arrivals 216/216. -/
theorem cell14_arrivals :
    iter 216 35754635026 = 1 ∧ iter 216 321791715233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35754635026 ↔ P 321791715233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 78, value 12944504. -/
theorem cell14_meet : iter 78 35754635026 = iter 78 321791715233 := by
  decide +kernel
/-- Cell 16 at j = 1894: u = 27811 + 1894*131072 = 248278179, B = 143008231186, arrivals 115/164. -/
theorem cell16_arrivals :
    iter 115 143008231186 = 1 ∧ iter 164 1287074080673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143008231186 ↔ P 1287074080673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 143008231186 ≠ iter k 1287074080673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1894: u = 224419 + 1894*262144 = 496725155, B = 286113689362, arrivals 200/257. -/
theorem cell17_arrivals :
    iter 200 286113689362 = 1 ∧ iter 257 2575023204257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286113689362 ↔ P 2575023204257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 286113689362 ≠ iter k 2575023204257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1894: u = 93347 + 1894*524288 = 993094819, B = 572022615826, arrivals 258/193. -/
theorem cell18_arrivals :
    iter 258 572022615826 = 1 ∧ iter 193 5148203542433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572022615826 ↔ P 5148203542433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 572022615826 ≠ iter k 5148203542433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1894: u = 409824419 + 1894*452984832 = 858363096227, B = 494417143426834, arrivals 198/244. -/
theorem cell28_arrivals :
    iter 198 494417143426834 = 1 ∧ iter 244 4449754290841505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494417143426834 ↔ P 4449754290841505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 494417143426834 = iter 243 4449754290841505 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1894: [2, 6, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8731666 ≠ iter k 78584993 ∧
    iter k 139697938 ≠ iter k 1257281441 ∧
    iter k 143008231186 ≠ iter k 1287074080673 ∧
    iter k 286113689362 ≠ iter k 2575023204257 ∧
    iter k 572022615826 ≠ iter k 5148203542433 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1894
