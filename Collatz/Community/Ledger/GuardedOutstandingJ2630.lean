set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2630.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2630, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2630 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2630.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2630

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










/-- Cell 0 at j = 2630: u = 0 + 2630*2 = 5260, B = 3029842, arrivals 166/166. -/
theorem cell0_arrivals :
    iter 166 3029842 = 1 ∧ iter 166 27268577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3029842 ↔ P 27268577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 1172. -/
theorem cell0_meet : iter 89 3029842 = iter 89 27268577 := by
  decide +kernel
/-- Cell 1 at j = 2630: u = 1 + 2630*4 = 10521, B = 6060178, arrivals 148/91. -/
theorem cell1_arrivals :
    iter 148 6060178 = 1 ∧ iter 91 54541601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6060178 ↔ P 54541601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6060178 ≠ iter k 54541601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2630: u = 7 + 2630*8 = 21047, B = 12123154, arrivals 92/317. -/
theorem cell2_arrivals :
    iter 92 12123154 = 1 ∧ iter 317 109108385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12123154 ↔ P 109108385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12123154 ≠ iter k 109108385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2630: u = 11 + 2630*16 = 42091, B = 24244498, arrivals 150/169. -/
theorem cell3_arrivals :
    iter 150 24244498 = 1 ∧ iter 169 218200481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24244498 ↔ P 218200481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24244498 ≠ iter k 218200481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2630: u = 19 + 2630*32 = 84179, B = 48487186, arrivals 146/151. -/
theorem cell4_arrivals :
    iter 146 48487186 = 1 ∧ iter 151 436384673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48487186 ↔ P 436384673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48487186 ≠ iter k 436384673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2630: u = 3 + 2630*64 = 168323, B = 96954130, arrivals 171/171. -/
theorem cell5_arrivals :
    iter 171 96954130 = 1 ∧ iter 171 872587169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96954130 ↔ P 872587169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 94, value 1172. -/
theorem cell5_meet : iter 94 96954130 = iter 94 872587169 := by
  decide +kernel
/-- Cell 6 at j = 2630: u = 99 + 2630*128 = 336739, B = 193961746, arrivals 191/99. -/
theorem cell6_arrivals :
    iter 191 193961746 = 1 ∧ iter 99 1745655713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193961746 ↔ P 1745655713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 193961746 = iter 190 1745655713 := by
  decide +kernel
/-- Cell 7 at j = 2630: u = 35 + 2630*256 = 673315, B = 387829522, arrivals 154/70. -/
theorem cell7_arrivals :
    iter 154 387829522 = 1 ∧ iter 70 3490465697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387829522 ↔ P 3490465697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 387829522 = iter 153 3490465697 := by
  decide +kernel
/-- Cell 8 at j = 2630: u = 419 + 2630*512 = 1346979, B = 775859986, arrivals 193/71. -/
theorem cell8_arrivals :
    iter 193 775859986 = 1 ∧ iter 71 6982739873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775859986 ↔ P 6982739873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 192, value 2. -/
theorem cell8_meet : iter 192 775859986 = iter 192 6982739873 := by
  decide +kernel
/-- Cell 9 at j = 2630: u = 675 + 2630*1024 = 2693795, B = 1551626002, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1551626002 = 1 ∧ iter 194 13964634017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1551626002 ↔ P 13964634017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 2225. -/
theorem cell9_meet : iter 105 1551626002 = iter 105 13964634017 := by
  decide +kernel
/-- Cell 10 at j = 2630: u = 163 + 2630*2048 = 5386403, B = 3102568210, arrivals 214/214. -/
theorem cell10_arrivals :
    iter 214 3102568210 = 1 ∧ iter 214 27923113889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3102568210 ↔ P 27923113889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 59, value 1108127. -/
theorem cell10_meet : iter 59 3102568210 = iter 59 27923113889 := by
  decide +kernel
/-- Cell 11 at j = 2630: u = 1187 + 2630*4096 = 10773667, B = 6205632274, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 6205632274 = 1 ∧ iter 104 55850690465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6205632274 ↔ P 55850690465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 48647. -/
theorem cell11_meet : iter 55 6205632274 = iter 55 55850690465 := by
  decide +kernel
/-- Cell 12 at j = 2630: u = 7331 + 2630*8192 = 21552291, B = 12414119698, arrivals 132/224. -/
theorem cell12_arrivals :
    iter 132 12414119698 = 1 ∧ iter 224 111727077281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12414119698 ↔ P 111727077281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 12414119698 = iter 223 111727077281 := by
  decide +kernel
/-- Cell 13 at j = 2630: u = 3235 + 2630*16384 = 43093155, B = 24821657362, arrivals 187/236. -/
theorem cell13_arrivals :
    iter 187 24821657362 = 1 ∧ iter 236 223394916257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24821657362 ↔ P 223394916257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24821657362 ≠ iter k 223394916257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2630: u = 11427 + 2630*32768 = 86191267, B = 49646169874, arrivals 180/191. -/
theorem cell14_arrivals :
    iter 180 49646169874 = 1 ∧ iter 191 446815528865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49646169874 ↔ P 446815528865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49646169874 ≠ iter k 446815528865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2630: u = 27811 + 2630*131072 = 344747171, B = 198574370578, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 198574370578 = 1 ∧ iter 182 1787169335201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198574370578 ↔ P 1787169335201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 116, value 47. -/
theorem cell16_meet : iter 116 198574370578 = iter 116 1787169335201 := by
  decide +kernel
/-- Cell 17 at j = 2630: u = 224419 + 2630*262144 = 689663139, B = 397245968146, arrivals 202/202. -/
theorem cell17_arrivals :
    iter 202 397245968146 = 1 ∧ iter 202 3575213713313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397245968146 ↔ P 3575213713313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 113, value 2225. -/
theorem cell17_meet : iter 113 397245968146 = iter 113 3575213713313 := by
  decide +kernel
/-- Cell 18 at j = 2630: u = 93347 + 2630*524288 = 1378970787, B = 794287173394, arrivals 160/184. -/
theorem cell18_arrivals :
    iter 160 794287173394 = 1 ∧ iter 184 7148584560545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794287173394 ↔ P 7148584560545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 794287173394 = iter 183 7148584560545 := by
  decide +kernel
/-- Cell 28 at j = 2630: u = 409824419 + 2630*452984832 = 1191759932579, B = 686453721165586, arrivals 208/165. -/
theorem cell28_arrivals :
    iter 208 686453721165586 = 1 ∧ iter 165 6178083490490273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686453721165586 ↔ P 6178083490490273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 686453721165586 ≠ iter k 6178083490490273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2630: [1, 2, 3, 4, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6060178 ≠ iter k 54541601 ∧
    iter k 12123154 ≠ iter k 109108385 ∧
    iter k 24244498 ≠ iter k 218200481 ∧
    iter k 48487186 ≠ iter k 436384673 ∧
    iter k 24821657362 ≠ iter k 223394916257 ∧
    iter k 49646169874 ≠ iter k 446815528865 ∧
    iter k 686453721165586 ≠ iter k 6178083490490273 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2630
