set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3724.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3724, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3724 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3724.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3724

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










/-- Cell 0 at j = 3724: u = 0 + 3724*2 = 7448, B = 4290130, arrivals 138/92. -/
theorem cell0_arrivals :
    iter 138 4290130 = 1 ∧ iter 92 38611169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4290130 ↔ P 38611169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4290130 = iter 137 38611169 := by
  decide +kernel
/-- Cell 1 at j = 3724: u = 1 + 3724*4 = 14897, B = 8580754, arrivals 158/158. -/
theorem cell1_arrivals :
    iter 158 8580754 = 1 ∧ iter 158 77226785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8580754 ↔ P 77226785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 47. -/
theorem cell1_meet : iter 92 8580754 = iter 92 77226785 := by
  decide +kernel
/-- Cell 2 at j = 3724: u = 7 + 3724*8 = 29799, B = 17164306, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 17164306 = 1 ∧ iter 121 154478753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17164306 ↔ P 154478753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 458750. -/
theorem cell2_meet : iter 29 17164306 = iter 29 154478753 := by
  decide +kernel
/-- Cell 3 at j = 3724: u = 11 + 3724*16 = 59595, B = 34326802, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 34326802 = 1 ∧ iter 160 308941217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34326802 ↔ P 308941217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 83, value 389. -/
theorem cell3_meet : iter 83 34326802 = iter 83 308941217 := by
  decide +kernel
/-- Cell 4 at j = 3724: u = 19 + 3724*32 = 119187, B = 68651794, arrivals 161/161. -/
theorem cell4_arrivals :
    iter 161 68651794 = 1 ∧ iter 161 617866145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68651794 ↔ P 617866145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 724880. -/
theorem cell4_meet : iter 24 68651794 = iter 24 617866145 := by
  decide +kernel
/-- Cell 5 at j = 3724: u = 3 + 3724*64 = 238339, B = 137283346, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 137283346 = 1 ∧ iter 97 1235550113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137283346 ↔ P 1235550113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 2899091. -/
theorem cell5_meet : iter 23 137283346 = iter 23 1235550113 := by
  decide +kernel
/-- Cell 6 at j = 3724: u = 99 + 3724*128 = 476771, B = 274620178, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 274620178 = 1 ∧ iter 163 2471581601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274620178 ↔ P 2471581601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 15464828. -/
theorem cell6_meet : iter 20 274620178 = iter 20 2471581601 := by
  decide +kernel
/-- Cell 7 at j = 3724: u = 35 + 3724*256 = 953379, B = 549146386, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 549146386 = 1 ∧ iter 99 4942317473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549146386 ↔ P 4942317473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54976646. -/
theorem cell7_meet : iter 16 549146386 = iter 16 4942317473 := by
  decide +kernel
/-- Cell 8 at j = 3724: u = 419 + 3724*512 = 1907107, B = 1098493714, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1098493714 = 1 ∧ iter 165 9886443425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098493714 ↔ P 9886443425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 290297. -/
theorem cell8_meet : iter 42 1098493714 = iter 42 9886443425 := by
  decide +kernel
/-- Cell 9 at j = 3724: u = 675 + 3724*1024 = 3814051, B = 2196893458, arrivals 147/204. -/
theorem cell9_arrivals :
    iter 147 2196893458 = 1 ∧ iter 204 19772041121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2196893458 ↔ P 19772041121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2196893458 ≠ iter k 19772041121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3724: u = 163 + 3724*2048 = 7626915, B = 4393103122, arrivals 110/102. -/
theorem cell10_arrivals :
    iter 110 4393103122 = 1 ∧ iter 102 39537928097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4393103122 ↔ P 39537928097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 2. -/
theorem cell10_meet : iter 109 4393103122 = iter 109 39537928097 := by
  decide +kernel
/-- Cell 11 at j = 3724: u = 1187 + 3724*4096 = 15254691, B = 8786702098, arrivals 206/206. -/
theorem cell11_arrivals :
    iter 206 8786702098 = 1 ∧ iter 206 79080318881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8786702098 ↔ P 79080318881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 126, value 9578. -/
theorem cell11_meet : iter 126 8786702098 = iter 126 79080318881 := by
  decide +kernel
/-- Cell 12 at j = 3724: u = 7331 + 3724*8192 = 30514339, B = 17576259346, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 17576259346 = 1 ∧ iter 169 158186334113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17576259346 ↔ P 158186334113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 84, value 3683. -/
theorem cell12_meet : iter 84 17576259346 = iter 84 158186334113 := by
  decide +kernel
/-- Cell 13 at j = 3724: u = 3235 + 3724*16384 = 61017251, B = 35145936658, arrivals 197/273. -/
theorem cell13_arrivals :
    iter 197 35145936658 = 1 ∧ iter 273 316313429921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35145936658 ↔ P 316313429921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 35145936658 = iter 272 316313429921 := by
  decide +kernel
/-- Cell 14 at j = 3724: u = 11427 + 3724*32768 = 122039459, B = 70294728466, arrivals 236/293. -/
theorem cell14_arrivals :
    iter 236 70294728466 = 1 ∧ iter 293 632652556193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70294728466 ↔ P 632652556193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70294728466 ≠ iter k 632652556193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3724: u = 27811 + 3724*131072 = 488139939, B = 281168604946, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 281168604946 = 1 ∧ iter 173 2530517444513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281168604946 ↔ P 2530517444513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 792573545. -/
theorem cell16_meet : iter 37 281168604946 = iter 37 2530517444513 := by
  decide +kernel
/-- Cell 17 at j = 3724: u = 224419 + 3724*262144 = 976448675, B = 562434436882, arrivals 174/231. -/
theorem cell17_arrivals :
    iter 174 562434436882 = 1 ∧ iter 231 5061909931937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562434436882 ↔ P 5061909931937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 562434436882 ≠ iter k 5061909931937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3724: u = 93347 + 3724*524288 = 1952541859, B = 1124664110866, arrivals 156/202. -/
theorem cell18_arrivals :
    iter 156 1124664110866 = 1 ∧ iter 202 10121976997793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124664110866 ↔ P 10121976997793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1124664110866 = iter 201 10121976997793 := by
  decide +kernel
/-- Cell 28 at j = 3724: u = 409824419 + 3724*452984832 = 1687325338787, B = 971899395141394, arrivals 164/264. -/
theorem cell28_arrivals :
    iter 164 971899395141394 = 1 ∧ iter 264 8747094556272545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971899395141394 ↔ P 8747094556272545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 971899395141394 = iter 263 8747094556272545 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3724: [9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2196893458 ≠ iter k 19772041121 ∧
    iter k 70294728466 ≠ iter k 632652556193 ∧
    iter k 562434436882 ≠ iter k 5061909931937 :=
  ⟨cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3724
