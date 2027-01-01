set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2349.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2349, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2349 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2349.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2349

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










/-- Cell 0 at j = 2349: u = 0 + 2349*2 = 4698, B = 2706130, arrivals 150/188. -/
theorem cell0_arrivals :
    iter 150 2706130 = 1 ∧ iter 188 24355169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2706130 ↔ P 24355169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 187, value 2. -/
theorem cell0_meet : iter 187 2706130 = iter 187 24355169 := by
  decide +kernel
/-- Cell 1 at j = 2349: u = 1 + 2349*4 = 9397, B = 5412754, arrivals 151/178. -/
theorem cell1_arrivals :
    iter 151 5412754 = 1 ∧ iter 178 48714785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5412754 ↔ P 48714785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5412754 ≠ iter k 48714785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2349: u = 7 + 2349*8 = 18799, B = 10828306, arrivals 117/152. -/
theorem cell2_arrivals :
    iter 117 10828306 = 1 ∧ iter 152 97454753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10828306 ↔ P 97454753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10828306 ≠ iter k 97454753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2349: u = 11 + 2349*16 = 37595, B = 21654802, arrivals 115/161. -/
theorem cell3_arrivals :
    iter 115 21654802 = 1 ∧ iter 161 194893217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21654802 ↔ P 194893217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 21654802 = iter 160 194893217 := by
  decide +kernel
/-- Cell 4 at j = 2349: u = 19 + 2349*32 = 75187, B = 43307794, arrivals 154/135. -/
theorem cell4_arrivals :
    iter 154 43307794 = 1 ∧ iter 135 389770145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43307794 ↔ P 389770145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43307794 ≠ iter k 389770145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2349: u = 3 + 2349*64 = 150339, B = 86595346, arrivals 193/193. -/
theorem cell5_arrivals :
    iter 193 86595346 = 1 ∧ iter 193 779358113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86595346 ↔ P 779358113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 1464599. -/
theorem cell5_meet : iter 36 86595346 = iter 36 779358113 := by
  decide +kernel
/-- Cell 6 at j = 2349: u = 99 + 2349*128 = 300771, B = 173244178, arrivals 175/175. -/
theorem cell6_arrivals :
    iter 175 173244178 = 1 ∧ iter 175 1559197601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173244178 ↔ P 1559197601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 117470. -/
theorem cell6_meet : iter 66 173244178 = iter 66 1559197601 := by
  decide +kernel
/-- Cell 7 at j = 2349: u = 35 + 2349*256 = 601379, B = 346394386, arrivals 176/157. -/
theorem cell7_arrivals :
    iter 176 346394386 = 1 ∧ iter 157 3117549473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346394386 ↔ P 3117549473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 346394386 ≠ iter k 3117549473 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2349: u = 419 + 2349*512 = 1203107, B = 692989714, arrivals 158/234. -/
theorem cell8_arrivals :
    iter 158 692989714 = 1 ∧ iter 234 6236907425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692989714 ↔ P 6236907425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 233, value 2. -/
theorem cell8_meet : iter 233 692989714 = iter 233 6236907425 := by
  decide +kernel
/-- Cell 9 at j = 2349: u = 675 + 2349*1024 = 2406051, B = 1385885458, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1385885458 = 1 ∧ iter 94 12472969121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1385885458 ↔ P 12472969121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 3086705. -/
theorem cell9_meet : iter 31 1385885458 = iter 31 12472969121 := by
  decide +kernel
/-- Cell 10 at j = 2349: u = 163 + 2349*2048 = 4810915, B = 2771087122, arrivals 171/171. -/
theorem cell10_arrivals :
    iter 171 2771087122 = 1 ∧ iter 171 24939784097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2771087122 ↔ P 24939784097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 5938400. -/
theorem cell10_meet : iter 58 2771087122 = iter 58 24939784097 := by
  decide +kernel
/-- Cell 11 at j = 2349: u = 1187 + 2349*4096 = 9622691, B = 5542670098, arrivals 180/188. -/
theorem cell11_arrivals :
    iter 180 5542670098 = 1 ∧ iter 188 49884030881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5542670098 ↔ P 49884030881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 5542670098 = iter 187 49884030881 := by
  decide +kernel
/-- Cell 12 at j = 2349: u = 7331 + 2349*8192 = 19250339, B = 11088195346, arrivals 124/246. -/
theorem cell12_arrivals :
    iter 124 11088195346 = 1 ∧ iter 246 99793758113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11088195346 ↔ P 99793758113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 245, value 2. -/
theorem cell12_meet : iter 245 11088195346 = iter 245 99793758113 := by
  decide +kernel
/-- Cell 13 at j = 2349: u = 3235 + 2349*16384 = 38489251, B = 22169808658, arrivals 144/128. -/
theorem cell13_arrivals :
    iter 144 22169808658 = 1 ∧ iter 128 199528277921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22169808658 ↔ P 199528277921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 22169808658 = iter 143 199528277921 := by
  decide +kernel
/-- Cell 14 at j = 2349: u = 11427 + 2349*32768 = 76983459, B = 44342472466, arrivals 183/175. -/
theorem cell14_arrivals :
    iter 183 44342472466 = 1 ∧ iter 175 399082252193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44342472466 ↔ P 399082252193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 44342472466 = iter 182 399082252193 := by
  decide +kernel
/-- Cell 16 at j = 2349: u = 27811 + 2349*131072 = 307915939, B = 177359580946, arrivals 204/204. -/
theorem cell16_arrivals :
    iter 204 177359580946 = 1 ∧ iter 204 1596236228513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177359580946 ↔ P 1596236228513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 18769331. -/
theorem cell16_meet : iter 56 177359580946 = iter 56 1596236228513 := by
  decide +kernel
/-- Cell 17 at j = 2349: u = 224419 + 2349*262144 = 616000675, B = 354816388882, arrivals 186/186. -/
theorem cell17_arrivals :
    iter 186 354816388882 = 1 ∧ iter 186 3193347499937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354816388882 ↔ P 3193347499937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 234947. -/
theorem cell17_meet : iter 76 354816388882 = iter 76 3193347499937 := by
  decide +kernel
/-- Cell 18 at j = 2349: u = 93347 + 2349*524288 = 1231645859, B = 709428014866, arrivals 176/195. -/
theorem cell18_arrivals :
    iter 176 709428014866 = 1 ∧ iter 195 6384852133793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709428014866 ↔ P 6384852133793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 709428014866 ≠ iter k 6384852133793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2349: u = 409824419 + 2349*452984832 = 1064471194787, B = 613135408197394, arrivals 276/276. -/
theorem cell28_arrivals :
    iter 276 613135408197394 = 1 ∧ iter 276 5518218673776545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613135408197394 ↔ P 5518218673776545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 115, value 858332. -/
theorem cell28_meet : iter 115 613135408197394 = iter 115 5518218673776545 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2349: [1, 2, 4, 7, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5412754 ≠ iter k 48714785 ∧
    iter k 10828306 ≠ iter k 97454753 ∧
    iter k 43307794 ≠ iter k 389770145 ∧
    iter k 346394386 ≠ iter k 3117549473 ∧
    iter k 709428014866 ≠ iter k 6384852133793 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2349
