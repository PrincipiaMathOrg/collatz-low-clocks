set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3692.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3692, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3692 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3692.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3692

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










/-- Cell 0 at j = 3692: u = 0 + 3692*2 = 7384, B = 4253266, arrivals 157/168. -/
theorem cell0_arrivals :
    iter 157 4253266 = 1 ∧ iter 168 38279393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4253266 ↔ P 38279393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4253266 ≠ iter k 38279393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3692: u = 1 + 3692*4 = 14769, B = 8507026, arrivals 74/153. -/
theorem cell1_arrivals :
    iter 74 8507026 = 1 ∧ iter 153 76563233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8507026 ↔ P 76563233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8507026 ≠ iter k 76563233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3692: u = 7 + 3692*8 = 29543, B = 17016850, arrivals 94/140. -/
theorem cell2_arrivals :
    iter 94 17016850 = 1 ∧ iter 140 153151649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17016850 ↔ P 153151649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17016850 = iter 139 153151649 := by
  decide +kernel
/-- Cell 3 at j = 3692: u = 11 + 3692*16 = 59083, B = 34031890, arrivals 225/236. -/
theorem cell3_arrivals :
    iter 225 34031890 = 1 ∧ iter 236 306287009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34031890 ↔ P 306287009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34031890 ≠ iter k 306287009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3692: u = 19 + 3692*32 = 118163, B = 68061970, arrivals 172/161. -/
theorem cell4_arrivals :
    iter 172 68061970 = 1 ∧ iter 161 612557729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68061970 ↔ P 612557729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68061970 ≠ iter k 612557729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3692: u = 3 + 3692*64 = 236291, B = 136103698, arrivals 157/162. -/
theorem cell5_arrivals :
    iter 157 136103698 = 1 ∧ iter 162 1224933281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136103698 ↔ P 1224933281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136103698 ≠ iter k 1224933281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3692: u = 99 + 3692*128 = 472675, B = 272260882, arrivals 228/174. -/
theorem cell6_arrivals :
    iter 228 272260882 = 1 ∧ iter 174 2450347937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272260882 ↔ P 2450347937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 227, value 2. -/
theorem cell6_meet : iter 227 272260882 = iter 227 2450347937 := by
  decide +kernel
/-- Cell 7 at j = 3692: u = 35 + 3692*256 = 945187, B = 544427794, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 544427794 = 1 ∧ iter 145 4899850145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544427794 ↔ P 4899850145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54504254. -/
theorem cell7_meet : iter 16 544427794 = iter 16 4899850145 := by
  decide +kernel
/-- Cell 8 at j = 3692: u = 419 + 3692*512 = 1890723, B = 1089056530, arrivals 230/111. -/
theorem cell8_arrivals :
    iter 230 1089056530 = 1 ∧ iter 111 9801508769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089056530 ↔ P 9801508769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1089056530 ≠ iter k 9801508769 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3692: u = 675 + 3692*1024 = 3781283, B = 2178019090, arrivals 147/185. -/
theorem cell9_arrivals :
    iter 147 2178019090 = 1 ∧ iter 185 19602171809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2178019090 ↔ P 19602171809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 2178019090 = iter 184 19602171809 := by
  decide +kernel
/-- Cell 10 at j = 3692: u = 163 + 3692*2048 = 7561379, B = 4355354386, arrivals 102/148. -/
theorem cell10_arrivals :
    iter 102 4355354386 = 1 ∧ iter 148 39198189473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4355354386 ↔ P 39198189473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4355354386 = iter 147 39198189473 := by
  decide +kernel
/-- Cell 11 at j = 3692: u = 1187 + 3692*4096 = 15123619, B = 8711204626, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8711204626 = 1 ∧ iter 187 78400841633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8711204626 ↔ P 78400841633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 14551481. -/
theorem cell11_meet : iter 33 8711204626 = iter 33 78400841633 := by
  decide +kernel
/-- Cell 12 at j = 3692: u = 7331 + 3692*8192 = 30252195, B = 17425264402, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 17425264402 = 1 ∧ iter 169 156827379617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17425264402 ↔ P 156827379617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 20. -/
theorem cell12_meet : iter 163 17425264402 = iter 163 156827379617 := by
  decide +kernel
/-- Cell 13 at j = 3692: u = 3235 + 3692*16384 = 60492963, B = 34843946770, arrivals 116/181. -/
theorem cell13_arrivals :
    iter 116 34843946770 = 1 ∧ iter 181 313595520929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34843946770 ↔ P 313595520929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34843946770 ≠ iter k 313595520929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3692: u = 11427 + 3692*32768 = 120990883, B = 69690748690, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 69690748690 = 1 ∧ iter 152 627216738209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69690748690 ↔ P 627216738209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 121, value 371. -/
theorem cell14_meet : iter 121 69690748690 = iter 121 627216738209 := by
  decide +kernel
/-- Cell 16 at j = 3692: u = 27811 + 3692*131072 = 483945635, B = 278752685842, arrivals 200/173. -/
theorem cell16_arrivals :
    iter 200 278752685842 = 1 ∧ iter 173 2508774172577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278752685842 ↔ P 2508774172577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 278752685842 ≠ iter k 2508774172577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3692: u = 224419 + 3692*262144 = 968060067, B = 557602598674, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 557602598674 = 1 ∧ iter 193 5018423388065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557602598674 ↔ P 5018423388065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 112, value 695. -/
theorem cell17_meet : iter 112 557602598674 = iter 112 5018423388065 := by
  decide +kernel
/-- Cell 18 at j = 3692: u = 93347 + 3692*524288 = 1935764643, B = 1115000434450, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 1115000434450 = 1 ∧ iter 194 10035003910049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115000434450 ↔ P 10035003910049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 88, value 394211. -/
theorem cell18_meet : iter 88 1115000434450 = iter 88 10035003910049 := by
  decide +kernel
/-- Cell 28 at j = 3692: u = 409824419 + 3692*452984832 = 1672829824163, B = 963549978717970, arrivals 161/237. -/
theorem cell28_arrivals :
    iter 161 963549978717970 = 1 ∧ iter 237 8671949808461729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963549978717970 ↔ P 8671949808461729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 963549978717970 = iter 236 8671949808461729 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3692: [0, 1, 3, 4, 5, 8, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4253266 ≠ iter k 38279393 ∧
    iter k 8507026 ≠ iter k 76563233 ∧
    iter k 34031890 ≠ iter k 306287009 ∧
    iter k 68061970 ≠ iter k 612557729 ∧
    iter k 136103698 ≠ iter k 1224933281 ∧
    iter k 1089056530 ≠ iter k 9801508769 ∧
    iter k 34843946770 ≠ iter k 313595520929 ∧
    iter k 278752685842 ≠ iter k 2508774172577 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3692
