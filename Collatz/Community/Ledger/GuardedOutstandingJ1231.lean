set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1231.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1231, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1231 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1231.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1231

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










/-- Cell 0 at j = 1231: u = 0 + 1231*2 = 2462, B = 1418194, arrivals 73/73. -/
theorem cell0_arrivals :
    iter 73 1418194 = 1 ∧ iter 73 12763745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1418194 ↔ P 12763745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 1424. -/
theorem cell0_meet : iter 48 1418194 = iter 48 12763745 := by
  decide +kernel
/-- Cell 1 at j = 1231: u = 1 + 1231*4 = 4925, B = 2836882, arrivals 112/158. -/
theorem cell1_arrivals :
    iter 112 2836882 = 1 ∧ iter 158 25531937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2836882 ↔ P 25531937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 2836882 = iter 157 25531937 := by
  decide +kernel
/-- Cell 2 at j = 1231: u = 7 + 1231*8 = 9855, B = 5676562, arrivals 132/102. -/
theorem cell2_arrivals :
    iter 132 5676562 = 1 ∧ iter 102 51089057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5676562 ↔ P 51089057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 5676562 = iter 131 51089057 := by
  decide +kernel
/-- Cell 3 at j = 1231: u = 11 + 1231*16 = 19707, B = 11351314, arrivals 160/103. -/
theorem cell3_arrivals :
    iter 160 11351314 = 1 ∧ iter 103 102161825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11351314 ↔ P 102161825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11351314 ≠ iter k 102161825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1231: u = 19 + 1231*32 = 39411, B = 22700818, arrivals 104/161. -/
theorem cell4_arrivals :
    iter 104 22700818 = 1 ∧ iter 161 204307361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22700818 ↔ P 204307361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22700818 ≠ iter k 204307361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1231: u = 3 + 1231*64 = 78787, B = 45381394, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 45381394 = 1 ∧ iter 108 408432545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45381394 ↔ P 408432545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 2302625. -/
theorem cell5_meet : iter 36 45381394 = iter 36 408432545 := by
  decide +kernel
/-- Cell 6 at j = 1231: u = 99 + 1231*128 = 157667, B = 90816274, arrivals 182/136. -/
theorem cell6_arrivals :
    iter 182 90816274 = 1 ∧ iter 136 817346465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90816274 ↔ P 817346465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 90816274 = iter 181 817346465 := by
  decide +kernel
/-- Cell 7 at j = 1231: u = 35 + 1231*256 = 315171, B = 181538578, arrivals 229/229. -/
theorem cell7_arrivals :
    iter 229 181538578 = 1 ∧ iter 229 1633847201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181538578 ↔ P 1633847201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 40892303. -/
theorem cell7_meet : iter 18 181538578 = iter 18 1633847201 := by
  decide +kernel
/-- Cell 8 at j = 1231: u = 419 + 1231*512 = 630691, B = 363278098, arrivals 160/203. -/
theorem cell8_arrivals :
    iter 160 363278098 = 1 ∧ iter 203 3269502881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363278098 ↔ P 3269502881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 363278098 ≠ iter k 3269502881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1231: u = 675 + 1231*1024 = 1261219, B = 726462226, arrivals 204/109. -/
theorem cell9_arrivals :
    iter 204 726462226 = 1 ∧ iter 109 6538160033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726462226 ↔ P 6538160033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 726462226 ≠ iter k 6538160033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1231: u = 163 + 1231*2048 = 2521251, B = 1452240658, arrivals 83/178. -/
theorem cell10_arrivals :
    iter 83 1452240658 = 1 ∧ iter 178 13070165921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1452240658 ↔ P 13070165921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1452240658 ≠ iter k 13070165921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1231: u = 1187 + 1231*4096 = 5043363, B = 2904977170, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 2904977170 = 1 ∧ iter 168 26144794529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2904977170 ↔ P 26144794529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 287885. -/
theorem cell11_meet : iter 45 2904977170 = iter 45 26144794529 := by
  decide +kernel
/-- Cell 12 at j = 1231: u = 7331 + 1231*8192 = 10091683, B = 5812809490, arrivals 188/188. -/
theorem cell12_arrivals :
    iter 188 5812809490 = 1 ∧ iter 188 52315285409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5812809490 ↔ P 52315285409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 54, value 820199. -/
theorem cell12_meet : iter 54 5812809490 = iter 54 52315285409 := by
  decide +kernel
/-- Cell 13 at j = 1231: u = 3235 + 1231*16384 = 20171939, B = 11619036946, arrivals 143/265. -/
theorem cell13_arrivals :
    iter 143 11619036946 = 1 ∧ iter 265 104571332513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11619036946 ↔ P 104571332513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 264, value 2. -/
theorem cell13_meet : iter 264 11619036946 = iter 264 104571332513 := by
  decide +kernel
/-- Cell 14 at j = 1231: u = 11427 + 1231*32768 = 40348835, B = 23240929042, arrivals 117/228. -/
theorem cell14_arrivals :
    iter 117 23240929042 = 1 ∧ iter 228 209168361377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23240929042 ↔ P 209168361377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23240929042 ≠ iter k 209168361377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1231: u = 27811 + 1231*131072 = 161377443, B = 92953407250, arrivals 119/173. -/
theorem cell16_arrivals :
    iter 119 92953407250 = 1 ∧ iter 173 836580665249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92953407250 ↔ P 836580665249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 92953407250 = iter 172 836580665249 := by
  decide +kernel
/-- Cell 17 at j = 1231: u = 224419 + 1231*262144 = 322923683, B = 186004041490, arrivals 120/239. -/
theorem cell17_arrivals :
    iter 120 186004041490 = 1 ∧ iter 239 1674036373409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186004041490 ↔ P 1674036373409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 186004041490 ≠ iter k 1674036373409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1231: u = 93347 + 1231*524288 = 645491875, B = 371803320082, arrivals 156/259. -/
theorem cell18_arrivals :
    iter 156 371803320082 = 1 ∧ iter 259 3346229880737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371803320082 ↔ P 3346229880737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 371803320082 ≠ iter k 3346229880737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1231: u = 409824419 + 1231*452984832 = 558034152611, B = 321427671904018, arrivals 259/245. -/
theorem cell28_arrivals :
    iter 259 321427671904018 = 1 ∧ iter 245 2892849047136161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321427671904018 ↔ P 2892849047136161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 321427671904018 = iter 258 2892849047136161 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1231: [3, 4, 8, 9, 10, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11351314 ≠ iter k 102161825 ∧
    iter k 22700818 ≠ iter k 204307361 ∧
    iter k 363278098 ≠ iter k 3269502881 ∧
    iter k 726462226 ≠ iter k 6538160033 ∧
    iter k 1452240658 ≠ iter k 13070165921 ∧
    iter k 23240929042 ≠ iter k 209168361377 ∧
    iter k 186004041490 ≠ iter k 1674036373409 ∧
    iter k 371803320082 ≠ iter k 3346229880737 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1231
