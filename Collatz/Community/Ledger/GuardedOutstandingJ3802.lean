set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3802.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3802, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3802 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3802.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3802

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










/-- Cell 0 at j = 3802: u = 0 + 3802*2 = 7604, B = 4379986, arrivals 114/130. -/
theorem cell0_arrivals :
    iter 114 4379986 = 1 ∧ iter 130 39419873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4379986 ↔ P 39419873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4379986 = iter 129 39419873 := by
  decide +kernel
/-- Cell 1 at j = 3802: u = 1 + 3802*4 = 15209, B = 8760466, arrivals 63/131. -/
theorem cell1_arrivals :
    iter 63 8760466 = 1 ∧ iter 131 78844193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8760466 ↔ P 78844193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8760466 = iter 130 78844193 := by
  decide +kernel
/-- Cell 2 at j = 3802: u = 7 + 3802*8 = 30423, B = 17523730, arrivals 48/178. -/
theorem cell2_arrivals :
    iter 48 17523730 = 1 ∧ iter 178 157713569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17523730 ↔ P 157713569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 17523730 = iter 177 157713569 := by
  decide +kernel
/-- Cell 3 at j = 3802: u = 11 + 3802*16 = 60843, B = 35045650, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 35045650 = 1 ∧ iter 133 315410849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35045650 ↔ P 315410849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 58, value 225308. -/
theorem cell3_meet : iter 58 35045650 = iter 58 315410849 := by
  decide +kernel
/-- Cell 4 at j = 3802: u = 19 + 3802*32 = 121683, B = 70089490, arrivals 115/123. -/
theorem cell4_arrivals :
    iter 115 70089490 = 1 ∧ iter 123 630805409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70089490 ↔ P 630805409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 70089490 = iter 122 630805409 := by
  decide +kernel
/-- Cell 5 at j = 3802: u = 3 + 3802*64 = 243331, B = 140158738, arrivals 208/143. -/
theorem cell5_arrivals :
    iter 208 140158738 = 1 ∧ iter 143 1261428641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140158738 ↔ P 1261428641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140158738 ≠ iter k 1261428641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3802: u = 99 + 3802*128 = 486755, B = 280370962, arrivals 106/182. -/
theorem cell6_arrivals :
    iter 106 280370962 = 1 ∧ iter 182 2523338657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280370962 ↔ P 2523338657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 280370962 = iter 181 2523338657 := by
  decide +kernel
/-- Cell 7 at j = 3802: u = 35 + 3802*256 = 973347, B = 560647954, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 560647954 = 1 ∧ iter 80 5045831585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560647954 ↔ P 5045831585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 45, value 166682. -/
theorem cell7_meet : iter 45 560647954 = iter 45 5045831585 := by
  decide +kernel
/-- Cell 8 at j = 3802: u = 419 + 3802*512 = 1947043, B = 1121496850, arrivals 138/122. -/
theorem cell8_arrivals :
    iter 138 1121496850 = 1 ∧ iter 122 10093471649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121496850 ↔ P 10093471649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 1121496850 = iter 137 10093471649 := by
  decide +kernel
/-- Cell 9 at j = 3802: u = 675 + 3802*1024 = 3893923, B = 2242899730, arrivals 223/204. -/
theorem cell9_arrivals :
    iter 223 2242899730 = 1 ∧ iter 204 20186097569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2242899730 ↔ P 20186097569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2242899730 ≠ iter k 20186097569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3802: u = 163 + 3802*2048 = 7786659, B = 4485115666, arrivals 148/213. -/
theorem cell10_arrivals :
    iter 148 4485115666 = 1 ∧ iter 213 40366040993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4485115666 ↔ P 40366040993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4485115666 ≠ iter k 40366040993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3802: u = 1187 + 3802*4096 = 15574179, B = 8970727186, arrivals 195/141. -/
theorem cell11_arrivals :
    iter 195 8970727186 = 1 ∧ iter 141 80736544673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8970727186 ↔ P 80736544673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 8970727186 = iter 194 80736544673 := by
  decide +kernel
/-- Cell 12 at j = 3802: u = 7331 + 3802*8192 = 31153315, B = 17944309522, arrivals 112/188. -/
theorem cell12_arrivals :
    iter 112 17944309522 = 1 ∧ iter 188 161498785697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17944309522 ↔ P 161498785697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 17944309522 = iter 187 161498785697 := by
  decide +kernel
/-- Cell 13 at j = 3802: u = 3235 + 3802*16384 = 62295203, B = 35882037010, arrivals 216/143. -/
theorem cell13_arrivals :
    iter 216 35882037010 = 1 ∧ iter 143 322938333089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35882037010 ↔ P 322938333089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35882037010 ≠ iter k 322938333089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3802: u = 11427 + 3802*32768 = 124595363, B = 71766929170, arrivals 133/144. -/
theorem cell14_arrivals :
    iter 133 71766929170 = 1 ∧ iter 144 645902362529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71766929170 ↔ P 645902362529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71766929170 ≠ iter k 645902362529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3802: u = 27811 + 3802*131072 = 498363555, B = 287057407762, arrivals 219/165. -/
theorem cell16_arrivals :
    iter 219 287057407762 = 1 ∧ iter 165 2583516669857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287057407762 ↔ P 2583516669857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 287057407762 = iter 218 2583516669857 := by
  decide +kernel
/-- Cell 17 at j = 3802: u = 224419 + 3802*262144 = 996895907, B = 574212042514, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 574212042514 = 1 ∧ iter 193 5167908382625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574212042514 ↔ P 5167908382625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 100, value 108398. -/
theorem cell17_meet : iter 100 574212042514 = iter 100 5167908382625 := by
  decide +kernel
/-- Cell 18 at j = 3802: u = 93347 + 3802*524288 = 1993436323, B = 1148219322130, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 1148219322130 = 1 ∧ iter 221 10333973899169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148219322130 ↔ P 10333973899169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 47. -/
theorem cell18_meet : iter 155 1148219322130 = iter 155 10333973899169 := by
  decide +kernel
/-- Cell 28 at j = 3802: u = 409824419 + 3802*452984832 = 1722658155683, B = 992251097673490, arrivals 226/188. -/
theorem cell28_arrivals :
    iter 226 992251097673490 = 1 ∧ iter 188 8930259879061409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992251097673490 ↔ P 8930259879061409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 992251097673490 = iter 225 8930259879061409 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3802: [5, 9, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 140158738 ≠ iter k 1261428641 ∧
    iter k 2242899730 ≠ iter k 20186097569 ∧
    iter k 4485115666 ≠ iter k 40366040993 ∧
    iter k 35882037010 ≠ iter k 322938333089 ∧
    iter k 71766929170 ≠ iter k 645902362529 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3802
