set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1995.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1995, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1995 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1995.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1995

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










/-- Cell 0 at j = 1995: u = 0 + 1995*2 = 3990, B = 2298322, arrivals 107/156. -/
theorem cell0_arrivals :
    iter 107 2298322 = 1 ∧ iter 156 20684897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2298322 ↔ P 20684897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2298322 ≠ iter k 20684897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1995: u = 1 + 1995*4 = 7981, B = 4597138, arrivals 146/108. -/
theorem cell1_arrivals :
    iter 146 4597138 = 1 ∧ iter 108 41374241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4597138 ↔ P 41374241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4597138 = iter 145 41374241 := by
  decide +kernel
/-- Cell 2 at j = 1995: u = 7 + 1995*8 = 15967, B = 9197074, arrivals 109/185. -/
theorem cell2_arrivals :
    iter 109 9197074 = 1 ∧ iter 185 82773665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9197074 ↔ P 82773665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 184, value 2. -/
theorem cell2_meet : iter 184 9197074 = iter 184 82773665 := by
  decide +kernel
/-- Cell 3 at j = 1995: u = 11 + 1995*16 = 31931, B = 18392338, arrivals 186/186. -/
theorem cell3_arrivals :
    iter 186 18392338 = 1 ∧ iter 186 165531041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18392338 ↔ P 165531041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 182. -/
theorem cell3_meet : iter 126 18392338 = iter 126 165531041 := by
  decide +kernel
/-- Cell 4 at j = 1995: u = 19 + 1995*32 = 63859, B = 36782866, arrivals 76/111. -/
theorem cell4_arrivals :
    iter 76 36782866 = 1 ∧ iter 111 331045793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36782866 ↔ P 331045793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36782866 ≠ iter k 331045793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1995: u = 3 + 1995*64 = 127683, B = 73545490, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 73545490 = 1 ∧ iter 112 661909409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73545490 ↔ P 661909409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 196787. -/
theorem cell5_meet : iter 45 73545490 = iter 45 661909409 := by
  decide +kernel
/-- Cell 6 at j = 1995: u = 99 + 1995*128 = 255459, B = 147144466, arrivals 189/197. -/
theorem cell6_arrivals :
    iter 189 147144466 = 1 ∧ iter 197 1324300193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147144466 ↔ P 1324300193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 196, value 2. -/
theorem cell6_meet : iter 196 147144466 = iter 196 1324300193 := by
  decide +kernel
/-- Cell 7 at j = 1995: u = 35 + 1995*256 = 510755, B = 294194962, arrivals 282/282. -/
theorem cell7_arrivals :
    iter 282 294194962 = 1 ∧ iter 282 2647754657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294194962 ↔ P 2647754657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 1662059. -/
theorem cell7_meet : iter 120 294194962 = iter 120 2647754657 := by
  decide +kernel
/-- Cell 8 at j = 1995: u = 419 + 1995*512 = 1021859, B = 588590866, arrivals 191/191. -/
theorem cell8_arrivals :
    iter 191 588590866 = 1 ∧ iter 191 5297317793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588590866 ↔ P 5297317793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 98, value 1334. -/
theorem cell8_meet : iter 98 588590866 = iter 98 5297317793 := by
  decide +kernel
/-- Cell 9 at j = 1995: u = 675 + 1995*1024 = 2043555, B = 1177087762, arrivals 154/200. -/
theorem cell9_arrivals :
    iter 154 1177087762 = 1 ∧ iter 200 10593789857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177087762 ↔ P 10593789857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 199, value 2. -/
theorem cell9_meet : iter 199 1177087762 = iter 199 10593789857 := by
  decide +kernel
/-- Cell 10 at j = 1995: u = 163 + 1995*2048 = 4085923, B = 2353491730, arrivals 220/117. -/
theorem cell10_arrivals :
    iter 220 2353491730 = 1 ∧ iter 117 21181425569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2353491730 ↔ P 21181425569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2353491730 ≠ iter k 21181425569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1995: u = 1187 + 1995*4096 = 8172707, B = 4707479314, arrivals 164/240. -/
theorem cell11_arrivals :
    iter 164 4707479314 = 1 ∧ iter 240 42367313825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4707479314 ↔ P 42367313825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 239, value 2. -/
theorem cell11_meet : iter 239 4707479314 = iter 239 42367313825 := by
  decide +kernel
/-- Cell 12 at j = 1995: u = 7331 + 1995*8192 = 16350371, B = 9417813778, arrivals 195/241. -/
theorem cell12_arrivals :
    iter 195 9417813778 = 1 ∧ iter 241 84760324001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9417813778 ↔ P 84760324001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 240, value 2. -/
theorem cell12_meet : iter 240 9417813778 = iter 240 84760324001 := by
  decide +kernel
/-- Cell 13 at j = 1995: u = 3235 + 1995*16384 = 32689315, B = 18829045522, arrivals 120/234. -/
theorem cell13_arrivals :
    iter 120 18829045522 = 1 ∧ iter 234 169461409697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18829045522 ↔ P 169461409697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 233, value 2. -/
theorem cell13_meet : iter 233 18829045522 = iter 233 169461409697 := by
  decide +kernel
/-- Cell 14 at j = 1995: u = 11427 + 1995*32768 = 65383587, B = 37660946194, arrivals 159/140. -/
theorem cell14_arrivals :
    iter 159 37660946194 = 1 ∧ iter 140 338948515745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37660946194 ↔ P 338948515745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37660946194 ≠ iter k 338948515745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1995: u = 27811 + 1995*131072 = 261516451, B = 150633475858, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 150633475858 = 1 ∧ iter 142 1355701282721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150633475858 ↔ P 1355701282721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 70768991. -/
theorem cell16_meet : iter 38 150633475858 = iter 38 1355701282721 := by
  decide +kernel
/-- Cell 17 at j = 1995: u = 224419 + 1995*262144 = 523201699, B = 301364178706, arrivals 143/143. -/
theorem cell17_arrivals :
    iter 143 301364178706 = 1 ∧ iter 143 2712277608353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301364178706 ↔ P 2712277608353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 31892294. -/
theorem cell17_meet : iter 56 301364178706 = iter 56 2712277608353 := by
  decide +kernel
/-- Cell 18 at j = 1995: u = 93347 + 1995*524288 = 1046047907, B = 602523594514, arrivals 247/228. -/
theorem cell18_arrivals :
    iter 247 602523594514 = 1 ∧ iter 228 5422712350625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602523594514 ↔ P 5422712350625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 602523594514 ≠ iter k 5422712350625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1995: u = 409824419 + 1995*452984832 = 904114564259, B = 520769989013266, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 520769989013266 = 1 ∧ iter 233 4686929901119393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520769989013266 ↔ P 4686929901119393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 9185204261. -/
theorem cell28_meet : iter 57 520769989013266 = iter 57 4686929901119393 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1995: [0, 4, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2298322 ≠ iter k 20684897 ∧
    iter k 36782866 ≠ iter k 331045793 ∧
    iter k 2353491730 ≠ iter k 21181425569 ∧
    iter k 37660946194 ≠ iter k 338948515745 ∧
    iter k 602523594514 ≠ iter k 5422712350625 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1995
