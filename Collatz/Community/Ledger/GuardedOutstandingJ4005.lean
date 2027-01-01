set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4005.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4005, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4005 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4005.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4005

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










/-- Cell 0 at j = 4005: u = 0 + 4005*2 = 8010, B = 4613842, arrivals 81/122. -/
theorem cell0_arrivals :
    iter 81 4613842 = 1 ∧ iter 122 41524577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4613842 ↔ P 41524577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4613842 ≠ iter k 41524577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4005: u = 1 + 4005*4 = 16021, B = 9228178, arrivals 55/82. -/
theorem cell1_arrivals :
    iter 55 9228178 = 1 ∧ iter 82 83053601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9228178 ↔ P 83053601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9228178 ≠ iter k 83053601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4005: u = 7 + 4005*8 = 32047, B = 18459154, arrivals 121/213. -/
theorem cell2_arrivals :
    iter 121 18459154 = 1 ∧ iter 213 166132385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18459154 ↔ P 166132385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 18459154 = iter 212 166132385 := by
  decide +kernel
/-- Cell 3 at j = 4005: u = 11 + 4005*16 = 64091, B = 36916498, arrivals 111/141. -/
theorem cell3_arrivals :
    iter 111 36916498 = 1 ∧ iter 141 332248481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36916498 ↔ P 332248481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 36916498 = iter 140 332248481 := by
  decide +kernel
/-- Cell 4 at j = 4005: u = 19 + 4005*32 = 128179, B = 73831186, arrivals 85/161. -/
theorem cell4_arrivals :
    iter 85 73831186 = 1 ∧ iter 161 664480673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73831186 ↔ P 664480673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 73831186 = iter 160 664480673 := by
  decide +kernel
/-- Cell 5 at j = 4005: u = 3 + 4005*64 = 256323, B = 147642130, arrivals 127/86. -/
theorem cell5_arrivals :
    iter 127 147642130 = 1 ∧ iter 86 1328779169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147642130 ↔ P 1328779169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 147642130 ≠ iter k 1328779169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4005: u = 99 + 4005*128 = 512739, B = 295337746, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 295337746 = 1 ∧ iter 144 2658039713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295337746 ↔ P 2658039713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 7893470. -/
theorem cell6_meet : iter 29 295337746 = iter 29 2658039713 := by
  decide +kernel
/-- Cell 7 at j = 4005: u = 35 + 4005*256 = 1025315, B = 590581522, arrivals 129/153. -/
theorem cell7_arrivals :
    iter 129 590581522 = 1 ∧ iter 153 5315233697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590581522 ↔ P 5315233697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 152, value 2. -/
theorem cell7_meet : iter 152 590581522 = iter 152 5315233697 := by
  decide +kernel
/-- Cell 8 at j = 4005: u = 419 + 4005*512 = 2050979, B = 1181363986, arrivals 135/146. -/
theorem cell8_arrivals :
    iter 135 1181363986 = 1 ∧ iter 146 10632275873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181363986 ↔ P 10632275873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1181363986 ≠ iter k 10632275873 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4005: u = 675 + 4005*1024 = 4101795, B = 2362634002, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2362634002 = 1 ∧ iter 155 21263706017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2362634002 ↔ P 21263706017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 5919932. -/
theorem cell9_meet : iter 34 2362634002 = iter 34 21263706017 := by
  decide +kernel
/-- Cell 10 at j = 4005: u = 163 + 4005*2048 = 8202403, B = 4724584210, arrivals 221/132. -/
theorem cell10_arrivals :
    iter 221 4724584210 = 1 ∧ iter 132 42521257889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4724584210 ↔ P 42521257889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4724584210 ≠ iter k 42521257889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4005: u = 1187 + 4005*4096 = 16405667, B = 9449664274, arrivals 130/222. -/
theorem cell11_arrivals :
    iter 130 9449664274 = 1 ∧ iter 222 85046978465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9449664274 ↔ P 85046978465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 221, value 2. -/
theorem cell11_meet : iter 221 9449664274 = iter 221 85046978465 := by
  decide +kernel
/-- Cell 12 at j = 4005: u = 7331 + 4005*8192 = 32816291, B = 18902183698, arrivals 150/223. -/
theorem cell12_arrivals :
    iter 150 18902183698 = 1 ∧ iter 223 170119653281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18902183698 ↔ P 170119653281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18902183698 ≠ iter k 170119653281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4005: u = 3235 + 4005*16384 = 65621155, B = 37797785362, arrivals 135/178. -/
theorem cell13_arrivals :
    iter 135 37797785362 = 1 ∧ iter 178 340180068257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37797785362 ↔ P 340180068257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37797785362 ≠ iter k 340180068257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4005: u = 11427 + 4005*32768 = 131247267, B = 75598425874, arrivals 171/225. -/
theorem cell14_arrivals :
    iter 171 75598425874 = 1 ∧ iter 225 680385832865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75598425874 ↔ P 680385832865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 75598425874 = iter 224 680385832865 := by
  decide +kernel
/-- Cell 16 at j = 4005: u = 27811 + 4005*131072 = 524971171, B = 302383394578, arrivals 154/227. -/
theorem cell16_arrivals :
    iter 154 302383394578 = 1 ∧ iter 227 2721450551201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302383394578 ↔ P 2721450551201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 302383394578 ≠ iter k 2721450551201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4005: u = 224419 + 4005*262144 = 1050111139, B = 604864016146, arrivals 125/228. -/
theorem cell17_arrivals :
    iter 125 604864016146 = 1 ∧ iter 228 5443776145313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604864016146 ↔ P 5443776145313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 604864016146 ≠ iter k 5443776145313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4005: u = 93347 + 4005*524288 = 2099866787, B = 1209523269394, arrivals 175/210. -/
theorem cell18_arrivals :
    iter 175 1209523269394 = 1 ∧ iter 210 10885709424545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209523269394 ↔ P 10885709424545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1209523269394 ≠ iter k 10885709424545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4005: u = 409824419 + 4005*452984832 = 1814614076579, B = 1045217708109586, arrivals 299/402. -/
theorem cell28_arrivals :
    iter 299 1045217708109586 = 1 ∧ iter 402 9406959372986273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045217708109586 ↔ P 9406959372986273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1045217708109586 ≠ iter k 9406959372986273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 4005: [0, 1, 5, 8, 10, 12, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4613842 ≠ iter k 41524577 ∧
    iter k 9228178 ≠ iter k 83053601 ∧
    iter k 147642130 ≠ iter k 1328779169 ∧
    iter k 1181363986 ≠ iter k 10632275873 ∧
    iter k 4724584210 ≠ iter k 42521257889 ∧
    iter k 18902183698 ≠ iter k 170119653281 ∧
    iter k 37797785362 ≠ iter k 340180068257 ∧
    iter k 302383394578 ≠ iter k 2721450551201 ∧
    iter k 604864016146 ≠ iter k 5443776145313 ∧
    iter k 1209523269394 ≠ iter k 10885709424545 ∧
    iter k 1045217708109586 ≠ iter k 9406959372986273 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4005
