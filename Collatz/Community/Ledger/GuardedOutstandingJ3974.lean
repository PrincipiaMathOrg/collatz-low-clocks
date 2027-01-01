set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3974.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3974, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3974 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3974.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3974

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










/-- Cell 0 at j = 3974: u = 0 + 3974*2 = 7948, B = 4578130, arrivals 73/165. -/
theorem cell0_arrivals :
    iter 73 4578130 = 1 ∧ iter 165 41203169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4578130 ↔ P 41203169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4578130 = iter 164 41203169 := by
  decide +kernel
/-- Cell 1 at j = 3974: u = 1 + 3974*4 = 15897, B = 9156754, arrivals 90/74. -/
theorem cell1_arrivals :
    iter 90 9156754 = 1 ∧ iter 74 82410785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9156754 ↔ P 82410785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 9156754 = iter 89 82410785 := by
  decide +kernel
/-- Cell 2 at j = 3974: u = 7 + 3974*8 = 31799, B = 18316306, arrivals 167/213. -/
theorem cell2_arrivals :
    iter 167 18316306 = 1 ∧ iter 213 164846753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18316306 ↔ P 164846753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 18316306 = iter 212 164846753 := by
  decide +kernel
/-- Cell 3 at j = 3974: u = 11 + 3974*16 = 63595, B = 36630802, arrivals 111/157. -/
theorem cell3_arrivals :
    iter 111 36630802 = 1 ∧ iter 157 329677217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36630802 ↔ P 329677217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 36630802 = iter 156 329677217 := by
  decide +kernel
/-- Cell 4 at j = 3974: u = 19 + 3974*32 = 127187, B = 73259794, arrivals 169/150. -/
theorem cell4_arrivals :
    iter 169 73259794 = 1 ∧ iter 150 659338145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73259794 ↔ P 659338145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73259794 ≠ iter k 659338145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3974: u = 3 + 3974*64 = 254339, B = 146499346, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 146499346 = 1 ∧ iter 94 1318494113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146499346 ↔ P 1318494113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 2320283. -/
theorem cell5_meet : iter 25 146499346 = iter 25 1318494113 := by
  decide +kernel
/-- Cell 6 at j = 3974: u = 99 + 3974*128 = 508771, B = 293052178, arrivals 114/160. -/
theorem cell6_arrivals :
    iter 114 293052178 = 1 ∧ iter 160 2637469601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293052178 ↔ P 2637469601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 293052178 = iter 159 2637469601 := by
  decide +kernel
/-- Cell 7 at j = 3974: u = 35 + 3974*256 = 1017379, B = 586010386, arrivals 153/96. -/
theorem cell7_arrivals :
    iter 153 586010386 = 1 ∧ iter 96 5274093473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586010386 ↔ P 5274093473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 586010386 ≠ iter k 5274093473 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3974: u = 419 + 3974*512 = 2035107, B = 1172221714, arrivals 97/165. -/
theorem cell8_arrivals :
    iter 97 1172221714 = 1 ∧ iter 165 10549995425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172221714 ↔ P 10549995425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1172221714 = iter 164 10549995425 := by
  decide +kernel
/-- Cell 9 at j = 3974: u = 675 + 3974*1024 = 4070051, B = 2344349458, arrivals 182/163. -/
theorem cell9_arrivals :
    iter 182 2344349458 = 1 ∧ iter 163 21099145121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2344349458 ↔ P 21099145121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2344349458 ≠ iter k 21099145121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3974: u = 163 + 3974*2048 = 8138915, B = 4688015122, arrivals 137/137. -/
theorem cell10_arrivals :
    iter 137 4688015122 = 1 ∧ iter 137 42192136097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4688015122 ↔ P 42192136097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 93, value 4196. -/
theorem cell10_meet : iter 93 4688015122 = iter 93 42192136097 := by
  decide +kernel
/-- Cell 11 at j = 3974: u = 1187 + 3974*4096 = 16278691, B = 9376526098, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9376526098 = 1 ∧ iter 184 84388734881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9376526098 ↔ P 84388734881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 133807283. -/
theorem cell11_meet : iter 41 9376526098 = iter 41 84388734881 := by
  decide +kernel
/-- Cell 12 at j = 3974: u = 7331 + 3974*8192 = 32562339, B = 18755907346, arrivals 101/169. -/
theorem cell12_arrivals :
    iter 101 18755907346 = 1 ∧ iter 169 168803166113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18755907346 ↔ P 168803166113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 18755907346 = iter 168 168803166113 := by
  decide +kernel
/-- Cell 13 at j = 3974: u = 3235 + 3974*16384 = 65113251, B = 37505232658, arrivals 151/251. -/
theorem cell13_arrivals :
    iter 151 37505232658 = 1 ∧ iter 251 337547093921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37505232658 ↔ P 337547093921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 250, value 2. -/
theorem cell13_meet : iter 250 37505232658 = iter 250 337547093921 := by
  decide +kernel
/-- Cell 14 at j = 3974: u = 11427 + 3974*32768 = 130231459, B = 75013320466, arrivals 190/152. -/
theorem cell14_arrivals :
    iter 190 75013320466 = 1 ∧ iter 152 675119884193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75013320466 ↔ P 675119884193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 75013320466 = iter 189 675119884193 := by
  decide +kernel
/-- Cell 16 at j = 3974: u = 27811 + 3974*131072 = 520907939, B = 300042972946, arrivals 254/254. -/
theorem cell16_arrivals :
    iter 254 300042972946 = 1 ∧ iter 254 2700386756513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300042972946 ↔ P 2700386756513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 559325. -/
theorem cell16_meet : iter 149 300042972946 = iter 149 2700386756513 := by
  decide +kernel
/-- Cell 17 at j = 3974: u = 224419 + 3974*262144 = 1041984675, B = 600183172882, arrivals 125/193. -/
theorem cell17_arrivals :
    iter 125 600183172882 = 1 ∧ iter 193 5401648555937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600183172882 ↔ P 5401648555937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 600183172882 = iter 192 5401648555937 := by
  decide +kernel
/-- Cell 18 at j = 3974: u = 93347 + 3974*524288 = 2083613859, B = 1200161582866, arrivals 145/191. -/
theorem cell18_arrivals :
    iter 145 1200161582866 = 1 ∧ iter 191 10801454245793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200161582866 ↔ P 10801454245793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1200161582866 = iter 190 10801454245793 := by
  decide +kernel
/-- Cell 28 at j = 3974: u = 409824419 + 3974*452984832 = 1800571546787, B = 1037129210949394, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1037129210949394 = 1 ∧ iter 188 9334162898544545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037129210949394 ↔ P 9334162898544545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 152, value 110504. -/
theorem cell28_meet : iter 152 1037129210949394 = iter 152 9334162898544545 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3974: [4, 7, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 73259794 ≠ iter k 659338145 ∧
    iter k 586010386 ≠ iter k 5274093473 ∧
    iter k 2344349458 ≠ iter k 21099145121 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ3974
