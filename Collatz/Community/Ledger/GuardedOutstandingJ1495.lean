set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1495.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1495, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1495 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1495.  For the 14 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1495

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










/-- Cell 0 at j = 1495: u = 0 + 1495*2 = 2990, B = 1722322, arrivals 181/78. -/
theorem cell0_arrivals :
    iter 181 1722322 = 1 ∧ iter 78 15500897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1722322 ↔ P 15500897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1722322 ≠ iter k 15500897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1495: u = 1 + 1495*4 = 5981, B = 3445138, arrivals 68/163. -/
theorem cell1_arrivals :
    iter 68 3445138 = 1 ∧ iter 163 31006241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3445138 ↔ P 31006241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3445138 ≠ iter k 31006241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1495: u = 7 + 1495*8 = 11967, B = 6893074, arrivals 107/118. -/
theorem cell2_arrivals :
    iter 107 6893074 = 1 ∧ iter 118 62037665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6893074 ↔ P 62037665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6893074 ≠ iter k 62037665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1495: u = 11 + 1495*16 = 23931, B = 13784338, arrivals 108/119. -/
theorem cell3_arrivals :
    iter 108 13784338 = 1 ∧ iter 119 124059041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13784338 ↔ P 124059041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13784338 ≠ iter k 124059041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1495: u = 19 + 1495*32 = 47859, B = 27566866, arrivals 109/74. -/
theorem cell4_arrivals :
    iter 109 27566866 = 1 ∧ iter 74 248101793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27566866 ↔ P 248101793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27566866 ≠ iter k 248101793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1495: u = 3 + 1495*64 = 95683, B = 55113490, arrivals 110/83. -/
theorem cell5_arrivals :
    iter 110 55113490 = 1 ∧ iter 83 496021409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55113490 ↔ P 496021409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55113490 ≠ iter k 496021409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1495: u = 99 + 1495*128 = 191459, B = 110280466, arrivals 187/168. -/
theorem cell6_arrivals :
    iter 187 110280466 = 1 ∧ iter 168 992524193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110280466 ↔ P 992524193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 110280466 ≠ iter k 992524193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1495: u = 35 + 1495*256 = 382755, B = 220466962, arrivals 112/131. -/
theorem cell7_arrivals :
    iter 112 220466962 = 1 ∧ iter 131 1984202657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220466962 ↔ P 1984202657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 220466962 ≠ iter k 1984202657 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1495: u = 419 + 1495*512 = 765859, B = 441134866, arrivals 124/113. -/
theorem cell8_arrivals :
    iter 124 441134866 = 1 ∧ iter 113 3970213793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441134866 ↔ P 3970213793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 441134866 ≠ iter k 3970213793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1495: u = 675 + 1495*1024 = 1531555, B = 882175762, arrivals 79/98. -/
theorem cell9_arrivals :
    iter 79 882175762 = 1 ∧ iter 98 7939581857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882175762 ↔ P 7939581857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 882175762 ≠ iter k 7939581857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1495: u = 163 + 1495*2048 = 3061923, B = 1763667730, arrivals 126/115. -/
theorem cell10_arrivals :
    iter 126 1763667730 = 1 ∧ iter 115 15873009569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1763667730 ↔ P 15873009569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1763667730 ≠ iter k 15873009569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1495: u = 1187 + 1495*4096 = 6124707, B = 3527831314, arrivals 214/238. -/
theorem cell11_arrivals :
    iter 214 3527831314 = 1 ∧ iter 238 31750481825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3527831314 ↔ P 31750481825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 237, value 2. -/
theorem cell11_meet : iter 237 3527831314 = iter 237 31750481825 := by
  decide +kernel
/-- Cell 12 at j = 1495: u = 7331 + 1495*8192 = 12254371, B = 7058517778, arrivals 174/136. -/
theorem cell12_arrivals :
    iter 174 7058517778 = 1 ∧ iter 136 63526660001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7058517778 ↔ P 63526660001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 7058517778 = iter 173 63526660001 := by
  decide +kernel
/-- Cell 13 at j = 1495: u = 3235 + 1495*16384 = 24497315, B = 14110453522, arrivals 156/164. -/
theorem cell13_arrivals :
    iter 156 14110453522 = 1 ∧ iter 164 126994081697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14110453522 ↔ P 126994081697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 14110453522 = iter 163 126994081697 := by
  decide +kernel
/-- Cell 14 at j = 1495: u = 11427 + 1495*32768 = 48999587, B = 28223762194, arrivals 103/222. -/
theorem cell14_arrivals :
    iter 103 28223762194 = 1 ∧ iter 222 254013859745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28223762194 ↔ P 254013859745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28223762194 ≠ iter k 254013859745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1495: u = 27811 + 1495*131072 = 195980451, B = 112884739858, arrivals 94/197. -/
theorem cell16_arrivals :
    iter 94 112884739858 = 1 ∧ iter 197 1015962658721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112884739858 ↔ P 1015962658721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 112884739858 ≠ iter k 1015962658721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1495: u = 224419 + 1495*262144 = 392129699, B = 225866706706, arrivals 160/244. -/
theorem cell17_arrivals :
    iter 160 225866706706 = 1 ∧ iter 244 2032800360353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225866706706 ↔ P 2032800360353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 243, value 2. -/
theorem cell17_meet : iter 243 225866706706 = iter 243 2032800360353 := by
  decide +kernel
/-- Cell 18 at j = 1495: u = 93347 + 1495*524288 = 783903907, B = 451528650514, arrivals 142/199. -/
theorem cell18_arrivals :
    iter 142 451528650514 = 1 ∧ iter 199 4063757854625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451528650514 ↔ P 4063757854625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 451528650514 ≠ iter k 4063757854625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1495: u = 409824419 + 1495*452984832 = 677622148259, B = 390310357397266, arrivals 204/166. -/
theorem cell28_arrivals :
    iter 204 390310357397266 = 1 ∧ iter 166 3512793216575393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390310357397266 ↔ P 3512793216575393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 2. -/
theorem cell28_meet : iter 203 390310357397266 = iter 203 3512793216575393 := by
  decide +kernel
/-- The 14 opposite-parity cells at j = 1495: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1722322 ≠ iter k 15500897 ∧
    iter k 3445138 ≠ iter k 31006241 ∧
    iter k 6893074 ≠ iter k 62037665 ∧
    iter k 13784338 ≠ iter k 124059041 ∧
    iter k 27566866 ≠ iter k 248101793 ∧
    iter k 55113490 ≠ iter k 496021409 ∧
    iter k 110280466 ≠ iter k 992524193 ∧
    iter k 220466962 ≠ iter k 1984202657 ∧
    iter k 441134866 ≠ iter k 3970213793 ∧
    iter k 882175762 ≠ iter k 7939581857 ∧
    iter k 1763667730 ≠ iter k 15873009569 ∧
    iter k 28223762194 ≠ iter k 254013859745 ∧
    iter k 112884739858 ≠ iter k 1015962658721 ∧
    iter k 451528650514 ≠ iter k 4063757854625 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1495
