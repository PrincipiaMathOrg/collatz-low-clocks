set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3642.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3642, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3642 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3642.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3642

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










/-- Cell 0 at j = 3642: u = 0 + 3642*2 = 7284, B = 4195666, arrivals 92/119. -/
theorem cell0_arrivals :
    iter 92 4195666 = 1 ∧ iter 119 37760993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4195666 ↔ P 37760993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4195666 ≠ iter k 37760993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3642: u = 1 + 3642*4 = 14569, B = 8391826, arrivals 93/112. -/
theorem cell1_arrivals :
    iter 93 8391826 = 1 ∧ iter 112 75526433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8391826 ↔ P 75526433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8391826 ≠ iter k 75526433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3642: u = 7 + 3642*8 = 29143, B = 16786450, arrivals 178/178. -/
theorem cell2_arrivals :
    iter 178 16786450 = 1 ∧ iter 178 151078049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16786450 ↔ P 151078049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 71, value 9605. -/
theorem cell2_meet : iter 71 16786450 = iter 71 151078049 := by
  decide +kernel
/-- Cell 3 at j = 3642: u = 11 + 3642*16 = 58283, B = 33571090, arrivals 114/198. -/
theorem cell3_arrivals :
    iter 114 33571090 = 1 ∧ iter 198 302139809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33571090 ↔ P 302139809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 33571090 = iter 197 302139809 := by
  decide +kernel
/-- Cell 4 at j = 3642: u = 19 + 3642*32 = 116563, B = 67140370, arrivals 153/161. -/
theorem cell4_arrivals :
    iter 153 67140370 = 1 ∧ iter 161 604263329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67140370 ↔ P 604263329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 67140370 = iter 160 604263329 := by
  decide +kernel
/-- Cell 5 at j = 3642: u = 3 + 3642*64 = 233091, B = 134260498, arrivals 200/124. -/
theorem cell5_arrivals :
    iter 200 134260498 = 1 ∧ iter 124 1208344481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134260498 ↔ P 1208344481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 134260498 = iter 199 1208344481 := by
  decide +kernel
/-- Cell 6 at j = 3642: u = 99 + 3642*128 = 466275, B = 268574482, arrivals 155/98. -/
theorem cell6_arrivals :
    iter 155 268574482 = 1 ∧ iter 98 2417170337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268574482 ↔ P 2417170337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 268574482 ≠ iter k 2417170337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3642: u = 35 + 3642*256 = 932387, B = 537054994, arrivals 137/156. -/
theorem cell7_arrivals :
    iter 137 537054994 = 1 ∧ iter 156 4833494945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537054994 ↔ P 4833494945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 537054994 ≠ iter k 4833494945 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3642: u = 419 + 3642*512 = 1865123, B = 1074310930, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1074310930 = 1 ∧ iter 184 9668798369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074310930 ↔ P 9668798369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 57426050. -/
theorem cell8_meet : iter 28 1074310930 = iter 28 9668798369 := by
  decide +kernel
/-- Cell 9 at j = 3642: u = 675 + 3642*1024 = 3730083, B = 2148527890, arrivals 101/166. -/
theorem cell9_arrivals :
    iter 101 2148527890 = 1 ∧ iter 166 19336751009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2148527890 ↔ P 19336751009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2148527890 ≠ iter k 19336751009 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3642: u = 163 + 3642*2048 = 7458979, B = 4296371986, arrivals 140/181. -/
theorem cell10_arrivals :
    iter 140 4296371986 = 1 ∧ iter 181 38667347873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4296371986 ↔ P 38667347873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4296371986 ≠ iter k 38667347873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3642: u = 1187 + 3642*4096 = 14918819, B = 8593239826, arrivals 122/103. -/
theorem cell11_arrivals :
    iter 122 8593239826 = 1 ∧ iter 103 77339158433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8593239826 ↔ P 77339158433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8593239826 ≠ iter k 77339158433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3642: u = 7331 + 3642*8192 = 29842595, B = 17189334802, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 17189334802 = 1 ∧ iter 123 154704013217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17189334802 ↔ P 154704013217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 58, value 454772. -/
theorem cell12_meet : iter 58 17189334802 = iter 58 154704013217 := by
  decide +kernel
/-- Cell 13 at j = 3642: u = 3235 + 3642*16384 = 59673763, B = 34372087570, arrivals 124/184. -/
theorem cell13_arrivals :
    iter 124 34372087570 = 1 ∧ iter 184 309348788129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34372087570 ↔ P 309348788129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 34372087570 = iter 183 309348788129 := by
  decide +kernel
/-- Cell 14 at j = 3642: u = 11427 + 3642*32768 = 119352483, B = 68747030290, arrivals 171/171. -/
theorem cell14_arrivals :
    iter 171 68747030290 = 1 ∧ iter 171 618723272609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68747030290 ↔ P 618723272609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 18167618. -/
theorem cell14_meet : iter 42 68747030290 = iter 42 618723272609 := by
  decide +kernel
/-- Cell 16 at j = 3642: u = 27811 + 3642*131072 = 477392035, B = 274977812242, arrivals 127/135. -/
theorem cell16_arrivals :
    iter 127 274977812242 = 1 ∧ iter 135 2474800310177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274977812242 ↔ P 2474800310177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 2. -/
theorem cell16_meet : iter 134 274977812242 = iter 134 2474800310177 := by
  decide +kernel
/-- Cell 17 at j = 3642: u = 224419 + 3642*262144 = 954952867, B = 550052851474, arrivals 212/128. -/
theorem cell17_arrivals :
    iter 212 550052851474 = 1 ∧ iter 128 4950475663265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550052851474 ↔ P 4950475663265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 550052851474 = iter 211 4950475663265 := by
  decide +kernel
/-- Cell 18 at j = 3642: u = 93347 + 3642*524288 = 1909550243, B = 1099900940050, arrivals 110/175. -/
theorem cell18_arrivals :
    iter 110 1099900940050 = 1 ∧ iter 175 9899108460449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099900940050 ↔ P 9899108460449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1099900940050 ≠ iter k 9899108460449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3642: u = 409824419 + 3642*452984832 = 1650180582563, B = 950504015556370, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 950504015556370 = 1 ∧ iter 180 8554536140007329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950504015556370 ↔ P 8554536140007329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 153, value 209. -/
theorem cell28_meet : iter 153 950504015556370 = iter 153 8554536140007329 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3642: [0, 1, 6, 7, 9, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4195666 ≠ iter k 37760993 ∧
    iter k 8391826 ≠ iter k 75526433 ∧
    iter k 268574482 ≠ iter k 2417170337 ∧
    iter k 537054994 ≠ iter k 4833494945 ∧
    iter k 2148527890 ≠ iter k 19336751009 ∧
    iter k 4296371986 ≠ iter k 38667347873 ∧
    iter k 8593239826 ≠ iter k 77339158433 ∧
    iter k 1099900940050 ≠ iter k 9899108460449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3642
