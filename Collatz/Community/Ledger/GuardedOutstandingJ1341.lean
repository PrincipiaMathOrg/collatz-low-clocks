set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1341.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1341, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1341 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1341.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1341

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










/-- Cell 0 at j = 1341: u = 0 + 1341*2 = 2682, B = 1544914, arrivals 70/127. -/
theorem cell0_arrivals :
    iter 70 1544914 = 1 ∧ iter 127 13904225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1544914 ↔ P 13904225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1544914 ≠ iter k 13904225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1341: u = 1 + 1341*4 = 5365, B = 3090322, arrivals 101/109. -/
theorem cell1_arrivals :
    iter 101 3090322 = 1 ∧ iter 109 27812897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3090322 ↔ P 27812897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 3090322 = iter 108 27812897 := by
  decide +kernel
/-- Cell 2 at j = 1341: u = 7 + 1341*8 = 10735, B = 6183442, arrivals 140/94. -/
theorem cell2_arrivals :
    iter 140 6183442 = 1 ∧ iter 94 55650977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6183442 ↔ P 55650977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 6183442 = iter 139 55650977 := by
  decide +kernel
/-- Cell 3 at j = 1341: u = 11 + 1341*16 = 21467, B = 12365074, arrivals 73/111. -/
theorem cell3_arrivals :
    iter 73 12365074 = 1 ∧ iter 111 111285665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12365074 ↔ P 111285665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 12365074 = iter 110 111285665 := by
  decide +kernel
/-- Cell 4 at j = 1341: u = 19 + 1341*32 = 42931, B = 24728338, arrivals 112/169. -/
theorem cell4_arrivals :
    iter 112 24728338 = 1 ∧ iter 169 222555041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24728338 ↔ P 222555041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24728338 ≠ iter k 222555041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1341: u = 3 + 1341*64 = 85827, B = 49436434, arrivals 140/151. -/
theorem cell5_arrivals :
    iter 140 49436434 = 1 ∧ iter 151 444927905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49436434 ↔ P 444927905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49436434 ≠ iter k 444927905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1341: u = 99 + 1341*128 = 171747, B = 98926354, arrivals 76/133. -/
theorem cell6_arrivals :
    iter 76 98926354 = 1 ∧ iter 133 890337185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98926354 ↔ P 890337185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 98926354 ≠ iter k 890337185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1341: u = 35 + 1341*256 = 343331, B = 197758738, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 197758738 = 1 ∧ iter 145 1779828641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197758738 ↔ P 1779828641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 60, value 105950. -/
theorem cell7_meet : iter 60 197758738 = iter 60 1779828641 := by
  decide +kernel
/-- Cell 8 at j = 1341: u = 419 + 1341*512 = 687011, B = 395718418, arrivals 78/78. -/
theorem cell8_arrivals :
    iter 78 395718418 = 1 ∧ iter 78 3561465761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395718418 ↔ P 3561465761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 40, value 418304. -/
theorem cell8_meet : iter 40 395718418 = iter 40 3561465761 := by
  decide +kernel
/-- Cell 9 at j = 1341: u = 675 + 1341*1024 = 1373859, B = 791342866, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 791342866 = 1 ∧ iter 117 7122085793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791342866 ↔ P 7122085793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 4700036. -/
theorem cell9_meet : iter 28 791342866 = iter 28 7122085793 := by
  decide +kernel
/-- Cell 10 at j = 1341: u = 163 + 1341*2048 = 2746531, B = 1582001938, arrivals 164/137. -/
theorem cell10_arrivals :
    iter 164 1582001938 = 1 ∧ iter 137 14238017441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1582001938 ↔ P 14238017441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1582001938 ≠ iter k 14238017441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1341: u = 1187 + 1341*4096 = 5493923, B = 3164499730, arrivals 103/222. -/
theorem cell11_arrivals :
    iter 103 3164499730 = 1 ∧ iter 222 28480497569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3164499730 ↔ P 28480497569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3164499730 ≠ iter k 28480497569 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1341: u = 7331 + 1341*8192 = 10992803, B = 6331854610, arrivals 120/215. -/
theorem cell12_arrivals :
    iter 120 6331854610 = 1 ∧ iter 215 56986691489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6331854610 ↔ P 56986691489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6331854610 ≠ iter k 56986691489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1341: u = 3235 + 1341*16384 = 21974179, B = 12657127186, arrivals 178/224. -/
theorem cell13_arrivals :
    iter 178 12657127186 = 1 ∧ iter 224 113914144673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12657127186 ↔ P 113914144673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 12657127186 = iter 223 113914144673 := by
  decide +kernel
/-- Cell 14 at j = 1341: u = 11427 + 1341*32768 = 43953315, B = 25317109522, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 25317109522 = 1 ∧ iter 152 227853985697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25317109522 ↔ P 227853985697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 75, value 905258. -/
theorem cell14_meet : iter 75 25317109522 = iter 75 227853985697 := by
  decide +kernel
/-- Cell 16 at j = 1341: u = 27811 + 1341*131072 = 175795363, B = 101258129170, arrivals 124/200. -/
theorem cell16_arrivals :
    iter 124 101258129170 = 1 ∧ iter 200 911323162529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101258129170 ↔ P 911323162529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 101258129170 = iter 199 911323162529 := by
  decide +kernel
/-- Cell 17 at j = 1341: u = 224419 + 1341*262144 = 351759523, B = 202613485330, arrivals 163/155. -/
theorem cell17_arrivals :
    iter 163 202613485330 = 1 ∧ iter 155 1823521367969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202613485330 ↔ P 1823521367969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 202613485330 = iter 162 1823521367969 := by
  decide +kernel
/-- Cell 18 at j = 1341: u = 93347 + 1341*524288 = 703163555, B = 405022207762, arrivals 126/286. -/
theorem cell18_arrivals :
    iter 126 405022207762 = 1 ∧ iter 286 3645199869857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405022207762 ↔ P 3645199869857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 285, value 2. -/
theorem cell18_meet : iter 285 405022207762 = iter 285 3645199869857 := by
  decide +kernel
/-- Cell 28 at j = 1341: u = 409824419 + 1341*452984832 = 607862484131, B = 350128790859538, arrivals 131/226. -/
theorem cell28_arrivals :
    iter 131 350128790859538 = 1 ∧ iter 226 3151159117735841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350128790859538 ↔ P 3151159117735841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 350128790859538 ≠ iter k 3151159117735841 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1341: [0, 4, 5, 6, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1544914 ≠ iter k 13904225 ∧
    iter k 24728338 ≠ iter k 222555041 ∧
    iter k 49436434 ≠ iter k 444927905 ∧
    iter k 98926354 ≠ iter k 890337185 ∧
    iter k 1582001938 ≠ iter k 14238017441 ∧
    iter k 3164499730 ≠ iter k 28480497569 ∧
    iter k 6331854610 ≠ iter k 56986691489 ∧
    iter k 350128790859538 ≠ iter k 3151159117735841 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1341
