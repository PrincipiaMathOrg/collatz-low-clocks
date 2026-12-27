set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3480.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3480, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3480 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3480.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3480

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










/-- Cell 0 at j = 3480: u = 0 + 3480*2 = 6960, B = 4009042, arrivals 84/187. -/
theorem cell0_arrivals :
    iter 84 4009042 = 1 ∧ iter 187 36081377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4009042 ↔ P 36081377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4009042 ≠ iter k 36081377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3480: u = 1 + 3480*4 = 13921, B = 8018578, arrivals 169/66. -/
theorem cell1_arrivals :
    iter 169 8018578 = 1 ∧ iter 66 72167201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8018578 ↔ P 72167201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8018578 ≠ iter k 72167201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3480: u = 7 + 3480*8 = 27847, B = 16039954, arrivals 124/81. -/
theorem cell2_arrivals :
    iter 124 16039954 = 1 ∧ iter 81 144359585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16039954 ↔ P 144359585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16039954 ≠ iter k 144359585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3480: u = 11 + 3480*16 = 55691, B = 32078098, arrivals 114/82. -/
theorem cell3_arrivals :
    iter 114 32078098 = 1 ∧ iter 82 288702881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32078098 ↔ P 288702881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 32078098 = iter 113 288702881 := by
  decide +kernel
/-- Cell 4 at j = 3480: u = 19 + 3480*32 = 111379, B = 64154386, arrivals 115/69. -/
theorem cell4_arrivals :
    iter 115 64154386 = 1 ∧ iter 69 577389473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64154386 ↔ P 577389473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 64154386 = iter 114 577389473 := by
  decide +kernel
/-- Cell 5 at j = 3480: u = 3 + 3480*64 = 222723, B = 128288530, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 128288530 = 1 ∧ iter 116 1154596769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128288530 ↔ P 1154596769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 206192. -/
theorem cell5_meet : iter 60 128288530 = iter 60 1154596769 := by
  decide +kernel
/-- Cell 6 at j = 3480: u = 99 + 3480*128 = 445539, B = 256630546, arrivals 85/182. -/
theorem cell6_arrivals :
    iter 85 256630546 = 1 ∧ iter 182 2309674913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256630546 ↔ P 2309674913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 256630546 ≠ iter k 2309674913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3480: u = 35 + 3480*256 = 890915, B = 513167122, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 513167122 = 1 ∧ iter 118 4618504097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513167122 ↔ P 4618504097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51374657. -/
theorem cell7_meet : iter 16 513167122 = iter 16 4618504097 := by
  decide +kernel
/-- Cell 8 at j = 3480: u = 419 + 3480*512 = 1782179, B = 1026535186, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 1026535186 = 1 ∧ iter 87 9238816673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026535186 ↔ P 9238816673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 77077073. -/
theorem cell8_meet : iter 18 1026535186 = iter 18 9238816673 := by
  decide +kernel
/-- Cell 9 at j = 3480: u = 675 + 3480*1024 = 3564195, B = 2052976402, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 2052976402 = 1 ∧ iter 150 18476787617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2052976402 ↔ P 18476787617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 65, value 309341. -/
theorem cell9_meet : iter 65 2052976402 = iter 65 18476787617 := by
  decide +kernel
/-- Cell 10 at j = 3480: u = 163 + 3480*2048 = 7127203, B = 4105269010, arrivals 159/243. -/
theorem cell10_arrivals :
    iter 159 4105269010 = 1 ∧ iter 243 36947421089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4105269010 ↔ P 36947421089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 242, value 2. -/
theorem cell10_meet : iter 242 4105269010 = iter 242 36947421089 := by
  decide +kernel
/-- Cell 11 at j = 3480: u = 1187 + 3480*4096 = 14255267, B = 8211033874, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 8211033874 = 1 ∧ iter 190 73899304865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8211033874 ↔ P 73899304865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 24383963. -/
theorem cell11_meet : iter 29 8211033874 = iter 29 73899304865 := by
  decide +kernel
/-- Cell 12 at j = 3480: u = 7331 + 3480*8192 = 28515491, B = 16424922898, arrivals 91/191. -/
theorem cell12_arrivals :
    iter 91 16424922898 = 1 ∧ iter 191 147824306081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16424922898 ↔ P 147824306081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 16424922898 = iter 190 147824306081 := by
  decide +kernel
/-- Cell 13 at j = 3480: u = 3235 + 3480*16384 = 57019555, B = 32843263762, arrivals 200/219. -/
theorem cell13_arrivals :
    iter 200 32843263762 = 1 ∧ iter 219 295589373857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32843263762 ↔ P 295589373857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32843263762 ≠ iter k 295589373857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3480: u = 11427 + 3480*32768 = 114044067, B = 65689382674, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 65689382674 = 1 ∧ iter 182 591204444065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65689382674 ↔ P 591204444065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 3475838. -/
theorem cell14_meet : iter 57 65689382674 = iter 57 591204444065 := by
  decide +kernel
/-- Cell 16 at j = 3480: u = 27811 + 3480*131072 = 456158371, B = 262747221778, arrivals 184/249. -/
theorem cell16_arrivals :
    iter 184 262747221778 = 1 ∧ iter 249 2364724996001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262747221778 ↔ P 2364724996001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 262747221778 ≠ iter k 2364724996001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3480: u = 224419 + 3480*262144 = 912485539, B = 525591670546, arrivals 185/131. -/
theorem cell17_arrivals :
    iter 185 525591670546 = 1 ∧ iter 131 4730325034913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525591670546 ↔ P 4730325034913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 525591670546 = iter 184 4730325034913 := by
  decide +kernel
/-- Cell 18 at j = 3480: u = 93347 + 3480*524288 = 1824615587, B = 1050978578194, arrivals 194/167. -/
theorem cell18_arrivals :
    iter 194 1050978578194 = 1 ∧ iter 167 9458807203745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050978578194 ↔ P 9458807203745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1050978578194 ≠ iter k 9458807203745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3480: u = 409824419 + 3480*452984832 = 1576797039779, B = 908235094912786, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 908235094912786 = 1 ∧ iter 172 8174115854215073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908235094912786 ↔ P 8174115854215073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 86, value 3853298081. -/
theorem cell28_meet : iter 86 908235094912786 = iter 86 8174115854215073 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3480: [0, 1, 2, 6, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4009042 ≠ iter k 36081377 ∧
    iter k 8018578 ≠ iter k 72167201 ∧
    iter k 16039954 ≠ iter k 144359585 ∧
    iter k 256630546 ≠ iter k 2309674913 ∧
    iter k 32843263762 ≠ iter k 295589373857 ∧
    iter k 262747221778 ≠ iter k 2364724996001 ∧
    iter k 1050978578194 ≠ iter k 9458807203745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3480
