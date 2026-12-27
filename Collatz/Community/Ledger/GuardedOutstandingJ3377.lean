set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3377.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3377, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3377 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3377.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3377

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










/-- Cell 0 at j = 3377: u = 0 + 3377*2 = 6754, B = 3890386, arrivals 114/133. -/
theorem cell0_arrivals :
    iter 114 3890386 = 1 ∧ iter 133 35013473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3890386 ↔ P 35013473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3890386 ≠ iter k 35013473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3377: u = 1 + 3377*4 = 13509, B = 7781266, arrivals 96/142. -/
theorem cell1_arrivals :
    iter 96 7781266 = 1 ∧ iter 142 70031393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7781266 ↔ P 70031393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7781266 = iter 141 70031393 := by
  decide +kernel
/-- Cell 2 at j = 3377: u = 7 + 3377*8 = 27023, B = 15565330, arrivals 135/143. -/
theorem cell2_arrivals :
    iter 135 15565330 = 1 ∧ iter 143 140087969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15565330 ↔ P 140087969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 15565330 = iter 142 140087969 := by
  decide +kernel
/-- Cell 3 at j = 3377: u = 11 + 3377*16 = 54043, B = 31128850, arrivals 125/152. -/
theorem cell3_arrivals :
    iter 125 31128850 = 1 ∧ iter 152 280159649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31128850 ↔ P 280159649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31128850 ≠ iter k 280159649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3377: u = 19 + 3377*32 = 108083, B = 62255890, arrivals 164/72. -/
theorem cell4_arrivals :
    iter 164 62255890 = 1 ∧ iter 72 560303009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62255890 ↔ P 560303009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 62255890 = iter 163 560303009 := by
  decide +kernel
/-- Cell 5 at j = 3377: u = 3 + 3377*64 = 216131, B = 124491538, arrivals 119/138. -/
theorem cell5_arrivals :
    iter 119 124491538 = 1 ∧ iter 138 1120423841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124491538 ↔ P 1120423841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124491538 ≠ iter k 1120423841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3377: u = 99 + 3377*128 = 432355, B = 249036562, arrivals 166/193. -/
theorem cell6_arrivals :
    iter 166 249036562 = 1 ∧ iter 193 2241329057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249036562 ↔ P 2241329057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 249036562 ≠ iter k 2241329057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3377: u = 35 + 3377*256 = 864547, B = 497979154, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 497979154 = 1 ∧ iter 110 4481812385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497979154 ↔ P 4481812385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 74781218. -/
theorem cell7_meet : iter 17 497979154 = iter 17 4481812385 := by
  decide +kernel
/-- Cell 8 at j = 3377: u = 419 + 3377*512 = 1729443, B = 996159250, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 996159250 = 1 ∧ iter 122 8965433249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996159250 ↔ P 8965433249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 84145844. -/
theorem cell8_meet : iter 21 996159250 = iter 21 8965433249 := by
  decide +kernel
/-- Cell 9 at j = 3377: u = 675 + 3377*1024 = 3458723, B = 1992224530, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 1992224530 = 1 ∧ iter 169 17930020769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1992224530 ↔ P 17930020769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 84141875. -/
theorem cell9_meet : iter 22 1992224530 = iter 22 17930020769 := by
  decide +kernel
/-- Cell 10 at j = 3377: u = 163 + 3377*2048 = 6916259, B = 3983765266, arrivals 189/170. -/
theorem cell10_arrivals :
    iter 189 3983765266 = 1 ∧ iter 170 35853887393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3983765266 ↔ P 35853887393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3983765266 ≠ iter k 35853887393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3377: u = 1187 + 3377*4096 = 13833379, B = 7968026386, arrivals 228/217. -/
theorem cell11_arrivals :
    iter 228 7968026386 = 1 ∧ iter 217 71712237473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7968026386 ↔ P 71712237473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7968026386 ≠ iter k 71712237473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3377: u = 7331 + 3377*8192 = 27671715, B = 15938907922, arrivals 145/172. -/
theorem cell12_arrivals :
    iter 145 15938907922 = 1 ∧ iter 172 143450171297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15938907922 ↔ P 143450171297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15938907922 ≠ iter k 143450171297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3377: u = 3235 + 3377*16384 = 55332003, B = 31871233810, arrivals 219/219. -/
theorem cell13_arrivals :
    iter 219 31871233810 = 1 ∧ iter 219 286841104289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31871233810 ↔ P 286841104289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 25267610. -/
theorem cell13_meet : iter 42 31871233810 = iter 42 286841104289 := by
  decide +kernel
/-- Cell 14 at j = 3377: u = 11427 + 3377*32768 = 110668963, B = 63745322770, arrivals 220/304. -/
theorem cell14_arrivals :
    iter 220 63745322770 = 1 ∧ iter 304 573707904929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63745322770 ↔ P 573707904929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 303, value 2. -/
theorem cell14_meet : iter 303 63745322770 = iter 303 573707904929 := by
  decide +kernel
/-- Cell 16 at j = 3377: u = 27811 + 3377*131072 = 442657955, B = 254970982162, arrivals 133/184. -/
theorem cell16_arrivals :
    iter 133 254970982162 = 1 ∧ iter 184 2294738839457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254970982162 ↔ P 2294738839457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 254970982162 ≠ iter k 2294738839457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3377: u = 224419 + 3377*262144 = 885484707, B = 510039191314, arrivals 177/166. -/
theorem cell17_arrivals :
    iter 177 510039191314 = 1 ∧ iter 166 4590352721825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510039191314 ↔ P 4590352721825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 510039191314 ≠ iter k 4590352721825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3377: u = 93347 + 3377*524288 = 1770613923, B = 1019873619730, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 1019873619730 = 1 ∧ iter 197 9178862577569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019873619730 ↔ P 9178862577569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 454814354. -/
theorem cell18_meet : iter 46 1019873619730 = iter 46 9178862577569 := by
  decide +kernel
/-- Cell 28 at j = 3377: u = 409824419 + 3377*452984832 = 1530139602083, B = 881360410799890, arrivals 294/210. -/
theorem cell28_arrivals :
    iter 294 881360410799890 = 1 ∧ iter 210 7932243697199009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881360410799890 ↔ P 7932243697199009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 293, value 2. -/
theorem cell28_meet : iter 293 881360410799890 = iter 293 7932243697199009 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3377: [0, 3, 5, 6, 10, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3890386 ≠ iter k 35013473 ∧
    iter k 31128850 ≠ iter k 280159649 ∧
    iter k 124491538 ≠ iter k 1120423841 ∧
    iter k 249036562 ≠ iter k 2241329057 ∧
    iter k 3983765266 ≠ iter k 35853887393 ∧
    iter k 7968026386 ≠ iter k 71712237473 ∧
    iter k 15938907922 ≠ iter k 143450171297 ∧
    iter k 254970982162 ≠ iter k 2294738839457 ∧
    iter k 510039191314 ≠ iter k 4590352721825 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3377
