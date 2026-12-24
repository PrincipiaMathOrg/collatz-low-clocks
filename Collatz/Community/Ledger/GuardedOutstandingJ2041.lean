set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2041.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2041, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2041 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2041.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2041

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










/-- Cell 0 at j = 2041: u = 0 + 2041*2 = 4082, B = 2351314, arrivals 107/88. -/
theorem cell0_arrivals :
    iter 107 2351314 = 1 ∧ iter 88 21161825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2351314 ↔ P 21161825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2351314 ≠ iter k 21161825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2041: u = 1 + 2041*4 = 8165, B = 4703122, arrivals 127/89. -/
theorem cell1_arrivals :
    iter 127 4703122 = 1 ∧ iter 89 42328097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4703122 ↔ P 42328097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4703122 = iter 126 42328097 := by
  decide +kernel
/-- Cell 2 at j = 2041: u = 7 + 2041*8 = 16335, B = 9409042, arrivals 101/139. -/
theorem cell2_arrivals :
    iter 101 9409042 = 1 ∧ iter 139 84681377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9409042 ↔ P 84681377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 9409042 = iter 138 84681377 := by
  decide +kernel
/-- Cell 3 at j = 2041: u = 11 + 2041*16 = 32667, B = 18816274, arrivals 118/175. -/
theorem cell3_arrivals :
    iter 118 18816274 = 1 ∧ iter 175 169346465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18816274 ↔ P 169346465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18816274 ≠ iter k 169346465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2041: u = 19 + 2041*32 = 65331, B = 37630738, arrivals 92/214. -/
theorem cell4_arrivals :
    iter 92 37630738 = 1 ∧ iter 214 338676641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37630738 ↔ P 338676641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 213, value 2. -/
theorem cell4_meet : iter 213 37630738 = iter 213 338676641 := by
  decide +kernel
/-- Cell 5 at j = 2041: u = 3 + 2041*64 = 130627, B = 75241234, arrivals 177/93. -/
theorem cell5_arrivals :
    iter 177 75241234 = 1 ∧ iter 93 677171105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75241234 ↔ P 677171105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 75241234 = iter 176 677171105 := by
  decide +kernel
/-- Cell 6 at j = 2041: u = 99 + 2041*128 = 261347, B = 150535954, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 150535954 = 1 ∧ iter 94 1354823585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150535954 ↔ P 1354823585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 16954418. -/
theorem cell6_meet : iter 19 150535954 = iter 19 1354823585 := by
  decide +kernel
/-- Cell 7 at j = 2041: u = 35 + 2041*256 = 522531, B = 300977938, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 300977938 = 1 ∧ iter 144 2708801441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300977938 ↔ P 2708801441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 45197669. -/
theorem cell7_meet : iter 17 300977938 = iter 17 2708801441 := by
  decide +kernel
/-- Cell 8 at j = 2041: u = 419 + 2041*512 = 1045411, B = 602156818, arrivals 180/96. -/
theorem cell8_arrivals :
    iter 180 602156818 = 1 ∧ iter 96 5419411361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602156818 ↔ P 5419411361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 602156818 = iter 179 5419411361 := by
  decide +kernel
/-- Cell 9 at j = 2041: u = 675 + 2041*1024 = 2090659, B = 1204219666, arrivals 154/97. -/
theorem cell9_arrivals :
    iter 154 1204219666 = 1 ∧ iter 97 10837976993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204219666 ↔ P 10837976993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1204219666 ≠ iter k 10837976993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2041: u = 163 + 2041*2048 = 4180131, B = 2407755538, arrivals 182/201. -/
theorem cell10_arrivals :
    iter 182 2407755538 = 1 ∧ iter 201 21669799841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2407755538 ↔ P 21669799841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2407755538 ≠ iter k 21669799841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2041: u = 1187 + 2041*4096 = 8361123, B = 4816006930, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 4816006930 = 1 ∧ iter 126 43344062369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4816006930 ↔ P 43344062369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 76276766. -/
theorem cell11_meet : iter 25 4816006930 = iter 25 43344062369 := by
  decide +kernel
/-- Cell 12 at j = 2041: u = 7331 + 2041*8192 = 16727203, B = 9634869010, arrivals 127/222. -/
theorem cell12_arrivals :
    iter 127 9634869010 = 1 ∧ iter 222 86713821089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9634869010 ↔ P 86713821089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9634869010 ≠ iter k 86713821089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2041: u = 3235 + 2041*16384 = 33442979, B = 19263155986, arrivals 131/204. -/
theorem cell13_arrivals :
    iter 131 19263155986 = 1 ∧ iter 204 173368403873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19263155986 ↔ P 173368403873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19263155986 ≠ iter k 173368403873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2041: u = 11427 + 2041*32768 = 66890915, B = 38529167122, arrivals 213/213. -/
theorem cell14_arrivals :
    iter 213 38529167122 = 1 ∧ iter 213 346762504097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38529167122 ↔ P 346762504097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 136, value 89678. -/
theorem cell14_meet : iter 136 38529167122 = iter 136 346762504097 := by
  decide +kernel
/-- Cell 16 at j = 2041: u = 27811 + 2041*131072 = 267545763, B = 154106359570, arrivals 153/153. -/
theorem cell16_arrivals :
    iter 153 154106359570 = 1 ∧ iter 153 1386957236129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154106359570 ↔ P 1386957236129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 3057851. -/
theorem cell16_meet : iter 60 154106359570 = iter 60 1386957236129 := by
  decide +kernel
/-- Cell 17 at j = 2041: u = 224419 + 2041*262144 = 535260323, B = 308309946130, arrivals 330/151. -/
theorem cell17_arrivals :
    iter 330 308309946130 = 1 ∧ iter 151 2774789515169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308309946130 ↔ P 2774789515169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 308309946130 ≠ iter k 2774789515169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2041: u = 93347 + 2041*524288 = 1070165155, B = 616415129362, arrivals 228/193. -/
theorem cell18_arrivals :
    iter 228 616415129362 = 1 ∧ iter 193 5547736164257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616415129362 ↔ P 5547736164257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 616415129362 ≠ iter k 5547736164257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2041: u = 409824419 + 2041*452984832 = 924951866531, B = 532772275121938, arrivals 160/160. -/
theorem cell28_arrivals :
    iter 160 532772275121938 = 1 ∧ iter 160 4794950476097441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532772275121938 ↔ P 4794950476097441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 11732873609. -/
theorem cell28_meet : iter 44 532772275121938 = iter 44 4794950476097441 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2041: [0, 3, 9, 10, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2351314 ≠ iter k 21161825 ∧
    iter k 18816274 ≠ iter k 169346465 ∧
    iter k 1204219666 ≠ iter k 10837976993 ∧
    iter k 2407755538 ≠ iter k 21669799841 ∧
    iter k 9634869010 ≠ iter k 86713821089 ∧
    iter k 19263155986 ≠ iter k 173368403873 ∧
    iter k 308309946130 ≠ iter k 2774789515169 ∧
    iter k 616415129362 ≠ iter k 5547736164257 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2041
