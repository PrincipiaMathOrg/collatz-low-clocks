set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3304.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3304, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3304 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3304.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3304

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










/-- Cell 0 at j = 3304: u = 0 + 3304*2 = 6608, B = 3806290, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3806290 = 1 ∧ iter 87 34256609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3806290 ↔ P 34256609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 305192. -/
theorem cell0_meet : iter 29 3806290 = iter 29 34256609 := by
  decide +kernel
/-- Cell 1 at j = 3304: u = 1 + 3304*4 = 13217, B = 7613074, arrivals 72/88. -/
theorem cell1_arrivals :
    iter 72 7613074 = 1 ∧ iter 88 68517665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7613074 ↔ P 68517665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 7613074 = iter 87 68517665 := by
  decide +kernel
/-- Cell 2 at j = 3304: u = 7 + 3304*8 = 26439, B = 15228946, arrivals 116/162. -/
theorem cell2_arrivals :
    iter 116 15228946 = 1 ∧ iter 162 137060513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15228946 ↔ P 137060513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15228946 = iter 161 137060513 := by
  decide +kernel
/-- Cell 3 at j = 3304: u = 11 + 3304*16 = 52875, B = 30456082, arrivals 74/74. -/
theorem cell3_arrivals :
    iter 74 30456082 = 1 ∧ iter 74 274104737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30456082 ↔ P 274104737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 128. -/
theorem cell3_meet : iter 67 30456082 = iter 67 274104737 := by
  decide +kernel
/-- Cell 4 at j = 3304: u = 19 + 3304*32 = 105747, B = 60910354, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 60910354 = 1 ∧ iter 110 548193185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60910354 ↔ P 548193185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 78, value 198470. -/
theorem cell4_meet : iter 78 60910354 = iter 78 548193185 := by
  decide +kernel
/-- Cell 5 at j = 3304: u = 3 + 3304*64 = 211459, B = 121800466, arrivals 76/249. -/
theorem cell5_arrivals :
    iter 76 121800466 = 1 ∧ iter 249 1096204193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121800466 ↔ P 1096204193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121800466 ≠ iter k 1096204193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3304: u = 99 + 3304*128 = 423011, B = 243654418, arrivals 174/109. -/
theorem cell6_arrivals :
    iter 174 243654418 = 1 ∧ iter 109 2192889761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243654418 ↔ P 2192889761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 243654418 ≠ iter k 2192889761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3304: u = 35 + 3304*256 = 845859, B = 487214866, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 487214866 = 1 ∧ iter 110 4384933793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487214866 ↔ P 4384933793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48776501. -/
theorem cell7_meet : iter 16 487214866 = iter 16 4384933793 := by
  decide +kernel
/-- Cell 8 at j = 3304: u = 419 + 3304*512 = 1692067, B = 974630674, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 974630674 = 1 ∧ iter 149 8771676065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974630674 ↔ P 8771676065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 73179839. -/
theorem cell8_meet : iter 18 974630674 = iter 18 8771676065 := by
  decide +kernel
/-- Cell 9 at j = 3304: u = 675 + 3304*1024 = 3383971, B = 1949167378, arrivals 80/80. -/
theorem cell9_arrivals :
    iter 80 1949167378 = 1 ∧ iter 80 17542506401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1949167378 ↔ P 17542506401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 61742513. -/
theorem cell9_meet : iter 24 1949167378 = iter 24 17542506401 := by
  decide +kernel
/-- Cell 10 at j = 3304: u = 163 + 3304*2048 = 6766755, B = 3897650962, arrivals 116/254. -/
theorem cell10_arrivals :
    iter 116 3897650962 = 1 ∧ iter 254 35078858657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3897650962 ↔ P 35078858657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 253, value 2. -/
theorem cell10_meet : iter 253 3897650962 = iter 253 35078858657 := by
  decide +kernel
/-- Cell 11 at j = 3304: u = 1187 + 3304*4096 = 13534371, B = 7795797778, arrivals 82/152. -/
theorem cell11_arrivals :
    iter 82 7795797778 = 1 ∧ iter 152 70162180001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7795797778 ↔ P 70162180001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 7795797778 = iter 151 70162180001 := by
  decide +kernel
/-- Cell 12 at j = 3304: u = 7331 + 3304*8192 = 27073699, B = 15594450706, arrivals 153/180. -/
theorem cell12_arrivals :
    iter 153 15594450706 = 1 ∧ iter 180 140350056353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15594450706 ↔ P 140350056353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15594450706 ≠ iter k 140350056353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3304: u = 3235 + 3304*16384 = 54135971, B = 31182319378, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 31182319378 = 1 ∧ iter 154 280640874401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31182319378 ↔ P 280640874401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 3175076. -/
theorem cell13_meet : iter 83 31182319378 = iter 83 280640874401 := by
  decide +kernel
/-- Cell 14 at j = 3304: u = 11427 + 3304*32768 = 108276899, B = 62367493906, arrivals 147/139. -/
theorem cell14_arrivals :
    iter 147 62367493906 = 1 ∧ iter 139 561307445153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62367493906 ↔ P 561307445153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 62367493906 = iter 146 561307445153 := by
  decide +kernel
/-- Cell 16 at j = 3304: u = 27811 + 3304*131072 = 433089699, B = 249459666706, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 249459666706 = 1 ∧ iter 149 2245137000353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249459666706 ↔ P 2245137000353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 880976. -/
theorem cell16_meet : iter 72 249459666706 = iter 72 2245137000353 := by
  decide +kernel
/-- Cell 17 at j = 3304: u = 224419 + 3304*262144 = 866348195, B = 499016560402, arrivals 158/253. -/
theorem cell17_arrivals :
    iter 158 499016560402 = 1 ∧ iter 253 4491149043617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499016560402 ↔ P 4491149043617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 499016560402 ≠ iter k 4491149043617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3304: u = 93347 + 3304*524288 = 1732340899, B = 997828357906, arrivals 151/189. -/
theorem cell18_arrivals :
    iter 151 997828357906 = 1 ∧ iter 189 8980455221153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997828357906 ↔ P 8980455221153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 997828357906 = iter 188 8980455221153 := by
  decide +kernel
/-- Cell 28 at j = 3304: u = 409824419 + 3304*452984832 = 1497071709347, B = 862313304583954, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 862313304583954 = 1 ∧ iter 229 7760819741255585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862313304583954 ↔ P 7760819741255585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 911526082202. -/
theorem cell28_meet : iter 40 862313304583954 = iter 40 7760819741255585 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3304: [5, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 121800466 ≠ iter k 1096204193 ∧
    iter k 243654418 ≠ iter k 2192889761 ∧
    iter k 15594450706 ≠ iter k 140350056353 ∧
    iter k 499016560402 ≠ iter k 4491149043617 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3304
