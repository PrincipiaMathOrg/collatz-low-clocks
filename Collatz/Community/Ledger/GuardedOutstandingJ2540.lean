set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2540.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2540, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2540 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2540.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2540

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










/-- Cell 0 at j = 2540: u = 0 + 2540*2 = 5080, B = 2926162, arrivals 120/139. -/
theorem cell0_arrivals :
    iter 120 2926162 = 1 ∧ iter 139 26335457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2926162 ↔ P 26335457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2926162 ≠ iter k 26335457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2540: u = 1 + 2540*4 = 10161, B = 5852818, arrivals 83/132. -/
theorem cell1_arrivals :
    iter 83 5852818 = 1 ∧ iter 132 52675361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5852818 ↔ P 52675361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5852818 ≠ iter k 52675361 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2540: u = 7 + 2540*8 = 20327, B = 11708434, arrivals 87/187. -/
theorem cell2_arrivals :
    iter 87 11708434 = 1 ∧ iter 187 105375905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11708434 ↔ P 105375905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 186, value 2. -/
theorem cell2_meet : iter 186 11708434 = iter 186 105375905 := by
  decide +kernel
/-- Cell 3 at j = 2540: u = 11 + 2540*16 = 40651, B = 23415058, arrivals 85/85. -/
theorem cell3_arrivals :
    iter 85 23415058 = 1 ∧ iter 85 210735521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23415058 ↔ P 210735521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 1782101. -/
theorem cell3_meet : iter 37 23415058 = iter 37 210735521 := by
  decide +kernel
/-- Cell 4 at j = 2540: u = 19 + 2540*32 = 81299, B = 46828306, arrivals 116/70. -/
theorem cell4_arrivals :
    iter 116 46828306 = 1 ∧ iter 70 421454753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46828306 ↔ P 421454753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 46828306 = iter 115 421454753 := by
  decide +kernel
/-- Cell 5 at j = 2540: u = 3 + 2540*64 = 162563, B = 93636370, arrivals 209/136. -/
theorem cell5_arrivals :
    iter 209 93636370 = 1 ∧ iter 136 842727329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93636370 ↔ P 842727329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 93636370 ≠ iter k 842727329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2540: u = 99 + 2540*128 = 325219, B = 187326226, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 187326226 = 1 ∧ iter 164 1685936033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187326226 ↔ P 1685936033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 74, value 4466. -/
theorem cell6_meet : iter 74 187326226 = iter 74 1685936033 := by
  decide +kernel
/-- Cell 7 at j = 2540: u = 35 + 2540*256 = 650275, B = 374558482, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 374558482 = 1 ∧ iter 108 3371026337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374558482 ↔ P 3371026337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37498142. -/
theorem cell7_meet : iter 16 374558482 = iter 16 3371026337 := by
  decide +kernel
/-- Cell 8 at j = 2540: u = 419 + 2540*512 = 1300899, B = 749317906, arrivals 123/166. -/
theorem cell8_arrivals :
    iter 123 749317906 = 1 ∧ iter 166 6743861153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749317906 ↔ P 6743861153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 749317906 ≠ iter k 6743861153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2540: u = 675 + 2540*1024 = 2601635, B = 1498541842, arrivals 124/167. -/
theorem cell9_arrivals :
    iter 124 1498541842 = 1 ∧ iter 167 13486876577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1498541842 ↔ P 13486876577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1498541842 ≠ iter k 13486876577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2540: u = 163 + 2540*2048 = 5202083, B = 2996399890, arrivals 111/157. -/
theorem cell10_arrivals :
    iter 111 2996399890 = 1 ∧ iter 157 26967599009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2996399890 ↔ P 26967599009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 2996399890 = iter 156 26967599009 := by
  decide +kernel
/-- Cell 11 at j = 2540: u = 1187 + 2540*4096 = 10405027, B = 5993295634, arrivals 93/215. -/
theorem cell11_arrivals :
    iter 93 5993295634 = 1 ∧ iter 215 53939660705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5993295634 ↔ P 53939660705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 5993295634 = iter 214 53939660705 := by
  decide +kernel
/-- Cell 12 at j = 2540: u = 7331 + 2540*8192 = 20815011, B = 11989446418, arrivals 189/143. -/
theorem cell12_arrivals :
    iter 189 11989446418 = 1 ∧ iter 143 107905017761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11989446418 ↔ P 107905017761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11989446418 = iter 188 107905017761 := by
  decide +kernel
/-- Cell 13 at j = 2540: u = 3235 + 2540*16384 = 41618595, B = 23972310802, arrivals 198/244. -/
theorem cell13_arrivals :
    iter 198 23972310802 = 1 ∧ iter 244 215750797217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23972310802 ↔ P 215750797217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 243, value 2. -/
theorem cell13_meet : iter 243 23972310802 = iter 243 215750797217 := by
  decide +kernel
/-- Cell 14 at j = 2540: u = 11427 + 2540*32768 = 83242147, B = 47947476754, arrivals 256/226. -/
theorem cell14_arrivals :
    iter 256 47947476754 = 1 ∧ iter 226 431527290785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47947476754 ↔ P 431527290785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 255, value 2. -/
theorem cell14_meet : iter 255 47947476754 = iter 255 431527290785 := by
  decide +kernel
/-- Cell 16 at j = 2540: u = 27811 + 2540*131072 = 332950691, B = 191779598098, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 191779598098 = 1 ∧ iter 201 1726016382881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191779598098 ↔ P 1726016382881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 11. -/
theorem cell16_meet : iter 191 191779598098 = iter 191 1726016382881 := by
  decide +kernel
/-- Cell 17 at j = 2540: u = 224419 + 2540*262144 = 666070179, B = 383656423186, arrivals 102/167. -/
theorem cell17_arrivals :
    iter 102 383656423186 = 1 ∧ iter 167 3452907808673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383656423186 ↔ P 3452907808673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 383656423186 ≠ iter k 3452907808673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2540: u = 93347 + 2540*524288 = 1331784867, B = 767108083474, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 767108083474 = 1 ∧ iter 149 6903972751265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767108083474 ↔ P 6903972751265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 16035617. -/
theorem cell18_meet : iter 52 767108083474 = iter 52 6903972751265 := by
  decide +kernel
/-- Cell 28 at j = 2540: u = 409824419 + 2540*452984832 = 1150991297699, B = 662970987474706, arrivals 254/173. -/
theorem cell28_arrivals :
    iter 254 662970987474706 = 1 ∧ iter 173 5966738887272353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662970987474706 ↔ P 5966738887272353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 662970987474706 ≠ iter k 5966738887272353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2540: [0, 1, 5, 8, 9, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2926162 ≠ iter k 26335457 ∧
    iter k 5852818 ≠ iter k 52675361 ∧
    iter k 93636370 ≠ iter k 842727329 ∧
    iter k 749317906 ≠ iter k 6743861153 ∧
    iter k 1498541842 ≠ iter k 13486876577 ∧
    iter k 383656423186 ≠ iter k 3452907808673 ∧
    iter k 662970987474706 ≠ iter k 5966738887272353 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2540
