set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3856.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3856, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3856 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3856.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3856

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










/-- Cell 0 at j = 3856: u = 0 + 3856*2 = 7712, B = 4442194, arrivals 184/184. -/
theorem cell0_arrivals :
    iter 184 4442194 = 1 ∧ iter 184 39979745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4442194 ↔ P 39979745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 200351. -/
theorem cell0_meet : iter 33 4442194 = iter 33 39979745 := by
  decide +kernel
/-- Cell 1 at j = 3856: u = 1 + 3856*4 = 15425, B = 8884882, arrivals 96/85. -/
theorem cell1_arrivals :
    iter 96 8884882 = 1 ∧ iter 85 79963937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8884882 ↔ P 79963937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8884882 ≠ iter k 79963937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3856: u = 7 + 3856*8 = 30855, B = 17772562, arrivals 186/97. -/
theorem cell2_arrivals :
    iter 186 17772562 = 1 ∧ iter 97 159953057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17772562 ↔ P 159953057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17772562 ≠ iter k 159953057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3856: u = 11 + 3856*16 = 61707, B = 35543314, arrivals 187/122. -/
theorem cell3_arrivals :
    iter 187 35543314 = 1 ∧ iter 122 319889825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35543314 ↔ P 319889825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35543314 ≠ iter k 319889825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3856: u = 19 + 3856*32 = 123411, B = 71084818, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 71084818 = 1 ∧ iter 123 639763361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71084818 ↔ P 639763361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 1501139. -/
theorem cell4_meet : iter 23 71084818 = iter 23 639763361 := by
  decide +kernel
/-- Cell 5 at j = 3856: u = 3 + 3856*64 = 246787, B = 142149394, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 142149394 = 1 ∧ iter 86 1279344545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142149394 ↔ P 1279344545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 126785. -/
theorem cell5_meet : iter 45 142149394 = iter 45 1279344545 := by
  decide +kernel
/-- Cell 6 at j = 3856: u = 99 + 3856*128 = 493667, B = 284352274, arrivals 90/101. -/
theorem cell6_arrivals :
    iter 90 284352274 = 1 ∧ iter 101 2559170465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284352274 ↔ P 2559170465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 284352274 ≠ iter k 2559170465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3856: u = 35 + 3856*256 = 987171, B = 568610578, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 568610578 = 1 ∧ iter 88 5117495201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568610578 ↔ P 5117495201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56925263. -/
theorem cell7_meet : iter 16 568610578 = iter 16 5117495201 := by
  decide +kernel
/-- Cell 8 at j = 3856: u = 419 + 3856*512 = 1974691, B = 1137422098, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1137422098 = 1 ∧ iter 135 10236798881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137422098 ↔ P 10236798881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 85402982. -/
theorem cell8_meet : iter 18 1137422098 = iter 18 10236798881 := by
  decide +kernel
/-- Cell 9 at j = 3856: u = 675 + 3856*1024 = 3949219, B = 2274750226, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 2274750226 = 1 ∧ iter 193 20472752033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2274750226 ↔ P 20472752033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 30398537. -/
theorem cell9_meet : iter 30 2274750226 = iter 30 20472752033 := by
  decide +kernel
/-- Cell 10 at j = 3856: u = 163 + 3856*2048 = 7897251, B = 4548816658, arrivals 64/221. -/
theorem cell10_arrivals :
    iter 64 4548816658 = 1 ∧ iter 221 40939349921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4548816658 ↔ P 40939349921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4548816658 ≠ iter k 40939349921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3856: u = 1187 + 3856*4096 = 15795363, B = 9098129170, arrivals 106/160. -/
theorem cell11_arrivals :
    iter 106 9098129170 = 1 ∧ iter 160 81883162529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9098129170 ↔ P 81883162529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 9098129170 = iter 159 81883162529 := by
  decide +kernel
/-- Cell 12 at j = 3856: u = 7331 + 3856*8192 = 31595683, B = 18199113490, arrivals 234/196. -/
theorem cell12_arrivals :
    iter 234 18199113490 = 1 ∧ iter 196 163792021409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18199113490 ↔ P 163792021409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 18199113490 = iter 233 163792021409 := by
  decide +kernel
/-- Cell 13 at j = 3856: u = 3235 + 3856*16384 = 63179939, B = 36391644946, arrivals 162/140. -/
theorem cell13_arrivals :
    iter 162 36391644946 = 1 ∧ iter 140 327524804513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36391644946 ↔ P 327524804513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 36391644946 = iter 161 327524804513 := by
  decide +kernel
/-- Cell 14 at j = 3856: u = 11427 + 3856*32768 = 126364835, B = 72786145042, arrivals 141/198. -/
theorem cell14_arrivals :
    iter 141 72786145042 = 1 ∧ iter 198 655075305377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72786145042 ↔ P 655075305377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72786145042 ≠ iter k 655075305377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3856: u = 27811 + 3856*131072 = 505441443, B = 291134271250, arrivals 165/211. -/
theorem cell16_arrivals :
    iter 165 291134271250 = 1 ∧ iter 211 2620208441249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291134271250 ↔ P 2620208441249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 291134271250 = iter 210 2620208441249 := by
  decide +kernel
/-- Cell 17 at j = 3856: u = 224419 + 3856*262144 = 1011051683, B = 582365769490, arrivals 144/201. -/
theorem cell17_arrivals :
    iter 144 582365769490 = 1 ∧ iter 201 5241291925409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582365769490 ↔ P 5241291925409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 582365769490 ≠ iter k 5241291925409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3856: u = 93347 + 3856*524288 = 2021747875, B = 1164526776082, arrivals 129/202. -/
theorem cell18_arrivals :
    iter 129 1164526776082 = 1 ∧ iter 202 10480740984737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164526776082 ↔ P 10480740984737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1164526776082 ≠ iter k 10480740984737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3856: u = 409824419 + 3856*452984832 = 1747119336611, B = 1006340737888018, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1006340737888018 = 1 ∧ iter 234 9057066640992161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006340737888018 ↔ P 9057066640992161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 354591084737. -/
theorem cell28_meet : iter 40 1006340737888018 = iter 40 9057066640992161 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3856: [1, 2, 3, 6, 10, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8884882 ≠ iter k 79963937 ∧
    iter k 17772562 ≠ iter k 159953057 ∧
    iter k 35543314 ≠ iter k 319889825 ∧
    iter k 284352274 ≠ iter k 2559170465 ∧
    iter k 4548816658 ≠ iter k 40939349921 ∧
    iter k 72786145042 ≠ iter k 655075305377 ∧
    iter k 582365769490 ≠ iter k 5241291925409 ∧
    iter k 1164526776082 ≠ iter k 10480740984737 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3856
