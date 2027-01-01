set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3489.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3489, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3489 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3489.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3489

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










/-- Cell 0 at j = 3489: u = 0 + 3489*2 = 6978, B = 4019410, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 4019410 = 1 ∧ iter 95 36174689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4019410 ↔ P 36174689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 1154. -/
theorem cell0_meet : iter 72 4019410 = iter 72 36174689 := by
  decide +kernel
/-- Cell 1 at j = 3489: u = 1 + 3489*4 = 13957, B = 8039314, arrivals 123/169. -/
theorem cell1_arrivals :
    iter 123 8039314 = 1 ∧ iter 169 72353825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8039314 ↔ P 72353825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 8039314 = iter 168 72353825 := by
  decide +kernel
/-- Cell 2 at j = 3489: u = 7 + 3489*8 = 27919, B = 16081426, arrivals 170/170. -/
theorem cell2_arrivals :
    iter 170 16081426 = 1 ∧ iter 170 144732833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16081426 ↔ P 144732833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 20. -/
theorem cell2_meet : iter 164 16081426 = iter 164 144732833 := by
  decide +kernel
/-- Cell 3 at j = 3489: u = 11 + 3489*16 = 55835, B = 32161042, arrivals 125/117. -/
theorem cell3_arrivals :
    iter 125 32161042 = 1 ∧ iter 117 289449377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32161042 ↔ P 289449377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 32161042 = iter 124 289449377 := by
  decide +kernel
/-- Cell 4 at j = 3489: u = 19 + 3489*32 = 111667, B = 64320274, arrivals 115/99. -/
theorem cell4_arrivals :
    iter 115 64320274 = 1 ∧ iter 99 578882465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64320274 ↔ P 578882465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 64320274 = iter 114 578882465 := by
  decide +kernel
/-- Cell 5 at j = 3489: u = 3 + 3489*64 = 223299, B = 128620306, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 128620306 = 1 ∧ iter 100 1157582753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128620306 ↔ P 1157582753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 57359. -/
theorem cell5_meet : iter 46 128620306 = iter 46 1157582753 := by
  decide +kernel
/-- Cell 6 at j = 3489: u = 99 + 3489*128 = 446691, B = 257294098, arrivals 212/166. -/
theorem cell6_arrivals :
    iter 212 257294098 = 1 ∧ iter 166 2315646881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257294098 ↔ P 2315646881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 257294098 = iter 211 2315646881 := by
  decide +kernel
/-- Cell 7 at j = 3489: u = 35 + 3489*256 = 893219, B = 514494226, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 514494226 = 1 ∧ iter 99 4630448033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514494226 ↔ P 4630448033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 77261276. -/
theorem cell7_meet : iter 17 514494226 = iter 17 4630448033 := by
  decide +kernel
/-- Cell 8 at j = 3489: u = 419 + 3489*512 = 1786787, B = 1029189394, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 1029189394 = 1 ∧ iter 103 9262704545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029189394 ↔ P 9262704545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 130403864. -/
theorem cell8_meet : iter 22 1029189394 = iter 22 9262704545 := by
  decide +kernel
/-- Cell 9 at j = 3489: u = 675 + 3489*1024 = 3573411, B = 2058284818, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 2058284818 = 1 ∧ iter 104 18524563361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2058284818 ↔ P 18524563361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 8703011. -/
theorem cell9_meet : iter 38 2058284818 = iter 38 18524563361 := by
  decide +kernel
/-- Cell 10 at j = 3489: u = 163 + 3489*2048 = 7145635, B = 4115885842, arrivals 170/121. -/
theorem cell10_arrivals :
    iter 170 4115885842 = 1 ∧ iter 121 37042972577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4115885842 ↔ P 37042972577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4115885842 ≠ iter k 37042972577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3489: u = 1187 + 3489*4096 = 14292131, B = 8232267538, arrivals 217/114. -/
theorem cell11_arrivals :
    iter 217 8232267538 = 1 ∧ iter 114 74090407841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8232267538 ↔ P 74090407841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8232267538 ≠ iter k 74090407841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3489: u = 7331 + 3489*8192 = 28589219, B = 16467390226, arrivals 161/226. -/
theorem cell12_arrivals :
    iter 161 16467390226 = 1 ∧ iter 226 148206512033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16467390226 ↔ P 148206512033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16467390226 ≠ iter k 148206512033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3489: u = 3235 + 3489*16384 = 57167011, B = 32928198418, arrivals 181/238. -/
theorem cell13_arrivals :
    iter 181 32928198418 = 1 ∧ iter 238 296353785761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32928198418 ↔ P 296353785761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32928198418 ≠ iter k 296353785761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3489: u = 11427 + 3489*32768 = 114338979, B = 65859251986, arrivals 128/174. -/
theorem cell14_arrivals :
    iter 128 65859251986 = 1 ∧ iter 174 592733267873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65859251986 ↔ P 592733267873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 65859251986 = iter 173 592733267873 := by
  decide +kernel
/-- Cell 16 at j = 3489: u = 27811 + 3489*131072 = 457338019, B = 263426699026, arrivals 130/176. -/
theorem cell16_arrivals :
    iter 130 263426699026 = 1 ∧ iter 176 2370840291233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263426699026 ↔ P 2370840291233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 263426699026 = iter 175 2370840291233 := by
  decide +kernel
/-- Cell 17 at j = 3489: u = 224419 + 3489*262144 = 914844835, B = 526950625042, arrivals 166/166. -/
theorem cell17_arrivals :
    iter 166 526950625042 = 1 ∧ iter 166 4742555625377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526950625042 ↔ P 4742555625377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 113, value 79670. -/
theorem cell17_meet : iter 113 526950625042 = iter 113 4742555625377 := by
  decide +kernel
/-- Cell 18 at j = 3489: u = 93347 + 3489*524288 = 1829334179, B = 1053696487186, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 1053696487186 = 1 ∧ iter 178 9483268384673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053696487186 ↔ P 9483268384673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 1766099. -/
theorem cell18_meet : iter 81 1053696487186 = iter 81 9483268384673 := by
  decide +kernel
/-- Cell 28 at j = 3489: u = 409824419 + 3489*452984832 = 1580873903267, B = 910583368281874, arrivals 221/172. -/
theorem cell28_arrivals :
    iter 221 910583368281874 = 1 ∧ iter 172 8195250314536865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910583368281874 ↔ P 8195250314536865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 910583368281874 ≠ iter k 8195250314536865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3489: [10, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4115885842 ≠ iter k 37042972577 ∧
    iter k 8232267538 ≠ iter k 74090407841 ∧
    iter k 16467390226 ≠ iter k 148206512033 ∧
    iter k 32928198418 ≠ iter k 296353785761 ∧
    iter k 910583368281874 ≠ iter k 8195250314536865 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3489
