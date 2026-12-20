set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 956.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 956, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 956 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 956.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ956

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










/-- Cell 0 at j = 956: u = 0 + 956*2 = 1912, B = 1101394, arrivals 117/125. -/
theorem cell0_arrivals :
    iter 117 1101394 = 1 ∧ iter 125 9912545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101394 ↔ P 9912545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 1101394 = iter 124 9912545 := by
  decide +kernel
/-- Cell 1 at j = 956: u = 1 + 956*4 = 3825, B = 2203282, arrivals 118/202. -/
theorem cell1_arrivals :
    iter 118 2203282 = 1 ∧ iter 202 19829537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2203282 ↔ P 19829537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 201, value 2. -/
theorem cell1_meet : iter 201 2203282 = iter 201 19829537 := by
  decide +kernel
/-- Cell 2 at j = 956: u = 7 + 956*8 = 7655, B = 4409362, arrivals 81/103. -/
theorem cell2_arrivals :
    iter 81 4409362 = 1 ∧ iter 103 39684257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4409362 ↔ P 39684257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 4409362 = iter 102 39684257 := by
  decide +kernel
/-- Cell 3 at j = 956: u = 11 + 956*16 = 15307, B = 8816914, arrivals 158/177. -/
theorem cell3_arrivals :
    iter 158 8816914 = 1 ∧ iter 177 79352225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8816914 ↔ P 79352225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8816914 ≠ iter k 79352225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 956: u = 19 + 956*32 = 30611, B = 17632018, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 17632018 = 1 ∧ iter 113 158688161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17632018 ↔ P 158688161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 1117037. -/
theorem cell4_meet : iter 23 17632018 = iter 23 158688161 := by
  decide +kernel
/-- Cell 5 at j = 956: u = 3 + 956*64 = 61187, B = 35243794, arrivals 114/130. -/
theorem cell5_arrivals :
    iter 114 35243794 = 1 ∧ iter 130 317194145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35243794 ↔ P 317194145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 35243794 = iter 129 317194145 := by
  decide +kernel
/-- Cell 6 at j = 956: u = 99 + 956*128 = 122467, B = 70541074, arrivals 161/123. -/
theorem cell6_arrivals :
    iter 161 70541074 = 1 ∧ iter 123 634869665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70541074 ↔ P 634869665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 70541074 = iter 160 634869665 := by
  decide +kernel
/-- Cell 7 at j = 956: u = 35 + 956*256 = 244771, B = 140988178, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 140988178 = 1 ∧ iter 124 1268893601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140988178 ↔ P 1268893601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14114738. -/
theorem cell7_meet : iter 16 140988178 = iter 16 1268893601 := by
  decide +kernel
/-- Cell 8 at j = 956: u = 419 + 956*512 = 489891, B = 282177298, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 282177298 = 1 ∧ iter 182 2539595681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282177298 ↔ P 2539595681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 424703. -/
theorem cell8_meet : iter 49 282177298 = iter 49 2539595681 := by
  decide +kernel
/-- Cell 9 at j = 956: u = 675 + 956*1024 = 979619, B = 564260626, arrivals 137/210. -/
theorem cell9_arrivals :
    iter 137 564260626 = 1 ∧ iter 210 5078345633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564260626 ↔ P 5078345633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 564260626 ≠ iter k 5078345633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 956: u = 163 + 956*2048 = 1958051, B = 1127837458, arrivals 127/295. -/
theorem cell10_arrivals :
    iter 127 1127837458 = 1 ∧ iter 295 10150537121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127837458 ↔ P 10150537121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 294, value 2. -/
theorem cell10_meet : iter 294 1127837458 = iter 294 10150537121 := by
  decide +kernel
/-- Cell 11 at j = 956: u = 1187 + 956*4096 = 3916963, B = 2256170770, arrivals 212/147. -/
theorem cell11_arrivals :
    iter 212 2256170770 = 1 ∧ iter 147 20305536929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2256170770 ↔ P 20305536929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2256170770 ≠ iter k 20305536929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 956: u = 7331 + 956*8192 = 7838883, B = 4515196690, arrivals 91/278. -/
theorem cell12_arrivals :
    iter 91 4515196690 = 1 ∧ iter 278 40636770209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4515196690 ↔ P 40636770209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4515196690 ≠ iter k 40636770209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 956: u = 3235 + 956*16384 = 15666339, B = 9023811346, arrivals 195/195. -/
theorem cell13_arrivals :
    iter 195 9023811346 = 1 ∧ iter 195 81214302113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9023811346 ↔ P 81214302113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 101. -/
theorem cell13_meet : iter 177 9023811346 = iter 177 81214302113 := by
  decide +kernel
/-- Cell 14 at j = 956: u = 11427 + 956*32768 = 31337635, B = 18050477842, arrivals 215/112. -/
theorem cell14_arrivals :
    iter 215 18050477842 = 1 ∧ iter 112 162454300577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18050477842 ↔ P 162454300577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18050477842 ≠ iter k 162454300577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 956: u = 27811 + 956*131072 = 125332643, B = 72191602450, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 72191602450 = 1 ∧ iter 198 649724422049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72191602450 ↔ P 649724422049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 160788278. -/
theorem cell16_meet : iter 31 72191602450 = iter 31 649724422049 := by
  decide +kernel
/-- Cell 17 at j = 956: u = 224419 + 956*262144 = 250834083, B = 144480431890, arrivals 126/115. -/
theorem cell17_arrivals :
    iter 126 144480431890 = 1 ∧ iter 115 1300323887009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144480431890 ↔ P 1300323887009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 144480431890 ≠ iter k 1300323887009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 956: u = 93347 + 956*524288 = 501312675, B = 288756100882, arrivals 162/211. -/
theorem cell18_arrivals :
    iter 162 288756100882 = 1 ∧ iter 211 2598804907937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288756100882 ↔ P 2598804907937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 288756100882 ≠ iter k 2598804907937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 956: u = 409824419 + 956*452984832 = 433463323811, B = 249674874515218, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 249674874515218 = 1 ∧ iter 205 2247073870636961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249674874515218 ↔ P 2247073870636961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 17614799390. -/
theorem cell28_meet : iter 55 249674874515218 = iter 55 2247073870636961 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 956: [3, 9, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8816914 ≠ iter k 79352225 ∧
    iter k 564260626 ≠ iter k 5078345633 ∧
    iter k 2256170770 ≠ iter k 20305536929 ∧
    iter k 4515196690 ≠ iter k 40636770209 ∧
    iter k 18050477842 ≠ iter k 162454300577 ∧
    iter k 144480431890 ≠ iter k 1300323887009 ∧
    iter k 288756100882 ≠ iter k 2598804907937 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ956
