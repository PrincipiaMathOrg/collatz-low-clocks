set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2871.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2871, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2871 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2871.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2871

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










/-- Cell 0 at j = 2871: u = 0 + 2871*2 = 5742, B = 3307474, arrivals 98/109. -/
theorem cell0_arrivals :
    iter 98 3307474 = 1 ∧ iter 109 29767265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3307474 ↔ P 29767265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3307474 ≠ iter k 29767265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2871: u = 1 + 2871*4 = 11485, B = 6615442, arrivals 118/126. -/
theorem cell1_arrivals :
    iter 118 6615442 = 1 ∧ iter 126 59538977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6615442 ↔ P 59538977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 6615442 = iter 125 59538977 := by
  decide +kernel
/-- Cell 2 at j = 2871: u = 7 + 2871*8 = 22975, B = 13233682, arrivals 100/65. -/
theorem cell2_arrivals :
    iter 100 13233682 = 1 ∧ iter 65 119103137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13233682 ↔ P 119103137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13233682 ≠ iter k 119103137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2871: u = 11 + 2871*16 = 45947, B = 26465554, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 26465554 = 1 ∧ iter 158 238189985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26465554 ↔ P 238189985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 4259. -/
theorem cell3_meet : iter 76 26465554 = iter 76 238189985 := by
  decide +kernel
/-- Cell 4 at j = 2871: u = 19 + 2871*32 = 91891, B = 52929298, arrivals 102/178. -/
theorem cell4_arrivals :
    iter 102 52929298 = 1 ∧ iter 178 476363681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52929298 ↔ P 476363681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 52929298 = iter 177 476363681 := by
  decide +kernel
/-- Cell 5 at j = 2871: u = 3 + 2871*64 = 183747, B = 105838354, arrivals 141/168. -/
theorem cell5_arrivals :
    iter 141 105838354 = 1 ∧ iter 168 952545185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105838354 ↔ P 952545185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 105838354 ≠ iter k 952545185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2871: u = 99 + 2871*128 = 367587, B = 211730194, arrivals 142/180. -/
theorem cell6_arrivals :
    iter 142 211730194 = 1 ∧ iter 180 1905571745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211730194 ↔ P 1905571745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 211730194 = iter 179 1905571745 := by
  decide +kernel
/-- Cell 7 at j = 2871: u = 35 + 2871*256 = 735011, B = 423366418, arrivals 170/162. -/
theorem cell7_arrivals :
    iter 170 423366418 = 1 ∧ iter 162 3810297761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423366418 ↔ P 3810297761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 423366418 = iter 169 3810297761 := by
  decide +kernel
/-- Cell 8 at j = 2871: u = 419 + 2871*512 = 1470371, B = 846933778, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 846933778 = 1 ∧ iter 182 7622404001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846933778 ↔ P 7622404001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 110259245. -/
theorem cell8_meet : iter 60 846933778 = iter 60 7622404001 := by
  decide +kernel
/-- Cell 9 at j = 2871: u = 675 + 2871*1024 = 2940579, B = 1693773586, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 1693773586 = 1 ∧ iter 107 15243962273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1693773586 ↔ P 15243962273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 17884190. -/
theorem cell9_meet : iter 24 1693773586 = iter 24 15243962273 := by
  decide +kernel
/-- Cell 10 at j = 2871: u = 163 + 2871*2048 = 5879971, B = 3386863378, arrivals 89/165. -/
theorem cell10_arrivals :
    iter 89 3386863378 = 1 ∧ iter 165 30481770401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3386863378 ↔ P 30481770401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3386863378 = iter 164 30481770401 := by
  decide +kernel
/-- Cell 11 at j = 2871: u = 1187 + 2871*4096 = 11760803, B = 6774222610, arrivals 277/128. -/
theorem cell11_arrivals :
    iter 277 6774222610 = 1 ∧ iter 128 60968003489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6774222610 ↔ P 60968003489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6774222610 ≠ iter k 60968003489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2871: u = 7331 + 2871*8192 = 23526563, B = 13551300370, arrivals 75/110. -/
theorem cell12_arrivals :
    iter 75 13551300370 = 1 ∧ iter 110 121961703329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13551300370 ↔ P 121961703329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13551300370 ≠ iter k 121961703329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2871: u = 3235 + 2871*16384 = 47041699, B = 27096018706, arrivals 141/168. -/
theorem cell13_arrivals :
    iter 141 27096018706 = 1 ∧ iter 168 243864168353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27096018706 ↔ P 243864168353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27096018706 ≠ iter k 243864168353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2871: u = 11427 + 2871*32768 = 94088355, B = 54194892562, arrivals 169/150. -/
theorem cell14_arrivals :
    iter 169 54194892562 = 1 ∧ iter 150 487754033057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54194892562 ↔ P 487754033057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54194892562 ≠ iter k 487754033057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2871: u = 27811 + 2871*131072 = 376335523, B = 216769261330, arrivals 95/95. -/
theorem cell16_arrivals :
    iter 95 216769261330 = 1 ∧ iter 95 1950923351969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216769261330 ↔ P 1950923351969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 241398965. -/
theorem cell16_meet : iter 32 216769261330 = iter 32 1950923351969 := by
  decide +kernel
/-- Cell 17 at j = 2871: u = 224419 + 2871*262144 = 752839843, B = 433635749650, arrivals 118/118. -/
theorem cell17_arrivals :
    iter 118 433635749650 = 1 ∧ iter 118 3902721746849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433635749650 ↔ P 3902721746849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 287138. -/
theorem cell17_meet : iter 76 433635749650 = iter 76 3902721746849 := by
  decide +kernel
/-- Cell 18 at j = 2871: u = 93347 + 2871*524288 = 1505324195, B = 867066736402, arrivals 173/181. -/
theorem cell18_arrivals :
    iter 173 867066736402 = 1 ∧ iter 181 7803600627617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867066736402 ↔ P 7803600627617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 867066736402 = iter 180 7803600627617 := by
  decide +kernel
/-- Cell 28 at j = 2871: u = 409824419 + 2871*452984832 = 1300929277091, B = 749335263604498, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 749335263604498 = 1 ∧ iter 224 6744017372440481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749335263604498 ↔ P 6744017372440481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 88011145712. -/
theorem cell28_meet : iter 40 749335263604498 = iter 40 6744017372440481 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2871: [0, 2, 5, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3307474 ≠ iter k 29767265 ∧
    iter k 13233682 ≠ iter k 119103137 ∧
    iter k 105838354 ≠ iter k 952545185 ∧
    iter k 6774222610 ≠ iter k 60968003489 ∧
    iter k 13551300370 ≠ iter k 121961703329 ∧
    iter k 27096018706 ≠ iter k 243864168353 ∧
    iter k 54194892562 ≠ iter k 487754033057 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2871
