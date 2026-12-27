set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2318.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2318, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2318 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2318.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2318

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










/-- Cell 0 at j = 2318: u = 0 + 2318*2 = 4636, B = 2670418, arrivals 134/131. -/
theorem cell0_arrivals :
    iter 134 2670418 = 1 ∧ iter 131 24033761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2670418 ↔ P 24033761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2670418 ≠ iter k 24033761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2318: u = 1 + 2318*4 = 9273, B = 5341330, arrivals 132/170. -/
theorem cell1_arrivals :
    iter 132 5341330 = 1 ∧ iter 170 48071969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5341330 ↔ P 48071969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5341330 = iter 169 48071969 := by
  decide +kernel
/-- Cell 2 at j = 2318: u = 7 + 2318*8 = 18551, B = 10685458, arrivals 125/171. -/
theorem cell2_arrivals :
    iter 125 10685458 = 1 ∧ iter 171 96169121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10685458 ↔ P 96169121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 170, value 2. -/
theorem cell2_meet : iter 170 10685458 = iter 170 96169121 := by
  decide +kernel
/-- Cell 3 at j = 2318: u = 11 + 2318*16 = 37099, B = 21369106, arrivals 137/237. -/
theorem cell3_arrivals :
    iter 137 21369106 = 1 ∧ iter 237 192321953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21369106 ↔ P 192321953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 236, value 2. -/
theorem cell3_meet : iter 236 21369106 = iter 236 192321953 := by
  decide +kernel
/-- Cell 4 at j = 2318: u = 19 + 2318*32 = 74195, B = 42736402, arrivals 84/73. -/
theorem cell4_arrivals :
    iter 84 42736402 = 1 ∧ iter 73 384627617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42736402 ↔ P 384627617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42736402 ≠ iter k 384627617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2318: u = 3 + 2318*64 = 148355, B = 85452562, arrivals 128/174. -/
theorem cell5_arrivals :
    iter 128 85452562 = 1 ∧ iter 174 769073057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85452562 ↔ P 769073057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 173, value 2. -/
theorem cell5_meet : iter 173 85452562 = iter 173 769073057 := by
  decide +kernel
/-- Cell 6 at j = 2318: u = 99 + 2318*128 = 296803, B = 170958610, arrivals 118/102. -/
theorem cell6_arrivals :
    iter 118 170958610 = 1 ∧ iter 102 1538627489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170958610 ↔ P 1538627489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 170958610 = iter 117 1538627489 := by
  decide +kernel
/-- Cell 7 at j = 2318: u = 35 + 2318*256 = 593443, B = 341823250, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 341823250 = 1 ∧ iter 111 3076409249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341823250 ↔ P 3076409249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 16241573. -/
theorem cell7_meet : iter 25 341823250 = iter 25 3076409249 := by
  decide +kernel
/-- Cell 8 at j = 2318: u = 419 + 2318*512 = 1187235, B = 683847442, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 683847442 = 1 ∧ iter 88 6154626977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683847442 ↔ P 6154626977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 77019707. -/
theorem cell8_meet : iter 19 683847442 = iter 19 6154626977 := by
  decide +kernel
/-- Cell 9 at j = 2318: u = 675 + 2318*1024 = 2374307, B = 1367600914, arrivals 89/178. -/
theorem cell9_arrivals :
    iter 89 1367600914 = 1 ∧ iter 178 12308408225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1367600914 ↔ P 12308408225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1367600914 ≠ iter k 12308408225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2318: u = 163 + 2318*2048 = 4747427, B = 2734518034, arrivals 122/144. -/
theorem cell10_arrivals :
    iter 122 2734518034 = 1 ∧ iter 144 24610662305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2734518034 ↔ P 24610662305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2734518034 = iter 143 24610662305 := by
  decide +kernel
/-- Cell 11 at j = 2318: u = 1187 + 2318*4096 = 9495715, B = 5469531922, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 5469531922 = 1 ∧ iter 180 49225787297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5469531922 ↔ P 49225787297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 162794. -/
theorem cell11_meet : iter 61 5469531922 = iter 61 49225787297 := by
  decide +kernel
/-- Cell 12 at j = 2318: u = 7331 + 2318*8192 = 18996387, B = 10941918994, arrivals 135/143. -/
theorem cell12_arrivals :
    iter 135 10941918994 = 1 ∧ iter 143 98477270945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10941918994 ↔ P 98477270945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 10941918994 = iter 142 98477270945 := by
  decide +kernel
/-- Cell 13 at j = 2318: u = 3235 + 2318*16384 = 37981347, B = 21877255954, arrivals 220/182. -/
theorem cell13_arrivals :
    iter 220 21877255954 = 1 ∧ iter 182 196895303585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21877255954 ↔ P 196895303585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 21877255954 = iter 219 196895303585 := by
  decide +kernel
/-- Cell 14 at j = 2318: u = 11427 + 2318*32768 = 75967651, B = 43757367058, arrivals 183/210. -/
theorem cell14_arrivals :
    iter 183 43757367058 = 1 ∧ iter 210 393816303521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43757367058 ↔ P 393816303521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43757367058 ≠ iter k 393816303521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2318: u = 27811 + 2318*131072 = 303852707, B = 175019159314, arrivals 223/147. -/
theorem cell16_arrivals :
    iter 223 175019159314 = 1 ∧ iter 147 1575172433825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175019159314 ↔ P 1575172433825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 222, value 2. -/
theorem cell16_meet : iter 222 175019159314 = iter 222 1575172433825 := by
  decide +kernel
/-- Cell 17 at j = 2318: u = 224419 + 2318*262144 = 607874211, B = 350135545618, arrivals 97/129. -/
theorem cell17_arrivals :
    iter 97 350135545618 = 1 ∧ iter 129 3151219910561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350135545618 ↔ P 3151219910561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 2. -/
theorem cell17_meet : iter 128 350135545618 = iter 128 3151219910561 := by
  decide +kernel
/-- Cell 18 at j = 2318: u = 93347 + 2318*524288 = 1215392931, B = 700066328338, arrivals 122/263. -/
theorem cell18_arrivals :
    iter 122 700066328338 = 1 ∧ iter 263 6300596955041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700066328338 ↔ P 6300596955041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 700066328338 ≠ iter k 6300596955041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2318: u = 409824419 + 2318*452984832 = 1050428664995, B = 605046911037202, arrivals 238/295. -/
theorem cell28_arrivals :
    iter 238 605046911037202 = 1 ∧ iter 295 5445422199334817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605046911037202 ↔ P 5445422199334817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 605046911037202 ≠ iter k 5445422199334817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2318: [0, 4, 9, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2670418 ≠ iter k 24033761 ∧
    iter k 42736402 ≠ iter k 384627617 ∧
    iter k 1367600914 ≠ iter k 12308408225 ∧
    iter k 43757367058 ≠ iter k 393816303521 ∧
    iter k 700066328338 ≠ iter k 6300596955041 ∧
    iter k 605046911037202 ≠ iter k 5445422199334817 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2318
