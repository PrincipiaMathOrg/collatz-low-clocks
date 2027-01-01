/- Upper H1 shrinking-donor records arithmetic core (lean-aaedceefc140).
   Verification/formalization of kelvinleung's 44 upper records in
   n-ce81651342, not a new mechanism.  The physical contacts, original
   row_bounds affordability, selection membership and fixed-cofactor
   lifting enter only through explicit hypotheses of the consumer
   theorems; no callback is discharged. -/

namespace UpperH1ShrinkingDonors

/-- One compact upper receipt from n-ce81651342.  `site = -1` is the
genuine upper Shield geometry; `a2`, `b3` are the exponents in
`qperiod = 2^a2 * 3^b3`; clocks are `[i, j, v, w]`. -/
structure Record where
  site : Int
  qbase : Nat
  qperiod : Nat
  a2 : Nat
  b3 : Nat
  k : Nat
  A : Nat
  z : Int
  d : Int
  ci : Nat
  cj : Nat
  cv : Nat
  cw : Nat
  J : Nat
  neg : Int
  ol : Nat
  ou : Nat
  P : Nat
  bits : Nat
  U9 : Nat
deriving DecidableEq, Repr

/-- The 44 upper receipts, transcribed verbatim from n-ce81651342. -/
def records : List Record :=
[
  ⟨4778, 8563672, 9565938, 1, 14, 19, 25, -29399665661, 3, 19, 44, 6, 31, 60, -1375342, 28, 25, 3044, 68, 8⟩,
  ⟨4555, 86740, 708588, 2, 11, 16, 26, -31285784383, -4, 19, 45, 6, 32, 57, -1635950, 23, 27, 3039, 69, 6⟩,
  ⟨4545, 1333117100, 3099363912, 3, 18, 19, 32, -2101502486671, 3, 19, 51, 6, 38, 60, -1375342, 28, 25, 3044, 75, 8⟩,
  ⟨4236, 109952, 236196, 2, 10, 17, 24, -7933424323, 3, 19, 43, 6, 30, 60, -1375342, 28, 25, 3042, 67, 8⟩,
  ⟨4058, 1054852, 1417176, 3, 11, 16, 24, -9405804577, 3, 19, 43, 6, 30, 60, -1375342, 28, 25, 3041, 67, 8⟩,
  ⟨3921, 82808, 354294, 1, 11, 20, 27, -20277243563, -7, 19, 46, 27, 54, 59, -714094, 25, 32, 3045, 78, 7⟩,
  ⟨3842, 373480, 708588, 2, 11, 17, 26, -24031614733, -4, 19, 45, 6, 32, 57, -1635950, 23, 27, 3040, 69, 6⟩,
  ⟨3821, 5120568, 6377292, 2, 13, 18, 24, -7812439483, -7, 19, 43, 6, 30, 59, -714094, 25, 32, 3043, 67, 7⟩,
  ⟨3760, 953224060, 1549681956, 2, 18, 21, 36, -17131680494761, -4, 21, 57, 15, 51, 57, -1635950, 23, 27, 3044, 81, 6⟩,
  ⟨3693, 299995796, 3099363912, 3, 18, 22, 34, -9253298556127, -4, 19, 53, 6, 40, 57, -1635950, 23, 27, 3045, 77, 6⟩,
  ⟨3692, 7876218692, 9298091736, 3, 19, 23, 38, -146075770142665, -4, 19, 57, 6, 44, 57, -1635950, 23, 27, 3046, 81, 6⟩,
  ⟨3691, 988743332, 1033121304, 3, 17, 22, 35, -18224167575773, -7, 19, 54, 6, 41, 59, -714094, 25, 32, 3047, 78, 7⟩,
  ⟨3476, 397936, 2125764, 2, 12, 16, 28, -50227218523, -4, 19, 47, 21, 49, 57, -1635950, 23, 27, 3039, 73, 6⟩,
  ⟨3273, 59524, 236196, 2, 10, 15, 22, -1497292597, -4, 19, 41, 6, 28, 57, -1635950, 23, 27, 3038, 65, 6⟩,
  ⟨3246, 5472, 26244, 2, 8, 13, 21, -972812705, -4, 19, 40, 6, 27, 57, -1635950, 23, 27, 3036, 64, 6⟩,
  ⟨2995, 850188, 1062882, 1, 12, 17, 27, -45373514711, -3, 19, 46, 6, 33, 78, -680366, 37, 40, 3054, 70, 3⟩,
  ⟨2887, 73219420, 86093442, 1, 16, 17, 35, -5078442789821, -4, 19, 54, 27, 62, 57, -1635950, 23, 27, 3040, 86, 6⟩,
  ⟨2864, 19668760, 28697814, 1, 15, 18, 30, -379604001091, -4, 19, 49, 6, 36, 57, -1635950, 23, 27, 3041, 73, 6⟩,
  ⟨2803, 2033812, 4251528, 3, 12, 17, 25, -19204973909, 3, 19, 44, 6, 31, 60, -1375342, 28, 25, 3042, 68, 8⟩,
  ⟨2796, 194088, 354294, 1, 11, 17, 26, -21546019249, -4, 19, 45, 12, 38, 57, -1635950, 23, 27, 3040, 69, 6⟩,
  ⟨2734, 406956, 1062882, 1, 12, 21, 29, -84863736137, -4, 19, 48, 27, 56, 57, -1635950, 23, 27, 3044, 80, 6⟩,
  ⟨2643, 244846, 1062882, 1, 12, 17, 29, -84455405741, -7, 19, 48, 27, 56, 59, -714094, 25, 32, 3042, 80, 7⟩,
  ⟨2640, 15750882, 28697814, 1, 15, 20, 30, -600638002483, -4, 19, 49, 6, 36, 57, -1635950, 23, 27, 3043, 73, 6⟩,
  ⟨2630, 27908732, 38263752, 3, 14, 19, 31, -381127286951, -7, 19, 50, 24, 55, 59, -714094, 25, 32, 3044, 79, 7⟩,
  ⟨2589, 5881644, 19131876, 2, 14, 19, 29, -244358943005, -4, 19, 48, 6, 35, 57, -1635950, 23, 27, 3042, 72, 6⟩,
  ⟨2429, 2366238404, 3099363912, 3, 18, 22, 36, -17525556207319, -4, 19, 55, 15, 51, 57, -1635950, 23, 27, 3045, 79, 6⟩,
  ⟨2428, 644369564, 3099363912, 3, 18, 23, 37, -70919663547725, -4, 19, 56, 6, 43, 57, -1635950, 23, 27, 3046, 80, 6⟩,
  ⟨2427, 1677490868, 9298091736, 3, 19, 18, 39, -203186236293815, -4, 19, 58, 6, 45, 57, -1635950, 23, 27, 3041, 82, 6⟩,
  ⟨2426, 4776854780, 9298091736, 3, 19, 22, 39, -243856089547079, -4, 19, 58, 6, 45, 57, -1635950, 23, 27, 3045, 82, 6⟩,
  ⟨2425, 2710612172, 3099363912, 3, 18, 23, 34, -8123580410203, 3, 19, 53, 6, 40, 60, -1375342, 28, 25, 3048, 77, 8⟩,
  ⟨2200, 879076, 1062882, 1, 12, 16, 27, -28220147627, -4, 19, 46, 18, 45, 57, -1635950, 23, 27, 3039, 70, 6⟩,
  ⟨2179, 60496, 236196, 2, 10, 17, 23, -4647898145, -4, 19, 42, 6, 29, 57, -1635950, 23, 27, 3040, 66, 6⟩,
  ⟨2052, 437140, 5668704, 5, 11, 16, 23, -2097138809, -7, 19, 42, 15, 38, 59, -714094, 25, 32, 3041, 66, 7⟩,
  ⟨2021, 844084, 1417176, 3, 11, 14, 26, -3441661459, -4, 19, 45, 54, 80, 57, -1635950, 23, 27, 3037, 104, 6⟩,
  ⟨1462, 2523500, 3188646, 1, 13, 21, 30, -135227654437, -7, 19, 49, 33, 63, 59, -714094, 25, 32, 3046, 87, 7⟩,
  ⟨1457, 476468, 1062882, 1, 12, 20, 28, -29577573271, -7, 19, 47, 36, 64, 59, -714094, 25, 32, 3045, 88, 7⟩,
  ⟨770, 559132, 708588, 2, 11, 19, 26, -32060625361, -4, 19, 45, 6, 32, 57, -1635950, 23, 27, 3042, 69, 6⟩,
  ⟨646, 4575440, 6377292, 2, 13, 17, 28, -64679330053, -7, 19, 47, 15, 43, 59, -714094, 25, 32, 3042, 71, 7⟩,
  ⟨591, 88684, 236196, 2, 10, 14, 24, -8720245687, -4, 19, 43, 6, 30, 57, -1635950, 23, 27, 3037, 67, 6⟩,
  ⟨412, 300954, 1062882, 1, 12, 16, 21, -1125907079, -4, 19, 40, 6, 27, 57, -1635950, 23, 27, 3039, 64, 6⟩,
  ⟨231, 537904, 708588, 2, 11, 19, 29, -29240811605, -10, 19, 48, 54, 83, 67, -242926, 31, 41, 3050, 107, 4⟩,
  ⟨216, 774100, 2125764, 2, 12, 19, 30, -93736887709, -7, 19, 49, 42, 72, 59, -714094, 25, 32, 3044, 96, 7⟩,
  ⟨160, 550928, 708588, 2, 11, 18, 22, -2304321841, -3, 19, 41, 6, 28, 78, -680366, 37, 40, 3055, 65, 3⟩,
  ⟨-1, 110264380372, 66119763456, 9, 17, 24, 35, -21264728157857, 3, 19, 54, 6, 41, 60, -1375342, 28, 25, 3049, 78, 8⟩
]

theorem records_length : records.length = 44 := by decide +kernel

theorem sites_nodup : (records.map Record.site).Nodup := by decide +kernel

/-- Per-record arithmetic invariants stated in n-ce81651342:
`P = k + min(ol,ou) + 3000` (the fixed `s = 3000` inserted odd donor
steps), equal clock gaps on both arms, `ol - ou = d`, the period
factorization, `bits ≥ A + 43`, and the donor residue
`U9 = (m+1) * 5^(J+3000) mod 9` for `m = -neg`. -/
def check (r : Record) : Bool :=
  (r.P == r.k + min r.ol r.ou + 3000) &&
  (r.P ≤ 3055) &&
  (r.cj - r.ci == r.cw - r.cv) &&
  ((r.ol : Int) - r.ou == r.d) &&
  (r.qperiod == 2 ^ r.a2 * 3 ^ r.b3) &&
  (r.A + 43 ≤ r.bits) &&
  (r.U9 == ((-r.neg).toNat + 1) * 5 ^ (r.J + 3000) % 9) &&
  (r.U9 < 9)

theorem all_records_check : ∀ r ∈ records, check r = true := by
  decide +kernel

/-- Two records are ternary compatible when their `q` classes meet
modulo the smaller ternary period. -/
def ternCompat (r s : Record) : Prop :=
  r.qbase % 3 ^ min r.b3 s.b3 = s.qbase % 3 ^ min r.b3 s.b3

instance (r s : Record) : Decidable (ternCompat r s) :=
  inferInstanceAs (Decidable (_ = _))

/-- The 44 upper classes are pairwise ternary incompatible, hence
pairwise disjoint in `E = 940 + 6561q`. -/
theorem pairwise_ternary_incompatible :
    ∀ r ∈ records, ∀ s ∈ records, r ≠ s → ¬ ternCompat r s := by
  decide +kernel

/-- Upper chart: buyer and its `E` coordinate. -/
def B (q : Nat) : Nat := 82 + 576 * q
def E (q : Nat) : Nat := 940 + 6561 * q

theorem chart_identity (q : Nat) : 729 * B q + 382 = 64 * E q := by
  unfold B E; omega

theorem B_mod_576 (q : Nat) : B q % 576 = 82 := by
  unfold B; omega

theorem E_mod_9 (q : Nat) : E q % 9 = 4 := by
  unfold E; omega

/-- Shortcut step and its iterates, standalone. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

theorem P_iter {P : Nat → Prop} (hP : ∀ x, P (T x) ↔ P x) (n x : Nat) :
    P (iter n x) ↔ P x := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => exact (ih (T x)).trans (hP x)

/-- Contact consumer: the two ordinary physical meetings of
n-ce81651342, `T^i B = T^(J+3000+j) D` and
`T^v (9B-1) = T^(J+3000+w) (9D-1)`, transfer the donor comparison
`P D ↔ P (9D-1)` to the buyer.  The contacts themselves, the
`2^1137 * D < B` row_bounds affordability and `D ≡ 82 (mod 576)`
are explicit hypotheses, packaged in the conclusion. -/
theorem q_of_contacts {P : Nat → Prop} (hP : ∀ x, P (T x) ↔ P x)
    (r : Record) (b D : Nat)
    (hlow : iter r.ci b = iter (r.J + 3000 + r.cj) D)
    (hup : iter r.cv (9 * b - 1) = iter (r.J + 3000 + r.cw) (9 * D - 1))
    (hD : P D ↔ P (9 * D - 1))
    (hres : D % 576 = 82) (haff : 2 ^ 1137 * D < b) :
    (P b ↔ P (9 * b - 1)) ∧ D % 576 = 82 ∧ 2 ^ 1137 * D < b := by
  refine ⟨?_, hres, haff⟩
  have h1 : P b ↔ P D := by
    rw [← P_iter hP r.ci b, hlow, P_iter hP (r.J + 3000 + r.cj) D]
  have h2 : P (9 * b - 1) ↔ P (9 * D - 1) := by
    rw [← P_iter hP r.cv (9 * b - 1), hup,
      P_iter hP (r.J + 3000 + r.cw) (9 * D - 1)]
  exact h1.trans (hD.trans h2.symm)

end UpperH1ShrinkingDonors
