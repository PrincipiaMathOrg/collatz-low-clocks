import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CollatzConjecture.PaidAddressRecurrence

/-- Staged formalization of the first half of `n-63356aeb81` for part
`lean-3e475440e93e`: the payment predicate `pays r b`, which holds exactly
when `5308443 * 2^(r+b) ≤ 4 * 3^r`, together with the distinct-cell counting
function `Fk` built from the max-over-legal-double-gaps recurrence in that
note (`R = 152` remaining odds, double cap `B = 68`, `L = 10` retained trits,
modulus `3^10 = 59049`).

Proved here: monotonicity of `pays` in `r` and antitonicity in `b`, the
threshold `pays 152 68 ∧ ¬ pays 152 69` (so `68` is the largest feasible
double count at `r = 152`, and every paying pair with `r ≤ 152` has
`b ≤ 68`), the boundary and recurrence equations of `Fk` as a definition,
the bound `Fk k r b x ≤ 3^(152-r)` whenever `r + k ≤ 152`, and the final
arithmetic for the certified numerator from `n-63356aeb81`:
`2392284359074170551111568990955640494324359754039159065` is the sum of the
three per-trit counts, and `10^16` times it exceeds `5 * 3^146` (in fact
`10^20` times it exceeds `52373 * 3^146`, the `5.2373·10^-16` bound).

Not proved here: that `Fk` counts distinct addresses (the paper argument in
`n-63356aeb81` using bijectivity of the higher trits), the seed pools and
their counts, the identification of the level set
`|level 157 157 162|` of the goal with the `D_d` fractions of
`n-ee425a4773`, and any connection to ledger predicates. The full
`CellLower.py` computation (136 levels over `3^10` states) is not reproduced
in the kernel. -/
def pays (r b : ℕ) : Prop := 5308443 * 2 ^ (r + b) ≤ 4 * 3 ^ r

instance (r b : ℕ) : Decidable (pays r b) := by
  unfold pays
  infer_instance

theorem pays_succ_r {r b : ℕ} (h : pays r b) : pays (r + 1) b := by
  unfold pays at h ⊢
  have e1 : (2 : ℕ) ^ (r + 1 + b) = 2 * 2 ^ (r + b) := by
    rw [show r + 1 + b = (r + b) + 1 from by ring, pow_succ]
    ring
  have e2 : (3 : ℕ) ^ (r + 1) = 3 * 3 ^ r := by
    rw [pow_succ]
    ring
  rw [e1, e2]
  omega

theorem pays_mono_r {r r' b : ℕ} (hrr : r ≤ r') (h : pays r b) : pays r' b := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hrr
  induction d with
  | zero => exact h
  | succ d ih => exact pays_succ_r (ih (Nat.le_add_right r d))

theorem pays_of_succ_b {r b : ℕ} (h : pays r (b + 1)) : pays r b := by
  unfold pays at h ⊢
  have e1 : (2 : ℕ) ^ (r + (b + 1)) = 2 * 2 ^ (r + b) := by
    rw [show r + (b + 1) = (r + b) + 1 from by ring, pow_succ]
    ring
  rw [e1] at h
  omega

theorem pays_of_le_b {r b b' : ℕ} (hb : b' ≤ b) (h : pays r b) : pays r b' := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hb
  revert h
  induction d with
  | zero => intro h; exact h
  | succ d ih => intro h; exact ih (Nat.le_add_right b' d) (pays_of_succ_b h)

theorem pays_152_68 : pays 152 68 := by norm_num [pays]

theorem not_pays_152_69 : ¬ pays 152 69 := by norm_num [pays]

theorem pays_le_68_of_le_152 {r b : ℕ} (hr : r ≤ 152) (h : pays r b) : b ≤ 68 := by
  by_contra hc
  have hb : 69 ≤ b := by omega
  have h152 : pays 152 b := pays_mono_r hr h
  have h69 : pays 152 69 := pays_of_le_b hb h152
  exact not_pays_152_69 h69

/-- The next retained state after `g` doubles and one inverse odd step:
`((2^(g+1) * y - 1) / 3) mod 3^10`. -/
def nextCell (g y : ℕ) : ℕ := ((2 ^ (g + 1) * y - 1) / 3) % 59049

/-- The best legal-gap continuation count at one revealed trit branch:
the maximum over gaps `g ≤ 68 - b` with `2^g * y ≡ 2 [MOD 3]` of the
next-level counts, with the empty maximum read as `0`. -/
def bestGap (Fnext : ℕ → ℕ → ℕ) (b y : ℕ) : ℕ :=
  ((List.range (69 - b)).filter (fun g => (2 ^ g * y) % 3 == 2)).foldr
    (fun g acc => max (Fnext (b + g) (nextCell g y)) acc) 0

/-- The counting function of `n-63356aeb81`, recursing on the number `k` of
remaining ordinary inverse odds (`k = 152 - r` in the intended range).
A paying state contributes the full count `3^(152-r)`; a non-paying state
at the double cap contributes `0`; otherwise the count is the sum over the
three next trits of the best legal-gap continuations. -/
def Fk : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, r, b, _x => if pays r b then 3 ^ (152 - r) else 0
  | k + 1, r, b, x =>
    if pays r b then 3 ^ (152 - r)
    else if 68 < b then 0
    else ∑ j ∈ Finset.range 3,
      bestGap (fun b' x' => Fk k (r + 1) b' x') b (x + j * 59049)

theorem Fk_of_pays {k r b x : ℕ} (h : pays r b) : Fk k r b x = 3 ^ (152 - r) := by
  cases k <;> simp [Fk, h]

theorem Fk_of_not_pays_gt {k r b x : ℕ} (h : ¬ pays r b) (hb : 68 < b) :
    Fk (k + 1) r b x = 0 := by
  simp [Fk, h, hb]

theorem Fk_succ_recurrence {k r b x : ℕ} (h : ¬ pays r b) (hb : b ≤ 68) :
    Fk (k + 1) r b x =
      ∑ j ∈ Finset.range 3,
        bestGap (fun b' x' => Fk k (r + 1) b' x') b (x + j * 59049) := by
  have hb' : ¬ (68 < b) := by omega
  simp [Fk, h, hb']

theorem foldr_max_le {l : List ℕ} {F : ℕ → ℕ} {M : ℕ}
    (hF : ∀ g ∈ l, F g ≤ M) :
    l.foldr (fun g acc => max (F g) acc) 0 ≤ M := by
  induction l with
  | nil => simp
  | cons g _ ih =>
    simp only [List.foldr_cons]
    have hg : F g ≤ M := hF g (by simp)
    have ih' := ih (fun g' hg' => hF g' (by simp [hg']))
    omega

theorem bestGap_le {Fnext : ℕ → ℕ → ℕ} {b y M : ℕ}
    (hF : ∀ b' x', Fnext b' x' ≤ M) : bestGap Fnext b y ≤ M := by
  unfold bestGap
  exact foldr_max_le (fun g _ => hF _ _)

theorem Fk_le_full : ∀ (k r b x : ℕ), r + k ≤ 152 → Fk k r b x ≤ 3 ^ (152 - r) := by
  intro k
  induction k with
  | zero =>
    intro r b x _
    by_cases hp : pays r b
    · rw [Fk_of_pays hp]
    · simp [Fk, hp]
  | succ k ih =>
    intro r b x hrk
    by_cases hp : pays r b
    · rw [Fk_of_pays hp]
    · by_cases hb : 68 < b
      · rw [Fk_of_not_pays_gt hp hb]
        exact Nat.zero_le _
      · have hb68 : b ≤ 68 := by omega
        rw [Fk_succ_recurrence hp hb68]
        have hstep : ∀ j ∈ Finset.range 3,
            bestGap (fun b' x' => Fk k (r + 1) b' x') b (x + j * 59049)
              ≤ 3 ^ (152 - (r + 1)) := by
          intro j _
          apply bestGap_le
          intro b' x'
          exact ih (r + 1) b' x' (by omega)
        calc ∑ j ∈ Finset.range 3,
              bestGap (fun b' x' => Fk k (r + 1) b' x') b (x + j * 59049)
            ≤ ∑ _j ∈ Finset.range 3, 3 ^ (152 - (r + 1)) :=
              Finset.sum_le_sum hstep
          _ = 3 * 3 ^ (152 - (r + 1)) := by
              simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ = 3 ^ (152 - r) := by
              have e : 152 - r = (152 - (r + 1)) + 1 := by omega
              rw [e, pow_succ]
              ring

/-- The three per-trit successful counts of `n-63356aeb81` sum to the
certified numerator. -/
theorem certified_num_parts :
    594263210884101748151380020451190197825445113995314058
      + 1513408380783015240466668298146940346762888150833101324
      + 284612767407053562493520672357509949736026489210743683
    = 2392284359074170551111568990955640494324359754039159065 := by
  norm_num

/-- The goal inequality in numerator form: `10^16` times the certified
numerator exceeds `5 * 3^146`. -/
theorem certified_num_gt :
    5 * 3 ^ 146
      < 10 ^ 16 * 2392284359074170551111568990955640494324359754039159065 := by
  norm_num

/-- The stronger `5.2373·10^-16` form from `n-63356aeb81`. -/
theorem certified_num_stronger :
    52373 * 3 ^ 146
      < 10 ^ 20 * 2392284359074170551111568990955640494324359754039159065 := by
  norm_num

/-- The denominator of the certified fraction: `3^(10 + 152 - 16) = 3^146`. -/
theorem denominator_eq : (3 : ℕ) ^ (10 + 152 - 16) = 3 ^ 146 := rfl

end CollatzConjecture.PaidAddressRecurrence
