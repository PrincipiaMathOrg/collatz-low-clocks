set_option maxRecDepth 10000
/- Weighted-catalogue bridge for shortcut-invariant predicates.

OverlapBridge (n-236d4436cc) counts unweighted unions and
intersections, UnionBoundBridge (n-92eb0ed617) bounds a list
catalogue by the sum of its counts, CatalogueDensityBridge
(n-f17225a239) treats unweighted density and refinement, and
PeriodBridge (n-1866b558c3) treats periodic catalogues.  This
file is the weighted interface: residues `r < L` carry
nonnegative integer weights `w r`, a Boolean catalogue `p`
covers some of them, and `coveredWeight w p L` is the covered
mass.  Standalone, no imports.

* `covered_add_residual`: covered mass plus residual
  (complement) mass is exactly the total mass.  With positive
  weights, residual mass zero, equivalently covered mass equal
  to total mass, iff every residue is covered; covered mass
  below total exhibits an uncovered residue.  Zero-weight
  residues are invisible to all of these statements, which is
  why positivity is explicit.
* `covered_or_add_covered_and`: weighted inclusion-exclusion.
  Hence the weighted union bound, disjoint catalogues add
  exactly, and a list of catalogues whose covered masses sum
  below the total mass leaves an uncovered residue
  (`exists_uncovered_of_sum_lt_total`) -- catalogue masses
  cannot be added as net coverage past the total.
* Weight bounds relate mass to the unweighted count:
  weights in `[1, K]` give `count ≤ coveredWeight ≤ K * count`,
  and constant weight `c` gives exactly `c * count`.
* Periodic weights and catalogue refine exactly:
  over `k` periods the covered and total masses are `k` times
  the one-period masses, so weighted density is unchanged --
  refinement manufactures no weighted coverage.
* Payment assembly: if every covered residue class is paid
  and the residual mass is zero (positive weights), every
  parameter is paid, with Guarded (`82 + 576 * u`, including
  the 40-class form), affine Unified-style row, and
  list-of-catalogues forms.  Exhibiting the weights, the
  catalogue, and the class payments remains the work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
weights or catalogue for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does not
prove Collatz. -/

namespace WeightedCatalogueBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- The three catalogue payment modes for one buyer `B`
(as in MixedCatalogueBridge). -/
def Paid (B : Nat) : Prop :=
  ((∃ a : Nat, iter a B = 1) ∧ (∃ b : Nat, iter b (9 * B - 1) = 1)) ∨
  (∃ k : Nat, iter k B = iter k (9 * B - 1)) ∨
  (∃ H a c b d : Nat,
    iter a B = iter c H ∧ iter b (9 * B - 1) = iter d H)

/-- Every parameter of family `f` in residue class `r` mod `M`
is paid. -/
def ClassPaid (f : Nat → Nat) (r M : Nat) : Prop :=
  ∀ u : Nat, u % M = r → Paid (f u)

theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P n ↔ P (iter k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    show P n ↔ P (T (iter k n))
    exact ih.trans (hinv (iter k n))

theorem q_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat} (h : Paid B) :
    Q P B := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ | ⟨H, a, c, b, d, ha, hb⟩
  · have hb' := p_iter hinv b (9 * B - 1)
    rw [hb] at hb'
    exact (p_iter hinv a B).trans (by rw [ha]; exact hb'.symm)
  · exact (p_iter hinv k B).trans
      (by rw [hk]; exact (p_iter hinv k (9 * B - 1)).symm)
  · have hb' := p_iter hinv b (9 * B - 1)
    rw [hb] at hb'
    exact (p_iter hinv a B).trans
      (by rw [ha]
          exact ((p_iter hinv c H).symm.trans
            ((p_iter hinv d H).trans hb'.symm)))

/-- `count p L` is the number of residues `r < L` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => count p L + (if p L then 1 else 0)

/-- Total weight of the residues `r < L`. -/
def weightSum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => weightSum w L + w L

/-- Covered weight: the mass of residues `r < L` with `p r`. -/
def coveredWeight (w : Nat → Nat) (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => coveredWeight w p L + (if p L then w L else 0)

/-- Residual weight: the mass of residues `r < L` with
`p r = false`. -/
def residualWeight (w : Nat → Nat) (p : Nat → Bool) (L : Nat) : Nat :=
  coveredWeight w (fun r => !(p r)) L

/-- Pointwise-equal weights and catalogues below the bound
have equal covered weight. -/
theorem coveredWeight_congr {w v : Nat → Nat} {p q : Nat → Bool}
    {L : Nat}
    (hw : ∀ r : Nat, r < L → w r = v r)
    (hp : ∀ r : Nat, r < L → p r = q r) :
    coveredWeight w p L = coveredWeight v q L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show coveredWeight w p L + (if p L then w L else 0) =
      coveredWeight v q L + (if q L then v L else 0)
    rw [ih (fun r hr => hw r (by omega)) (fun r hr => hp r (by omega)),
      hp L (by omega), hw L (by omega)]

/-- Total weight is the covered weight of the full catalogue. -/
theorem weightSum_eq_covered_true (w : Nat → Nat) (L : Nat) :
    weightSum w L = coveredWeight w (fun _ => true) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show weightSum w L + w L =
      coveredWeight w (fun _ => true) L + (if true then w L else 0)
    rw [ih]; simp

/-- Covered weight never exceeds total weight. -/
theorem covered_le_total (w : Nat → Nat) (p : Nat → Bool) (L : Nat) :
    coveredWeight w p L ≤ weightSum w L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    show coveredWeight w p L + (if p L then w L else 0) ≤
      weightSum w L + w L
    cases p L <;> simp <;> omega

/-- Covered plus residual weight is exactly the total. -/
theorem covered_add_residual (w : Nat → Nat) (p : Nat → Bool)
    (L : Nat) :
    coveredWeight w p L + residualWeight w p L = weightSum w L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show coveredWeight w p L + (if p L then w L else 0) +
        (coveredWeight w (fun r => !(p r)) L +
          (if !(p L) then w L else 0)) =
      weightSum w L + w L
    have ih' : coveredWeight w p L +
        coveredWeight w (fun r => !(p r)) L = weightSum w L := ih
    cases p L <;> simp <;> omega

/-- Pointwise implication gives covered-weight monotonicity. -/
theorem covered_mono {w : Nat → Nat} {p q : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = true → q r = true) :
    coveredWeight w p L ≤ coveredWeight w q L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    show coveredWeight w p L + (if p L then w L else 0) ≤
      coveredWeight w q L + (if q L then w L else 0)
    have ih' := ih (fun r hr => h r (by omega))
    cases hp : p L with
    | false => simp; omega
    | true =>
      have hq := h L (by omega) hp
      simp [hq]; omega

/-- No covered residue means covered weight zero. -/
theorem covered_eq_zero_of_all_false {w : Nat → Nat}
    {p : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = false) :
    coveredWeight w p L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show coveredWeight w p L + (if p L then w L else 0) = 0
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]
    simp

/-- Every residue covered means covered weight is the total. -/
theorem covered_eq_total_of_all {w : Nat → Nat} {p : Nat → Bool}
    {L : Nat} (h : ∀ r : Nat, r < L → p r = true) :
    coveredWeight w p L = weightSum w L := by
  have hres : residualWeight w p L = 0 :=
    covered_eq_zero_of_all_false (fun r hr => by rw [h r hr]; rfl)
  have := covered_add_residual w p L
  omega

/-- Positive residual weight exhibits an uncovered residue
of positive weight. -/
theorem exists_false_of_residual_pos {w : Nat → Nat}
    {p : Nat → Bool} {L : Nat}
    (h : 0 < residualWeight w p L) :
    ∃ r : Nat, r < L ∧ p r = false ∧ 0 < w r := by
  induction L with
  | zero => simp [residualWeight, coveredWeight] at h
  | succ L ih =>
    by_cases hL : 0 < residualWeight w p L
    · rcases ih hL with ⟨r, hr, hpr, hwr⟩
      exact ⟨r, by omega, hpr, hwr⟩
    · refine ⟨L, by omega, ?_, ?_⟩
      · cases hp : p L with
        | false => rfl
        | true =>
          exfalso
          have hstep : residualWeight w p (L + 1) =
              residualWeight w p L := by
            show coveredWeight w (fun r => !(p r)) L +
                (if !(p L) then w L else 0) =
              coveredWeight w (fun r => !(p r)) L
            rw [hp]; simp
          omega
      · cases hp : p L with
        | true =>
          exfalso
          have hstep : residualWeight w p (L + 1) =
              residualWeight w p L := by
            show coveredWeight w (fun r => !(p r)) L +
                (if !(p L) then w L else 0) =
              coveredWeight w (fun r => !(p r)) L
            rw [hp]; simp
          omega
        | false =>
          have hstep : residualWeight w p (L + 1) =
              residualWeight w p L + w L := by
            show coveredWeight w (fun r => !(p r)) L +
                (if !(p L) then w L else 0) =
              coveredWeight w (fun r => !(p r)) L + w L
            rw [hp]; simp
          omega

/-- Covered weight splits over consecutive windows. -/
theorem coveredWeight_add (w : Nat → Nat) (p : Nat → Bool) (m n : Nat) :
    coveredWeight w p (m + n) =
      coveredWeight w p m +
        coveredWeight (fun r => w (m + r)) (fun r => p (m + r)) n := by
  induction n with
  | zero => simp [coveredWeight]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    show coveredWeight w p (m + n) + (if p (m + n) then w (m + n) else 0) =
      coveredWeight w p m +
        (coveredWeight (fun r => w (m + r)) (fun r => p (m + r)) n +
          (if p (m + n) then w (m + n) else 0))
    rw [ih]; omega

/-- With positive weights, residual weight zero means every
residue is covered. -/
theorem all_of_residual_eq_zero {w : Nat → Nat} {p : Nat → Bool}
    {L : Nat} (hw : ∀ r : Nat, r < L → 0 < w r)
    (h : residualWeight w p L = 0) :
    ∀ r : Nat, r < L → p r = true := by
  intro r hr
  cases hp : p r with
  | true => rfl
  | false =>
    exfalso
    -- The residual mass up to `r + 1` is positive, and residual
    -- mass is monotone in the bound.
    have hmono : residualWeight w p (r + 1) ≤ residualWeight w p L := by
      have hsplit : residualWeight w p L =
          residualWeight w p (r + 1) +
            coveredWeight (fun s => w (r + 1 + s))
              (fun s => !(p (r + 1 + s))) (L - (r + 1)) := by
        have hL : L = (r + 1) + (L - (r + 1)) := by omega
        show coveredWeight w (fun s => !(p s)) L =
          coveredWeight w (fun s => !(p s)) (r + 1) +
            coveredWeight (fun s => w (r + 1 + s))
              (fun s => !(p (r + 1 + s))) (L - (r + 1))
        have h := coveredWeight_add w (fun s => !(p s)) (r + 1)
          (L - (r + 1))
        rw [show (r + 1) + (L - (r + 1)) = L by omega] at h
        exact h
      omega
    have hpos : 0 < residualWeight w p (r + 1) := by
      show 0 < coveredWeight w (fun s => !(p s)) r +
        (if !(p r) then w r else 0)
      rw [hp]; simp
      have hwr := hw r hr
      omega
    omega

/-- With positive weights, covered weight equal to the total
means every residue is covered. -/
theorem all_of_covered_eq_total {w : Nat → Nat} {p : Nat → Bool}
    {L : Nat} (hw : ∀ r : Nat, r < L → 0 < w r)
    (h : coveredWeight w p L = weightSum w L) :
    ∀ r : Nat, r < L → p r = true := by
  have hsum := covered_add_residual w p L
  exact all_of_residual_eq_zero hw (by omega)

/-- With positive weights, covered weight below the total
exhibits an uncovered residue. -/
theorem exists_uncovered_of_covered_lt_total {w : Nat → Nat}
    {p : Nat → Bool} {L : Nat}
    (_hw : ∀ r : Nat, r < L → 0 < w r)
    (h : coveredWeight w p L < weightSum w L) :
    ∃ r : Nat, r < L ∧ p r = false := by
  have hsum := covered_add_residual w p L
  rcases exists_false_of_residual_pos (w := w) (p := p) (L := L)
      (by omega) with ⟨r, hr, hpr, _⟩
  exact ⟨r, hr, hpr⟩

/-- Weighted inclusion-exclusion for two catalogues. -/
theorem covered_or_add_covered_and (w : Nat → Nat)
    (a b : Nat → Bool) (L : Nat) :
    coveredWeight w (fun r => a r || b r) L +
        coveredWeight w (fun r => a r && b r) L =
      coveredWeight w a L + coveredWeight w b L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show (coveredWeight w (fun r => a r || b r) L +
          (if a L || b L then w L else 0)) +
        (coveredWeight w (fun r => a r && b r) L +
          (if a L && b L then w L else 0)) =
      (coveredWeight w a L + (if a L then w L else 0)) +
        (coveredWeight w b L + (if b L then w L else 0))
    cases a L <;> cases b L <;> simp <;> omega

/-- Weighted union bound for two catalogues. -/
theorem covered_or_le_add (w : Nat → Nat) (a b : Nat → Bool)
    (L : Nat) :
    coveredWeight w (fun r => a r || b r) L ≤
      coveredWeight w a L + coveredWeight w b L := by
  have h := covered_or_add_covered_and w a b L
  omega

/-- Disjoint catalogues add exactly. -/
theorem covered_disjoint_add {w : Nat → Nat} {a b : Nat → Bool}
    {L : Nat}
    (h : ∀ r : Nat, r < L → ¬ (a r = true ∧ b r = true)) :
    coveredWeight w (fun r => a r || b r) L =
      coveredWeight w a L + coveredWeight w b L := by
  have hand : coveredWeight w (fun r => a r && b r) L = 0 := by
    apply covered_eq_zero_of_all_false
    intro r hr
    cases ha : a r with
    | false => rfl
    | true =>
      cases hb : b r with
      | false => rfl
      | true => exact absurd ⟨ha, hb⟩ (h r hr)
  have hie := covered_or_add_covered_and w a b L
  omega

/-- The union catalogue of a list of catalogues. -/
def anyCat : List (Nat → Bool) → Nat → Bool
  | [], _ => false
  | p :: ps, r => p r || anyCat ps r

/-- Sum of the covered weights of a list of catalogues. -/
def sumCovered (w : Nat → Nat) (L : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | p :: ps => coveredWeight w p L + sumCovered w L ps

/-- Weighted union bound for a list of catalogues. -/
theorem covered_any_le_sum (w : Nat → Nat) (ps : List (Nat → Bool))
    (L : Nat) :
    coveredWeight w (anyCat ps) L ≤ sumCovered w L ps := by
  induction ps with
  | nil =>
    show coveredWeight w (fun _ => false) L ≤ 0
    rw [covered_eq_zero_of_all_false (fun r _ => rfl)]
    exact Nat.zero_le _
  | cons p ps ih =>
    have hor : coveredWeight w (fun r => p r || anyCat ps r) L ≤
        coveredWeight w p L + coveredWeight w (anyCat ps) L :=
      covered_or_le_add w p (anyCat ps) L
    show coveredWeight w (fun r => p r || anyCat ps r) L ≤
      coveredWeight w p L + sumCovered w L ps
    omega

/-- Total mass is at most the summed catalogue masses plus
the residual mass of the union. -/
theorem total_le_sum_add_residual_any (w : Nat → Nat)
    (ps : List (Nat → Bool)) (L : Nat) :
    weightSum w L ≤
      sumCovered w L ps + residualWeight w (anyCat ps) L := by
  have hsum := covered_add_residual w (anyCat ps) L
  have hle := covered_any_le_sum w ps L
  omega

/-- If the catalogue masses sum below the total mass, some
residue is covered by no catalogue. -/
theorem exists_uncovered_of_sum_lt_total {w : Nat → Nat}
    {ps : List (Nat → Bool)} {L : Nat}
    (h : sumCovered w L ps < weightSum w L) :
    ∃ r : Nat, r < L ∧ anyCat ps r = false := by
  have hle := total_le_sum_add_residual_any w ps L
  rcases exists_false_of_residual_pos (w := w) (p := anyCat ps)
      (L := L) (by omega) with ⟨r, hr, hpr, _⟩
  exact ⟨r, hr, hpr⟩

/-- A residue covered by the union is covered by a member. -/
theorem exists_mem_of_anyCat {ps : List (Nat → Bool)} {r : Nat}
    (h : anyCat ps r = true) :
    ∃ p : Nat → Bool, p ∈ ps ∧ p r = true := by
  induction ps with
  | nil => simp [anyCat] at h
  | cons p ps ih =>
    cases hp : p r with
    | true => exact ⟨p, List.mem_cons_self, hp⟩
    | false =>
      have h' : anyCat ps r = true := by
        have : (p r || anyCat ps r) = true := h
        rw [hp] at this
        simpa using this
      rcases ih h' with ⟨q, hq, hqr⟩
      exact ⟨q, List.mem_cons_of_mem p hq, hqr⟩

/-- The full catalogue counts every residue. -/
theorem count_true (L : Nat) : count (fun _ => true) L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show count (fun _ => true) L + (if true then 1 else 0) = L + 1
    rw [ih]; simp

/-- Weights at least 1: count is at most covered weight. -/
theorem count_le_covered_of_one_le {w : Nat → Nat}
    {p : Nat → Bool} {L : Nat}
    (hw : ∀ r : Nat, r < L → 1 ≤ w r) :
    count p L ≤ coveredWeight w p L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    show count p L + (if p L then 1 else 0) ≤
      coveredWeight w p L + (if p L then w L else 0)
    have ih' := ih (fun r hr => hw r (by omega))
    have hwL := hw L (by omega)
    cases p L <;> simp <;> omega

/-- Weights at most `K`: covered weight is at most
`K` times the count. -/
theorem covered_le_mul_count_of_le {w : Nat → Nat}
    {p : Nat → Bool} {L K : Nat}
    (hw : ∀ r : Nat, r < L → w r ≤ K) :
    coveredWeight w p L ≤ K * count p L := by
  induction L with
  | zero => simp [coveredWeight, count]
  | succ L ih =>
    show coveredWeight w p L + (if p L then w L else 0) ≤
      K * (count p L + (if p L then 1 else 0))
    have ih' := ih (fun r hr => hw r (by omega))
    have hwL := hw L (by omega)
    cases hp : p L with
    | false => simp; omega
    | true =>
      simp [Nat.mul_succ]
      omega

/-- Constant weight: covered weight is the constant times
the count. -/
theorem covered_const (c : Nat) (p : Nat → Bool) (L : Nat) :
    coveredWeight (fun _ => c) p L = c * count p L := by
  induction L with
  | zero => simp [coveredWeight, count]
  | succ L ih =>
    show coveredWeight (fun _ => c) p L + (if p L then c else 0) =
      c * (count p L + (if p L then 1 else 0))
    rw [ih]
    cases p L <;> simp [Nat.mul_succ]

/-- Constant weight: total weight is the constant times
the bound. -/
theorem weightSum_const (c L : Nat) :
    weightSum (fun _ => c) L = c * L := by
  rw [weightSum_eq_covered_true, covered_const, count_true]

/-- A singleton catalogue has the weight of its residue. -/
theorem covered_singleton {w : Nat → Nat} {r L : Nat} (hr : r < L) :
    coveredWeight w (fun s => s == r) L = w r := by
  induction L with
  | zero => omega
  | succ L ih =>
    show coveredWeight w (fun s => s == r) L +
        (if L == r then w L else 0) = w r
    by_cases hrL : r = L
    · have hempty : coveredWeight w (fun s => s == r) L = 0 := by
        apply covered_eq_zero_of_all_false
        intro s hs
        simp [show s ≠ r by omega]
      rw [hempty]
      simp [show L = r by omega]
    · rw [ih (by omega)]
      simp [show L ≠ r by omega]

/-- A periodic function is unchanged by adding whole periods. -/
theorem periodic_add_mul {α : Type} {g : Nat → α} {L : Nat}
    (hg : ∀ r : Nat, g (r + L) = g r) (r k : Nat) :
    g (r + k * L) = g r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + (k + 1) * L = (r + k * L) + L by
      rw [Nat.succ_mul]; omega]
    rw [hg, ih]

/-- Periodic weights and catalogue: covered weight over `k`
periods is `k` times the one-period covered weight. -/
theorem coveredWeight_period_mul {w : Nat → Nat} {p : Nat → Bool}
    {L : Nat}
    (hw : ∀ r : Nat, w (r + L) = w r)
    (hp : ∀ r : Nat, p (r + L) = p r) (k : Nat) :
    coveredWeight w p (k * L) = k * coveredWeight w p L := by
  induction k with
  | zero => simp [coveredWeight]
  | succ k ih =>
    rw [Nat.succ_mul, coveredWeight_add, ih]
    have hshift :
        coveredWeight (fun r => w (k * L + r))
            (fun r => p (k * L + r)) L =
          coveredWeight w p L := by
      apply coveredWeight_congr
      · intro r _
        rw [Nat.add_comm (k * L) r]
        exact periodic_add_mul hw r k
      · intro r _
        rw [Nat.add_comm (k * L) r]
        exact periodic_add_mul hp r k
    rw [hshift, Nat.succ_mul]

/-- Periodic weights: total weight over `k` periods is `k`
times the one-period total. -/
theorem weightSum_period_mul {w : Nat → Nat} {L : Nat}
    (hw : ∀ r : Nat, w (r + L) = w r) (k : Nat) :
    weightSum w (k * L) = k * weightSum w L := by
  rw [weightSum_eq_covered_true, weightSum_eq_covered_true,
    coveredWeight_period_mul hw (fun r => rfl) k]

/-- Weighted density, cross-multiplied: covered mass over
total mass is at most `a / b`. -/
def WeightedDensLe (w : Nat → Nat) (p : Nat → Bool)
    (L a b : Nat) : Prop :=
  coveredWeight w p L * b ≤ a * weightSum w L

/-- Weighted density is unchanged by periodic refinement:
a bound over one period holds over `k` periods. -/
theorem weightedDensLe_period_mul {w : Nat → Nat} {p : Nat → Bool}
    {L a b : Nat}
    (hw : ∀ r : Nat, w (r + L) = w r)
    (hp : ∀ r : Nat, p (r + L) = p r) (k : Nat)
    (h : WeightedDensLe w p L a b) :
    WeightedDensLe w p (k * L) a b := by
  unfold WeightedDensLe at h ⊢
  rw [coveredWeight_period_mul hw hp k, weightSum_period_mul hw k]
  have h' : k * (coveredWeight w p L * b) ≤
      k * (a * weightSum w L) :=
    Nat.mul_le_mul_left k h
  have e1 : k * coveredWeight w p L * b =
      k * (coveredWeight w p L * b) := by ac_rfl
  have e2 : a * (k * weightSum w L) =
      k * (a * weightSum w L) := by ac_rfl
  rw [e1, e2]
  exact h'

/-- Payment assembly: covered classes paid plus zero
residual mass (positive weights) pays every parameter. -/
theorem paid_of_covered_classes {f : Nat → Nat} {w : Nat → Nat}
    {p : Nat → Bool} {L : Nat} (hL : 0 < L)
    (hw : ∀ r : Nat, r < L → 0 < w r)
    (hres : residualWeight w p L = 0)
    (hpaid : ∀ r : Nat, r < L → p r = true → ClassPaid f r L) :
    ∀ u : Nat, Paid (f u) := by
  intro u
  have hall := all_of_residual_eq_zero hw hres
  have hr : u % L < L := Nat.mod_lt u hL
  exact hpaid (u % L) hr (hall (u % L) hr) u rfl

/-- Comparison assembly from covered classes and zero
residual mass. -/
theorem q_of_covered_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {w : Nat → Nat} {p : Nat → Bool} {L : Nat}
    (hL : 0 < L)
    (hw : ∀ r : Nat, r < L → 0 < w r)
    (hres : residualWeight w p L = 0)
    (hpaid : ∀ r : Nat, r < L → p r = true → ClassPaid f r L) :
    ∀ u : Nat, Q P (f u) :=
  fun u => q_of_paid hinv (paid_of_covered_classes hL hw hres hpaid u)

/-- Guarded assembly from covered classes and zero
residual mass. -/
theorem q_guarded_of_covered_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {w : Nat → Nat} {p : Nat → Bool} {L : Nat} (hL : 0 < L)
    (hw : ∀ r : Nat, r < L → 0 < w r)
    (hres : residualWeight w p L = 0)
    (hpaid : ∀ r : Nat, r < L → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r L) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_covered_classes hinv hL hw hres hpaid

/-- Guarded 40-class assembly from covered classes and
zero residual mass. -/
theorem q_guarded40_of_covered_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {w : Nat → Nat} {p : Nat → Bool}
    (hw : ∀ r : Nat, r < 40 → 0 < w r)
    (hres : residualWeight w p 40 = 0)
    (hpaid : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_covered_classes hinv (by omega) hw hres hpaid

/-- Affine Unified-style row assembly from covered classes
and zero residual mass. -/
theorem q_affine_of_covered_classes {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {A S : Nat} {w : Nat → Nat} {p : Nat → Bool} {L : Nat}
    (hL : 0 < L)
    (hw : ∀ r : Nat, r < L → 0 < w r)
    (hres : residualWeight w p L = 0)
    (hpaid : ∀ r : Nat, r < L → p r = true →
      ClassPaid (fun u => A + S * u) r L) :
    ∀ u : Nat, Q P (A + S * u) :=
  q_of_covered_classes hinv hL hw hres hpaid

/-- List assembly: every catalogue's covered classes paid
plus zero residual mass of the union pays every parameter. -/
theorem paid_of_catalogues {f : Nat → Nat} {w : Nat → Nat}
    {ps : List (Nat → Bool)} {L : Nat} (hL : 0 < L)
    (hw : ∀ r : Nat, r < L → 0 < w r)
    (hres : residualWeight w (anyCat ps) L = 0)
    (hpaid : ∀ p : Nat → Bool, p ∈ ps → ∀ r : Nat, r < L →
      p r = true → ClassPaid f r L) :
    ∀ u : Nat, Paid (f u) := by
  apply paid_of_covered_classes hL hw hres
  intro r hr hpr
  rcases exists_mem_of_anyCat hpr with ⟨p, hp, hpr'⟩
  exact hpaid p hp r hr hpr'

/-- Guarded 40-class list assembly. -/
theorem q_guarded40_of_catalogues {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {w : Nat → Nat} {ps : List (Nat → Bool)}
    (hw : ∀ r : Nat, r < 40 → 0 < w r)
    (hres : residualWeight w (anyCat ps) 40 = 0)
    (hpaid : ∀ p : Nat → Bool, p ∈ ps → ∀ r : Nat, r < 40 →
      p r = true → ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  fun u => q_of_paid hinv
    (paid_of_catalogues (by omega) hw hres hpaid u)

end WeightedCatalogueBridge
