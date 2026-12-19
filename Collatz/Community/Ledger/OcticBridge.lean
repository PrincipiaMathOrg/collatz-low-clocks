set_option maxRecDepth 10000
/- Octic (eighth-power mean) catalogue bridge for
shortcut-invariant predicates.

SepticBridge (n-0043d6e2d4) is the septic power-mean
interface `sumCounts^7 <= length^6 * sumSeventh`,
SexticBridge (n-7d97c4e424) the sextic one,
QuinticBridge (n-ecaf4352f0) the quintic one,
QuarticBridge (n-5572d6f7c8) the quartic one,
PowerMeanBridge (n-34793f194c) the cubic one,
CauchySchwarzBridge (n-ff438adf30) the quadratic one, and
MarkovBridge (n-d287b68df4) bounds how many catalogues can
be large or short from the total covered count.  This file
is the octic step of the same ladder for a list `cs` of
catalogues below `M`, with `sumCounts cs M` the total
covered count and `sumEighth cs M` the total of eighth
powers of covered counts.  No probability is involved; the
proof sums the exact tangent bound
`8 * b^7 * a <= a^8 + 7 * b^8` (the difference is
`(a - b)^2 * (a^6 + 2 * a^5 * b + 3 * a^4 * b^2 +
4 * a^3 * b^3 + 5 * a^2 * b^4 + 6 * a * b^5 + 7 * b^6)`)
over the list.

* `tangent_le`: eight copies of
  `(b * (b * (b * (b * (b * (b * b)))))) * a` are at most
  `a * (a * (a * (a * (a * (a * (a * a))))))` plus seven
  copies of `b * (b * (b * (b * (b * (b * (b * b))))))`.
* `octic_mean`: `sumCounts cs M ^ 8 <=
  cs.length ^ 7 * sumEighth cs M`, written without
  exponents (Guarded-40 form included).  This is the
  octic power-mean inequality: the mean count to the
  eighth power is at most the mean eighth-power count.
* `sumEighth_le_septic_mul_sum`: `sumEighth cs M <=
  (M * M * M * M * M * M * M) * sumCounts cs M`, and
  `sumEighth_le_length_mul_eighth`: `sumEighth cs M <=
  cs.length * (M * (M * (M * (M * (M * (M * (M * M)))))))`.
* Eighth-power-mean members: a nonempty list has a member
  with `sumEighth cs M <= cs.length * (count p M ^ 8)`
  (`exists_eighth_ge`) and a member with the reverse
  inequality (`exists_eighth_le`).
* Full-member criterion: `cs.length * (M - 1) ^ 8 <
  sumEighth cs M` forces a full member catalogue
  (`exists_full_of_sumEighth_gt`, Guarded-40 form
  included), since a non-full catalogue contributes at
  most `(M - 1) ^ 8` to `sumEighth`.  Dually, at or below
  that threshold (nonempty list, `0 < M`) some member
  leaves a concrete uncovered residue
  (`exists_gap_of_sumEighth_le`).  All-full lists attain
  `sumEighth cs M = cs.length * (M * (M * (M * (M * (M *
  (M * (M * M)))))))`.
* The octic bound manufactures no coverage: at `M = 3`
  the list `[{0,1,2}, {0,1,2}, {}]` has strict inequality
  `1679616 < 2187 * 13122` while its third member is
  empty, and the constant list `[{0,1,2}, {0,1,2}]`
  attains equality `1679616 = 128 * 13122`
  (`octic_sharp_not_all_full`).

Payment assembly `q_of_octic_full_paid`: a full member
catalogue (for instance one forced by
`exists_full_of_sumEighth_gt`), with its covered classes
paid, pays every parameter, with Guarded (`82 + 576 * u`,
including the 40-class form) and affine Unified-style row
forms.  Exhibiting a concrete catalogue list with a full
member and its class payments remains the work; an octic
bound alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).  Counting
infrastructure (`count`, `sumCounts`, full/gap criteria)
follows MarkovBridge (n-d287b68df4),
CauchySchwarzBridge (n-ff438adf30), PowerMeanBridge
(n-34793f194c), QuarticBridge (n-5572d6f7c8),
QuinticBridge (n-ecaf4352f0), SexticBridge
(n-7d97c4e424), and SepticBridge (n-0043d6e2d4), credited,
not duplicated in scope: the eighth-power bounds above
are the new content.

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified
40/40, discharges neither callback, and does not prove
Collatz. -/

namespace OcticBridge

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

theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    show count p L + (if p L then 1 else 0) ≤ L + 1
    split <;> omega

theorem count_eq_of_all {p : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = true) : count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show count p L + (if p L then 1 else 0) = L + 1
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]
    simp

theorem all_of_count_eq {p : Nat → Bool} {L : Nat}
    (h : count p L = L) : ∀ r : Nat, r < L → p r = true := by
  intro r hr
  rcases Classical.em (p r = true) with hpr | hpr
  · exact hpr
  · exfalso
    have hfalse : p r = false := by
      cases hp : p r with
      | true => exact absurd hp hpr
      | false => rfl
    -- A false at `r` caps the count at `L - 1`: split the count
    -- at `r + 1` and bound both pieces.
    have hsplit : ∀ a b : Nat, count p (a + b) ≤ count p a + b := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
        have h1 : a + (b + 1) = (a + b) + 1 := by omega
        rw [h1]
        show count p (a + b) + (if p (a + b) then 1 else 0) ≤
          count p a + (b + 1)
        split <;> omega
    have hhead : count p (r + 1) ≤ r := by
      show count p r + (if p r then 1 else 0) ≤ r
      rw [hfalse]
      simp
      exact count_le p r
    have hL : L = (r + 1) + (L - (r + 1)) := by omega
    have htail := hsplit (r + 1) (L - (r + 1))
    rw [← hL] at htail
    omega

/-- Total covered count of a catalogue list below `M`. -/
def sumCounts : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | q :: cs, M => count q M + sumCounts cs M

/-- Total of eighth powers of covered counts of a
catalogue list below `M`. -/
def sumEighth : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | q :: cs, M => count q M * (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * count q M)))))) +
      sumEighth cs M

theorem two_mul_le_add_sq (x y : Nat) :
    x * y + x * y ≤ x * x + y * y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    have hcomm : x * d = d * x := Nat.mul_comm x d
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    have hcomm : y * d = d * y := Nat.mul_comm y d
    simp only [Nat.add_mul, Nat.mul_add]
    omega

/-- Tangent bound for the eighth power at `b`:
`8 * b^7 * a <= a^8 + 7 * b^8`, the difference being
`(a - b)^2 * (a^6 + 2 * a^5 * b + 3 * a^4 * b^2 +
4 * a^3 * b^3 + 5 * a^2 * b^4 + 6 * a * b^5 + 7 * b^6)`.
Proof is the binary AM-GM tree
`2 a^4 b^4 ≤ a^8 + b^8`, `2 a^2 b^6 ≤ a^4 b^4 + b^8`,
`2 a b^7 ≤ a^2 b^6 + b^8` combined with weights
`1, 2, 4`. -/
theorem tangent_le (a b : Nat) :
    (b * (b * (b * (b * (b * (b * b)))))) * a +
        (b * (b * (b * (b * (b * (b * b)))))) * a +
        (b * (b * (b * (b * (b * (b * b)))))) * a +
        (b * (b * (b * (b * (b * (b * b)))))) * a +
        (b * (b * (b * (b * (b * (b * b)))))) * a +
        (b * (b * (b * (b * (b * (b * b)))))) * a +
        (b * (b * (b * (b * (b * (b * b)))))) * a +
        (b * (b * (b * (b * (b * (b * b)))))) * a ≤
      a * (a * (a * (a * (a * (a * (a * a)))))) +
        (b * (b * (b * (b * (b * (b * (b * b)))))) +
          b * (b * (b * (b * (b * (b * (b * b)))))) +
          b * (b * (b * (b * (b * (b * (b * b)))))) +
          b * (b * (b * (b * (b * (b * (b * b)))))) +
          b * (b * (b * (b * (b * (b * (b * b)))))) +
          b * (b * (b * (b * (b * (b * (b * b)))))) +
          b * (b * (b * (b * (b * (b * (b * b))))))) := by
  have s1 := two_mul_le_add_sq (a * (a * (a * a)))
    (b * (b * (b * b)))
  have s2 := two_mul_le_add_sq ((a * a) * (b * b))
    (b * (b * (b * b)))
  have s3 := two_mul_le_add_sq (a * (b * (b * b)))
    (b * (b * (b * b)))
  have e1 : (a * (a * (a * a))) * (a * (a * (a * a))) =
      a * (a * (a * (a * (a * (a * (a * a)))))) := by ac_rfl
  have e2 : (b * (b * (b * b))) * (b * (b * (b * b))) =
      b * (b * (b * (b * (b * (b * (b * b)))))) := by ac_rfl
  have e3 : ((a * a) * (b * b)) * ((a * a) * (b * b)) =
      (a * (a * (a * a))) * (b * (b * (b * b))) := by ac_rfl
  have e4 : (a * (b * (b * b))) * (a * (b * (b * b))) =
      ((a * a) * (b * b)) * (b * (b * (b * b))) := by ac_rfl
  have e5 : (a * (b * (b * b))) * (b * (b * (b * b))) =
      (b * (b * (b * (b * (b * (b * b)))))) * a := by ac_rfl
  omega

/-- Summed tangent bound: for every scale `k` and target
`b`, eight copies of `(b^7) * (k * sumCounts)` are at most
`(k^8) * sumEighth` plus seven copies of `b^8` per
catalogue. -/
theorem tangent_sum_le (k b M : Nat) :
    ∀ cs : List (Nat → Bool),
      (b * (b * (b * (b * (b * (b * b)))))) * (k * sumCounts cs M) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * sumCounts cs M) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * sumCounts cs M) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * sumCounts cs M) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * sumCounts cs M) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * sumCounts cs M) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * sumCounts cs M) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * sumCounts cs M) ≤
        (k * k * k * k * k * k * k * k) * sumEighth cs M +
          cs.length * (b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b))))))) := by
  intro cs
  induction cs with
  | nil => simp [sumCounts, sumEighth]
  | cons q cs ih =>
    show (b * (b * (b * (b * (b * (b * b)))))) * (k * (count q M + sumCounts cs M)) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * (count q M + sumCounts cs M)) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * (count q M + sumCounts cs M)) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * (count q M + sumCounts cs M)) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * (count q M + sumCounts cs M)) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * (count q M + sumCounts cs M)) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * (count q M + sumCounts cs M)) +
          (b * (b * (b * (b * (b * (b * b)))))) * (k * (count q M + sumCounts cs M)) ≤
        (k * k * k * k * k * k * k * k) *
          (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * count q M)))))) +
            sumEighth cs M) +
          (q :: cs).length * (b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))) +
            b * (b * (b * (b * (b * (b * (b * b)))))))
    simp only [List.length_cons, Nat.mul_add, Nat.add_mul,
      Nat.one_mul]
    have ht := tangent_le (k * count q M) b
    have height : (k * count q M) * ((k * count q M) * ((k * count q M) * ((k * count q M) * ((k * count q M) * ((k * count q M) * ((k * count q M) * (k * count q M))))))) =
        (k * k * k * k * k * k * k * k) *
          (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * count q M))))))) := by
      ac_rfl
    rw [height] at ht
    simp only [Nat.mul_add] at ih
    omega

/-- Octic power-mean inequality: the eighth power of the
total covered count is at most the seventh power of the
list length times the total eighth-power count. -/
theorem octic_mean (M : Nat) :
    ∀ cs : List (Nat → Bool),
      sumCounts cs M * (sumCounts cs M * (sumCounts cs M * (sumCounts cs M * (sumCounts cs M * (sumCounts cs M * (sumCounts cs M * sumCounts cs M)))))) ≤
        (cs.length * cs.length * cs.length * cs.length *
          cs.length * cs.length * cs.length) *
          sumEighth cs M := by
  intro cs
  cases cs with
  | nil => simp [sumCounts, sumEighth]
  | cons q cs =>
    have hL : 0 < (q :: cs).length := by simp
    have h := tangent_sum_le (q :: cs).length
      (sumCounts (q :: cs) M) M (q :: cs)
    have hLHS : (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * sumCounts (q :: cs) M))))) ) *
        ((q :: cs).length * sumCounts (q :: cs) M) =
        (q :: cs).length * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * sumCounts (q :: cs) M))))))) := by
      ac_rfl
    have hRHS : ((q :: cs).length * (q :: cs).length *
        (q :: cs).length * (q :: cs).length *
        (q :: cs).length * (q :: cs).length *
        (q :: cs).length * (q :: cs).length) *
        sumEighth (q :: cs) M =
        (q :: cs).length * (((q :: cs).length *
          (q :: cs).length * (q :: cs).length *
          (q :: cs).length * (q :: cs).length *
          (q :: cs).length * (q :: cs).length) *
          sumEighth (q :: cs) M) := by
      ac_rfl
    rw [hLHS, hRHS] at h
    simp only [Nat.mul_add] at h
    have hcancel : (q :: cs).length * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * (sumCounts (q :: cs) M * sumCounts (q :: cs) M))))))) ≤
        (q :: cs).length * (((q :: cs).length *
          (q :: cs).length * (q :: cs).length *
          (q :: cs).length * (q :: cs).length *
          (q :: cs).length * (q :: cs).length) *
          sumEighth (q :: cs) M) := by
      omega
    exact Nat.le_of_mul_le_mul_left hcancel hL

/-- Guarded-40 octic power-mean bound. -/
theorem octic_mean40 (cs : List (Nat → Bool)) :
    sumCounts cs 40 * (sumCounts cs 40 * (sumCounts cs 40 * (sumCounts cs 40 * (sumCounts cs 40 * (sumCounts cs 40 * (sumCounts cs 40 * sumCounts cs 40)))))) ≤
      (cs.length * cs.length * cs.length * cs.length *
        cs.length * cs.length * cs.length) *
        sumEighth cs 40 :=
  octic_mean 40 cs

/-- Each eighth-power count is at most
`M * M * M * M * M * M * M` times the count. -/
theorem sumEighth_le_septic_mul_sum (M : Nat) :
    ∀ cs : List (Nat → Bool),
      sumEighth cs M ≤ (M * M * M * M * M * M * M) * sumCounts cs M := by
  intro cs
  induction cs with
  | nil => simp [sumCounts, sumEighth]
  | cons q cs ih =>
    show count q M * (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * count q M)))))) + sumEighth cs M ≤
      (M * M * M * M * M * M * M) * (count q M + sumCounts cs M)
    rw [Nat.mul_add]
    have h1 : count q M * (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * count q M)))))) ≤
        (M * M * M * M * M * M * M) * count q M := by
      have h2 : count q M * (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * count q M)))))) ≤
          M * (M * (M * (M * (M * (M * (M * count q M)))))) :=
        Nat.mul_le_mul (count_le q M)
          (Nat.mul_le_mul (count_le q M)
            (Nat.mul_le_mul (count_le q M)
              (Nat.mul_le_mul (count_le q M)
                (Nat.mul_le_mul (count_le q M)
                  (Nat.mul_le_mul (count_le q M)
                    (Nat.mul_le_mul (count_le q M) (Nat.le_refl _)))))))
      have h3 : M * (M * (M * (M * (M * (M * (M * count q M)))))) =
          (M * M * M * M * M * M * M) * count q M := by
        ac_rfl
      rwa [h3] at h2
    omega

/-- Each eighth-power count is at most
`M * (M * (M * (M * (M * (M * (M * M))))))`. -/
theorem sumEighth_le_length_mul_eighth (M : Nat) :
    ∀ cs : List (Nat → Bool),
      sumEighth cs M ≤ cs.length * (M * (M * (M * (M * (M * (M * (M * M))))))) := by
  intro cs
  induction cs with
  | nil => simp [sumEighth]
  | cons q cs ih =>
    show count q M * (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * count q M)))))) + sumEighth cs M ≤
      (q :: cs).length * (M * (M * (M * (M * (M * (M * (M * M)))))))
    simp only [List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    have h1 : count q M * (count q M * (count q M * (count q M * (count q M * (count q M * (count q M * count q M)))))) ≤
        M * (M * (M * (M * (M * (M * (M * M)))))) :=
      Nat.mul_le_mul (count_le q M)
        (Nat.mul_le_mul (count_le q M)
          (Nat.mul_le_mul (count_le q M)
            (Nat.mul_le_mul (count_le q M)
              (Nat.mul_le_mul (count_le q M)
                (Nat.mul_le_mul (count_le q M)
                  (Nat.mul_le_mul (count_le q M) (count_le q M)))))))
    omega

/-- Eighth-power-mean member from above: a nonempty list has a
member whose eighth-power count, times the length, is at least
the total eighth-power count. -/
theorem exists_eighth_ge {cs : List (Nat → Bool)} {M : Nat}
    (hne : cs ≠ []) :
    ∃ p : Nat → Bool, p ∈ cs ∧
      sumEighth cs M ≤
        cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))) := by
  rcases Classical.em (∃ p : Nat → Bool, p ∈ cs ∧
      sumEighth cs M ≤
        cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))))
    with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ p : Nat → Bool, p ∈ cs →
        cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))) <
          sumEighth cs M := by
      intro p hp
      rcases Classical.em
          (sumEighth cs M ≤
            cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))))
        with hle | hle
      · exact absurd ⟨p, hp, hle⟩ hex
      · omega
    have hsum : ∀ cs' : List (Nat → Bool), cs' ≠ [] →
        (∀ p : Nat → Bool, p ∈ cs' →
          cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))) <
            sumEighth cs M) →
        cs.length * sumEighth cs' M < cs'.length * sumEighth cs M := by
      intro cs'
      induction cs' with
      | nil => intro hne' _; exact absurd rfl hne'
      | cons a cs' ih =>
        intro _ h'
        show cs.length *
            (count a M * (count a M * (count a M * (count a M * (count a M * (count a M * (count a M * count a M)))))) +
              sumEighth cs' M) <
          (a :: cs').length * sumEighth cs M
        simp only [List.length_cons]
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        have ha := h' a List.mem_cons_self
        rcases Classical.em (cs' = []) with hempty | hempty
        · subst hempty
          simp [sumEighth]
          omega
        · have htail := ih hempty
            (fun p hp => h' p (List.mem_cons_of_mem a hp))
          omega
    have hlt := hsum cs hne hall
    omega

/-- Eighth-power-mean member from below: a nonempty list has a
member whose eighth-power count, times the length, is at most
the total eighth-power count. -/
theorem exists_eighth_le {cs : List (Nat → Bool)} {M : Nat}
    (hne : cs ≠ []) :
    ∃ p : Nat → Bool, p ∈ cs ∧
      cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))) ≤
        sumEighth cs M := by
  rcases Classical.em (∃ p : Nat → Bool, p ∈ cs ∧
      cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))) ≤
        sumEighth cs M)
    with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ p : Nat → Bool, p ∈ cs →
        sumEighth cs M <
          cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))) := by
      intro p hp
      rcases Classical.em
          (cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M))))))) ≤
            sumEighth cs M)
        with hle | hle
      · exact absurd ⟨p, hp, hle⟩ hex
      · omega
    have hsum : ∀ cs' : List (Nat → Bool), cs' ≠ [] →
        (∀ p : Nat → Bool, p ∈ cs' →
          sumEighth cs M <
            cs.length * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * (count p M * count p M)))))))) →
        cs'.length * sumEighth cs M < cs.length * sumEighth cs' M := by
      intro cs'
      induction cs' with
      | nil => intro hne' _; exact absurd rfl hne'
      | cons a cs' ih =>
        intro _ h'
        show (a :: cs').length * sumEighth cs M <
          cs.length *
            (count a M * (count a M * (count a M * (count a M * (count a M * (count a M * (count a M * count a M)))))) +
              sumEighth cs' M)
        simp only [List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have ha := h' a List.mem_cons_self
        rcases Classical.em (cs' = []) with hempty | hempty
        · subst hempty
          simp [sumEighth]
          omega
        · have htail := ih hempty
            (fun p hp => h' p (List.mem_cons_of_mem a hp))
          omega
    have hlt := hsum cs hne hall
    omega

/-- A list with no full member has total eighth-power count at
most `length * (M - 1) ^ 8`. -/
theorem sumEighth_le_of_no_full {M : Nat} :
    ∀ cs : List (Nat → Bool),
      (∀ p : Nat → Bool, p ∈ cs → count p M < M) →
      sumEighth cs M ≤
        cs.length * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * (M - 1)))))))) := by
  intro cs
  induction cs with
  | nil => intro _; simp [sumEighth]
  | cons a cs ih =>
    intro h'
    show count a M * (count a M * (count a M * (count a M * (count a M * (count a M * (count a M * count a M)))))) + sumEighth cs M ≤
      (a :: cs).length * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * (M - 1))))))))
    simp only [List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    have ha := h' a List.mem_cons_self
    have htail := ih (fun p hp => h' p (List.mem_cons_of_mem a hp))
    have h1 : count a M * (count a M * (count a M * (count a M * (count a M * (count a M * (count a M * count a M)))))) ≤
        (M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * (M - 1))))))) :=
      Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega)
          (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega)
              (Nat.mul_le_mul (by omega)
                (Nat.mul_le_mul (by omega)
                  (Nat.mul_le_mul (by omega) (by omega)))))))
    omega

/-- Full-member criterion: total eighth-power count above
`length * (M - 1) ^ 8` forces a full member catalogue. -/
theorem exists_full_of_sumEighth_gt {cs : List (Nat → Bool)}
    {M : Nat}
    (h : cs.length * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * (M - 1)))))))) <
      sumEighth cs M) :
    ∃ p : Nat → Bool, p ∈ cs ∧
      ∀ r : Nat, r < M → p r = true := by
  rcases Classical.em (∃ p : Nat → Bool, p ∈ cs ∧
      ∀ r : Nat, r < M → p r = true) with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ p : Nat → Bool, p ∈ cs → count p M < M := by
      intro p hp
      rcases Classical.em (count p M < M) with hlt | hlt
      · exact hlt
      · exfalso
        have hcount : count p M = M := by
          have hle := count_le p M
          omega
        exact hex ⟨p, hp, all_of_count_eq hcount⟩
    have hle := sumEighth_le_of_no_full cs hall
    omega

/-- Guarded-40 full-member criterion. -/
theorem exists_full40_of_sumEighth_gt {cs : List (Nat → Bool)}
    (h : cs.length * (39 * (39 * (39 * (39 * (39 * (39 * (39 * 39))))))) < sumEighth cs 40) :
    ∃ p : Nat → Bool, p ∈ cs ∧
      ∀ r : Nat, r < 40 → p r = true :=
  exists_full_of_sumEighth_gt h

/-- An all-full list attains the maximal total eighth-power
count `length * (M * (M * (M * (M * (M * (M * (M * M)))))))`. -/
theorem sumEighth_eq_of_all_full {M : Nat} :
    ∀ cs : List (Nat → Bool),
      (∀ p : Nat → Bool, p ∈ cs →
        ∀ r : Nat, r < M → p r = true) →
      sumEighth cs M = cs.length * (M * (M * (M * (M * (M * (M * (M * M))))))) := by
  intro cs
  induction cs with
  | nil => intro _; simp [sumEighth]
  | cons a cs ih =>
    intro h'
    show count a M * (count a M * (count a M * (count a M * (count a M * (count a M * (count a M * count a M)))))) + sumEighth cs M =
      (a :: cs).length * (M * (M * (M * (M * (M * (M * (M * M)))))))
    simp only [List.length_cons]
    rw [Nat.add_mul, Nat.one_mul,
      count_eq_of_all (h' a List.mem_cons_self),
      ih (fun p hp => h' p (List.mem_cons_of_mem a hp))]
    omega

/-- At or below the full-member threshold, a nonempty list
has a member leaving a concrete uncovered residue. -/
theorem exists_gap_of_sumEighth_le {cs : List (Nat → Bool)}
    {M : Nat} (hne : cs ≠ []) (hM : 0 < M)
    (h : sumEighth cs M ≤
      cs.length * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * (M - 1))))))))) :
    ∃ p : Nat → Bool, p ∈ cs ∧
      ∃ r : Nat, r < M ∧ p r = false := by
  rcases Classical.em (∃ p : Nat → Bool, p ∈ cs ∧
      ∃ r : Nat, r < M ∧ p r = false) with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ p : Nat → Bool, p ∈ cs →
        ∀ r : Nat, r < M → p r = true := by
      intro p hp r hr
      cases hpr : p r with
      | true => rfl
      | false => exact absurd ⟨p, hp, r, hr, hpr⟩ hex
    have heq := sumEighth_eq_of_all_full cs hall
    have hlen : 0 < cs.length := by
      cases cs with
      | nil => exact absurd rfl hne
      | cons a cs => simp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp hM)
    have e2 : n.succ = n + 1 := rfl
    rw [e2] at h heq
    have e1 : n + 1 - 1 = n := rfl
    rw [e1] at h
    have hlt : n * (n * (n * (n * (n * (n * (n * n)))))) < (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (n + 1))))))) := by
      have step1 : n * (n * (n * (n * (n * (n * (n * n)))))) ≤
          n * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (n + 1))))))) :=
        Nat.mul_le_mul_left n
          (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega)
              (Nat.mul_le_mul (by omega)
                (Nat.mul_le_mul (by omega)
                  (Nat.mul_le_mul (by omega)
                    (Nat.mul_le_mul (by omega) (by omega)))))))
      have step2 : n * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (n + 1))))))) <
          (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (n + 1))))))) :=
        (Nat.mul_lt_mul_right
          (Nat.mul_pos (Nat.succ_pos n)
            (Nat.mul_pos (Nat.succ_pos n)
              (Nat.mul_pos (Nat.succ_pos n)
                (Nat.mul_pos (Nat.succ_pos n)
                  (Nat.mul_pos (Nat.succ_pos n)
                    (Nat.mul_pos (Nat.succ_pos n)
                      (Nat.succ_pos n)))))))).mpr
          (by omega)
      omega
    have hlt2 : cs.length * (n * (n * (n * (n * (n * (n * (n * n))))))) <
        cs.length * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (n + 1)))))))) :=
      (Nat.mul_lt_mul_left hlen).mpr hlt
    omega

/-- Sharpness, and the octic bound manufactures no
coverage: at `M = 3` the list `{0,1,2}, {0,1,2}, {}`
has strict octic-mean inequality
`1679616 < 2187 * 13122` yet its third member is empty,
while the constant list `{0,1,2}, {0,1,2}` attains
equality `1679616 = 128 * 13122`. -/
theorem octic_sharp_not_all_full :
    sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 * sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3)))))) <
      ([(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)].length * [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)].length *
        [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)].length * [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)].length *
        [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)].length * [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)].length *
        [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)].length) *
      sumEighth [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 ∧
    sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 * (sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 * sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3)))))) =
      ([(fun r => decide (r < 3)),
        (fun r => decide (r < 3))].length *
        [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))].length *
        [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))].length * [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))].length *
        [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))].length * [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))].length *
        [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))].length) *
      sumEighth [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 ∧
    ¬ ∀ p : Nat → Bool,
      p ∈ [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] →
      ∀ r : Nat, r < 3 → p r = true := by
  refine ⟨by decide, by decide, ?_⟩
  intro hall
  have h0 := hall (fun _ => false)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)) 0 (by decide)
  revert h0; decide

/-- Payment assembly: a full member catalogue, with its
covered classes paid, pays every parameter. -/
theorem q_of_octic_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M) (_hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv (hpaid (v % M) hr (hfull (v % M) hr) v rfl)

/-- Eighth-power-count assembly: a catalogue list whose
total eighth-power count exceeds `length * (M - 1) ^ 8`, every member
of which has its covered classes paid, pays every
parameter (the forced full member does the work). -/
theorem q_of_sumEighth_gt_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    (hM : 0 < M)
    (hsum : cs.length * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * (M - 1)))))))) <
      sumEighth cs M)
    (hpaid : ∀ p : Nat → Bool, p ∈ cs →
      ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  rcases exists_full_of_sumEighth_gt hsum with ⟨p, hp, hfull⟩
  exact q_of_octic_full_paid hinv hM hp hfull (hpaid p hp)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_octic_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M : Nat} {p : Nat → Bool}
    (hM : 0 < M) (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_octic_full_paid hinv hM hp hfull hpaid

/-- Guarded-40 form. -/
theorem q_guarded40_of_octic_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {p : Nat → Bool} (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < 40 → p r = true)
    (hpaid : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_octic_full_paid hinv (by decide) hp hfull hpaid

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_octic_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M) (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_octic_full_paid hinv hM hp hfull hpaid

/-- Gap localization: at or below the full-member threshold
some member catalogue has a concrete uncovered residue, a
class this assembly does not pay from that member. -/
theorem exists_unpaid_gap_of_sumEighth_le
    {cs : List (Nat → Bool)}
    {M : Nat} (hne : cs ≠ []) (hM : 0 < M)
    (h : sumEighth cs M ≤
      cs.length * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * ((M - 1) * (M - 1))))))))) :
    ∃ p : Nat → Bool, p ∈ cs ∧ ∃ r : Nat, r < M ∧ p r = false :=
  exists_gap_of_sumEighth_le hne hM h

end OcticBridge
