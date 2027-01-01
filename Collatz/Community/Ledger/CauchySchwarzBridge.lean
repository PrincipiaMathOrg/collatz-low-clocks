set_option maxRecDepth 10000
/- Cauchy--Schwarz catalogue bridge for shortcut-invariant
predicates.

MarkovBridge (n-d287b68df4) bounds how many catalogues can be
large or short from the total covered count, ChebyshevBridge
(n-e8ca39c23c) bounds far-from-target catalogues from the total
squared deviation, and SecondMomentBridge (n-1f79b3e4e8) is the
second-moment interface.  This file is the plain finite
Cauchy--Schwarz principle for a list `cs` of catalogues below
`M`, with `sumCounts cs M` the total covered count and
`sumSq cs M` the total of squared covered counts.  No
probability is involved; the proof is exact double counting
via the cross-term bound `cross_sum_le`.

* `cauchy_schwarz`: `sumCounts cs M * sumCounts cs M <=
  cs.length * sumSq cs M` (Guarded-40 form included).
* `sumSq_le_mul_sum`: `sumSq cs M <= M * sumCounts cs M`, and
  `sumSq_le_length_mul_sq`: `sumSq cs M <=
  cs.length * (M * M)`.
* Root-mean-square members: a nonempty list has a member with
  `sumSq cs M <= cs.length * (count p M * count p M)`
  (`exists_rms_ge`) and a member with the reverse inequality
  (`exists_rms_le`).
* Full-member criterion: `cs.length * (M * (M - 1)) <
  sumSq cs M` forces a full member catalogue
  (`exists_full_of_sumSq_gt`, Guarded-40 form included), since
  a non-full catalogue contributes at most `M * (M - 1)` to
  `sumSq`.  Dually, at or below that threshold (nonempty list,
  `0 < M`) some member leaves a concrete uncovered residue
  (`exists_gap_of_sumSq_le`).  All-full lists attain
  `sumSq cs M = cs.length * (M * M)`.
* Cauchy--Schwarz manufactures no coverage: at `M = 3` the
  list `[{0,1,2}, {0,1,2}, {}]` has strict inequality
  `6 * 6 < 3 * 18` while its third member is empty, and the
  constant list `[{0,1,2}, {0,1,2}]` attains equality
  `6 * 6 = 2 * 18` (`cauchy_sharp_not_all_full`).

Payment assembly `q_of_cauchy_full_paid`: a full member
catalogue (for instance one forced by
`exists_full_of_sumSq_gt`), with its covered classes paid,
pays every parameter, with Guarded (`82 + 576 * u`, including
the 40-class form) and affine Unified-style row forms.
Exhibiting a concrete catalogue list with a full member and
its class payments remains the work; a Cauchy--Schwarz bound
alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).  Counting infrastructure
(`count`, `sumCounts`, full/gap criteria) follows
MarkovBridge (n-d287b68df4), credited, not duplicated in
scope: the squared-count bounds above are the new content.

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/


namespace CauchySchwarzBridge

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

theorem exists_false_of_count_lt {p : Nat → Bool} {L : Nat}
    (h : count p L < L) : ∃ r : Nat, r < L ∧ p r = false := by
  rcases Classical.em (∃ r : Nat, r < L ∧ p r = false) with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ r : Nat, r < L → p r = true := by
      intro r hr
      cases hp : p r with
      | true => rfl
      | false => exact absurd ⟨r, hr, hp⟩ hex
    rw [count_eq_of_all hall] at h
    omega

/-- Total covered count of a catalogue list below `M`. -/
def sumCounts : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | q :: cs, M => count q M + sumCounts cs M


/-- Total of squared covered counts of a catalogue list
below `M`. -/
def sumSq : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | q :: cs, M => count q M * count q M + sumSq cs M

theorem expand_add_mul_self (a s : Nat) :
    (a + s) * (a + s) = a * a + (a * s + a * s) + s * s := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm s a]
  omega

/-- Cross-term bound `a * c + a * c <= a * a + c * c`. -/
theorem cross_le (a c : Nat) : a * c + a * c ≤ a * a + c * c := by
  rcases Nat.le_total a c with h | h
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    rw [expand_add_mul_self, Nat.mul_add]
    omega
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    rw [expand_add_mul_self, Nat.add_mul, Nat.mul_comm d c]
    omega

/-- Summed cross-term bound: for every `a`,
`a * sumCounts + a * sumCounts <= length * (a * a) + sumSq`.
This is `sum (a - count)^2 >= 0` expanded. -/
theorem cross_sum_le (a M : Nat) :
    ∀ cs : List (Nat → Bool),
      a * sumCounts cs M + a * sumCounts cs M ≤
        cs.length * (a * a) + sumSq cs M := by
  intro cs
  induction cs with
  | nil => simp [sumCounts, sumSq]
  | cons q cs ih =>
    show a * (count q M + sumCounts cs M) +
          a * (count q M + sumCounts cs M) ≤
        (q :: cs).length * (a * a) +
          (count q M * count q M + sumSq cs M)
    simp only [List.length_cons]
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have hcross := cross_le a (count q M)
    omega

/-- Cauchy--Schwarz: the squared total covered count is at
most the list length times the total squared count. -/
theorem cauchy_schwarz (M : Nat) :
    ∀ cs : List (Nat → Bool),
      sumCounts cs M * sumCounts cs M ≤
        cs.length * sumSq cs M := by
  intro cs
  induction cs with
  | nil => simp [sumCounts, sumSq]
  | cons q cs ih =>
    show (count q M + sumCounts cs M) *
          (count q M + sumCounts cs M) ≤
        (q :: cs).length *
          (count q M * count q M + sumSq cs M)
    simp only [List.length_cons]
    rw [expand_add_mul_self, Nat.add_mul, Nat.one_mul,
      Nat.mul_add]
    have hcross := cross_sum_le (count q M) M cs
    omega

/-- Guarded-40 Cauchy--Schwarz bound. -/
theorem cauchy40_schwarz (cs : List (Nat → Bool)) :
    sumCounts cs 40 * sumCounts cs 40 ≤
      cs.length * sumSq cs 40 :=
  cauchy_schwarz 40 cs

/-- Each squared count is at most `M` times the count. -/
theorem sumSq_le_mul_sum (M : Nat) :
    ∀ cs : List (Nat → Bool),
      sumSq cs M ≤ M * sumCounts cs M := by
  intro cs
  induction cs with
  | nil => simp [sumCounts, sumSq]
  | cons q cs ih =>
    show count q M * count q M + sumSq cs M ≤
      M * (count q M + sumCounts cs M)
    rw [Nat.mul_add]
    have h1 : count q M * count q M ≤ M * count q M :=
      Nat.mul_le_mul (count_le q M) (Nat.le_refl _)
    omega

/-- Each squared count is at most `M * M`. -/
theorem sumSq_le_length_mul_sq (M : Nat) :
    ∀ cs : List (Nat → Bool),
      sumSq cs M ≤ cs.length * (M * M) := by
  intro cs
  induction cs with
  | nil => simp [sumSq]
  | cons q cs ih =>
    show count q M * count q M + sumSq cs M ≤
      (q :: cs).length * (M * M)
    simp only [List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    have h1 : count q M * count q M ≤ M * M :=
      Nat.mul_le_mul (count_le q M) (count_le q M)
    omega

/-- Root-mean-square member from above: a nonempty list has
a member whose squared count, times the length, is at least
the total squared count. -/
theorem exists_rms_ge {cs : List (Nat → Bool)} {M : Nat}
    (hne : cs ≠ []) :
    ∃ p : Nat → Bool, p ∈ cs ∧
      sumSq cs M ≤ cs.length * (count p M * count p M) := by
  rcases Classical.em (∃ p : Nat → Bool, p ∈ cs ∧
      sumSq cs M ≤ cs.length * (count p M * count p M))
    with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ p : Nat → Bool, p ∈ cs →
        cs.length * (count p M * count p M) < sumSq cs M := by
      intro p hp
      rcases Classical.em
          (sumSq cs M ≤ cs.length * (count p M * count p M))
        with hle | hle
      · exact absurd ⟨p, hp, hle⟩ hex
      · omega
    have hsum : ∀ cs' : List (Nat → Bool), cs' ≠ [] →
        (∀ p : Nat → Bool, p ∈ cs' →
          cs.length * (count p M * count p M) < sumSq cs M) →
        cs.length * sumSq cs' M < cs'.length * sumSq cs M := by
      intro cs'
      induction cs' with
      | nil => intro hne' _; exact absurd rfl hne'
      | cons a cs' ih =>
        intro _ h'
        show cs.length * (count a M * count a M + sumSq cs' M) <
          (a :: cs').length * sumSq cs M
        simp only [List.length_cons]
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        have ha := h' a List.mem_cons_self
        rcases Classical.em (cs' = []) with hempty | hempty
        · subst hempty
          simp [sumSq]
          omega
        · have htail := ih hempty
            (fun p hp => h' p (List.mem_cons_of_mem a hp))
          omega
    have hlt := hsum cs hne hall
    omega

/-- Root-mean-square member from below: a nonempty list has
a member whose squared count, times the length, is at most
the total squared count. -/
theorem exists_rms_le {cs : List (Nat → Bool)} {M : Nat}
    (hne : cs ≠ []) :
    ∃ p : Nat → Bool, p ∈ cs ∧
      cs.length * (count p M * count p M) ≤ sumSq cs M := by
  rcases Classical.em (∃ p : Nat → Bool, p ∈ cs ∧
      cs.length * (count p M * count p M) ≤ sumSq cs M)
    with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ p : Nat → Bool, p ∈ cs →
        sumSq cs M < cs.length * (count p M * count p M) := by
      intro p hp
      rcases Classical.em
          (cs.length * (count p M * count p M) ≤ sumSq cs M)
        with hle | hle
      · exact absurd ⟨p, hp, hle⟩ hex
      · omega
    have hsum : ∀ cs' : List (Nat → Bool), cs' ≠ [] →
        (∀ p : Nat → Bool, p ∈ cs' →
          sumSq cs M < cs.length * (count p M * count p M)) →
        cs'.length * sumSq cs M < cs.length * sumSq cs' M := by
      intro cs'
      induction cs' with
      | nil => intro hne' _; exact absurd rfl hne'
      | cons a cs' ih =>
        intro _ h'
        show (a :: cs').length * sumSq cs M <
          cs.length * (count a M * count a M + sumSq cs' M)
        simp only [List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have ha := h' a List.mem_cons_self
        rcases Classical.em (cs' = []) with hempty | hempty
        · subst hempty
          simp [sumSq]
          omega
        · have htail := ih hempty
            (fun p hp => h' p (List.mem_cons_of_mem a hp))
          omega
    have hlt := hsum cs hne hall
    omega

/-- A list with no full member has total squared count at
most `length * (M * (M - 1))`. -/
theorem sumSq_le_of_no_full {M : Nat} :
    ∀ cs : List (Nat → Bool),
      (∀ p : Nat → Bool, p ∈ cs → count p M < M) →
      sumSq cs M ≤ cs.length * (M * (M - 1)) := by
  intro cs
  induction cs with
  | nil => intro _; simp [sumSq]
  | cons a cs ih =>
    intro h'
    show count a M * count a M + sumSq cs M ≤
      (a :: cs).length * (M * (M - 1))
    simp only [List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    have ha := h' a List.mem_cons_self
    have htail := ih (fun p hp => h' p (List.mem_cons_of_mem a hp))
    have h1 : count a M * count a M ≤ M * (M - 1) :=
      Nat.mul_le_mul (count_le a M) (by omega)
    omega

/-- Full-member criterion: total squared count above
`length * (M * (M - 1))` forces a full member catalogue. -/
theorem exists_full_of_sumSq_gt {cs : List (Nat → Bool)}
    {M : Nat}
    (h : cs.length * (M * (M - 1)) < sumSq cs M) :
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
    have hle := sumSq_le_of_no_full cs hall
    omega

/-- Guarded-40 full-member criterion. -/
theorem exists_full40_of_sumSq_gt {cs : List (Nat → Bool)}
    (h : cs.length * (40 * 39) < sumSq cs 40) :
    ∃ p : Nat → Bool, p ∈ cs ∧
      ∀ r : Nat, r < 40 → p r = true :=
  exists_full_of_sumSq_gt h

/-- An all-full list attains the maximal total squared
count `length * (M * M)`. -/
theorem sumSq_eq_of_all_full {M : Nat} :
    ∀ cs : List (Nat → Bool),
      (∀ p : Nat → Bool, p ∈ cs →
        ∀ r : Nat, r < M → p r = true) →
      sumSq cs M = cs.length * (M * M) := by
  intro cs
  induction cs with
  | nil => intro _; simp [sumSq]
  | cons a cs ih =>
    intro h'
    show count a M * count a M + sumSq cs M =
      (a :: cs).length * (M * M)
    simp only [List.length_cons]
    rw [Nat.add_mul, Nat.one_mul,
      count_eq_of_all (h' a List.mem_cons_self),
      ih (fun p hp => h' p (List.mem_cons_of_mem a hp))]
    omega

/-- At or below the full-member threshold, a nonempty list
has a member leaving a concrete uncovered residue. -/
theorem exists_gap_of_sumSq_le {cs : List (Nat → Bool)}
    {M : Nat} (hne : cs ≠ []) (hM : 0 < M)
    (h : sumSq cs M ≤ cs.length * (M * (M - 1))) :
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
    have heq := sumSq_eq_of_all_full cs hall
    have hlen : 0 < cs.length := by
      cases cs with
      | nil => exact absurd rfl hne
      | cons a cs => simp
    have hlt : M * (M - 1) < M * M :=
      (Nat.mul_lt_mul_left hM).mpr (by omega)
    have hlt2 : cs.length * (M * (M - 1)) <
        cs.length * (M * M) :=
      (Nat.mul_lt_mul_left hlen).mpr hlt
    omega

/-- Sharpness, and Cauchy--Schwarz manufactures no coverage:
at `M = 3` the list `[{0,1,2}, {0,1,2}, {}]` has strict
Cauchy--Schwarz inequality yet its third member is empty,
while the constant list `[{0,1,2}, {0,1,2}]` attains
equality. -/
theorem cauchy_sharp_not_all_full :
    sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 *
      sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 <
      [(fun r => decide (r < 3)), (fun r => decide (r < 3)),
        (fun _ => false)].length *
      sumSq [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 ∧
    sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 *
      sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 =
      [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))].length *
      sumSq [(fun r => decide (r < 3)),
        (fun r => decide (r < 3))] 3 ∧
    ¬ ∀ p : Nat → Bool,
      p ∈ [(fun r => decide (r < 3)), (fun r => decide (r < 3)),
        (fun _ => false)] →
      ∀ r : Nat, r < 3 → p r = true := by
  refine ⟨by decide, by decide, ?_⟩
  intro hall
  have h0 := hall (fun _ => false)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)) 0 (by decide)
  revert h0; decide

/-- Payment assembly: a full member catalogue, with its
covered classes paid, pays every parameter. -/
theorem q_of_cauchy_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M) (_hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv (hpaid (v % M) hr (hfull (v % M) hr) v rfl)

/-- Squared-count assembly: a catalogue list whose total
squared count exceeds `length * (M * (M - 1))`, every member
of which has its covered classes paid, pays every parameter
(the forced full member does the work). -/
theorem q_of_sumSq_gt_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    (hM : 0 < M)
    (hsum : cs.length * (M * (M - 1)) < sumSq cs M)
    (hpaid : ∀ p : Nat → Bool, p ∈ cs →
      ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  rcases exists_full_of_sumSq_gt hsum with ⟨p, hp, hfull⟩
  exact q_of_cauchy_full_paid hinv hM hp hfull (hpaid p hp)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_cauchy_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M : Nat} {p : Nat → Bool}
    (hM : 0 < M) (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_cauchy_full_paid hinv hM hp hfull hpaid

/-- Guarded-40 form. -/
theorem q_guarded40_of_cauchy_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {p : Nat → Bool} (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < 40 → p r = true)
    (hpaid : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_cauchy_full_paid hinv (by decide) hp hfull hpaid

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_cauchy_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M) (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_cauchy_full_paid hinv hM hp hfull hpaid

/-- Gap localization: at or below the full-member threshold
some member catalogue has a concrete uncovered residue, a
class this assembly does not pay from that member. -/
theorem exists_unpaid_gap_of_sumSq_le {cs : List (Nat → Bool)}
    {M : Nat} (hne : cs ≠ []) (hM : 0 < M)
    (h : sumSq cs M ≤ cs.length * (M * (M - 1))) :
    ∃ p : Nat → Bool, p ∈ cs ∧ ∃ r : Nat, r < M ∧ p r = false :=
  exists_gap_of_sumSq_le hne hM h

end CauchySchwarzBridge
