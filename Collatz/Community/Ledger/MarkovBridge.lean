set_option maxRecDepth 10000
/- Markov catalogue bridge for shortcut-invariant predicates.

QuantileBridge (n-42b4f86f51) realises every order-statistic
rank, MedianBridge (n-c15c151a97) a median member, and
CyclicAveragingBridge (n-8fe918eb3d) averages overlaps over
shifts.  This file is the plain finite Markov principle for a
list `cs` of catalogues below `M`: the total covered count
`sumCounts cs M` bounds how many catalogues can be large, and
the total gap `length * M - sumCounts cs M` bounds how many
can be short.  No probability is involved; both bounds are
exact double counting over the list.

* `markov_ge`: `k * numGE M k cs <= sumCounts cs M` -- at
  most `sumCounts / k` catalogues cover at least `k` residues.
* `markov_gap`: `d * numGap M d cs + sumCounts cs M <=
  cs.length * M` -- at most `(total gap) / d` catalogues miss
  at least `d` residues.
* `exists_count_lt_of_sum_lt`: if the total is below
  `length * k` some member covers fewer than `k` residues,
  hence (for `k <= M`) leaves a concrete uncovered residue.
* `numGE_full_eq_zero_of_sum_lt`: total below `M` means no
  catalogue is full.  `all_full_of_sum_eq`: total equal to
  `length * M` means every catalogue is full, and a nonempty
  list then has a full member.
* Markov manufactures no coverage: at `M = 3` the list
  `[{0,1,2}, {0,1,2}, {}]` attains equality in `markov_ge`
  at `k = 3` (`3 * 2 = 6 = sumCounts`) while its third member
  is empty (`markov_sharp_not_all_full`).

Payment assembly `q_of_markov_full_paid`: a full member
catalogue (for instance one forced by `all_full_of_sum_eq`),
with its covered classes paid, pays every parameter, with
Guarded (`82 + 576 * u`, including the 40-class form) and
affine Unified-style row forms.  Exhibiting a concrete
catalogue list with a full member and its class payments
remains the work; a Markov bound alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/


namespace MarkovBridge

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

/-- `numGE M k cs` is the number of catalogues in `cs` whose
covered count below `M` is at least `k`. -/
def numGE (M k : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | q :: cs => (if k ≤ count q M then 1 else 0) + numGE M k cs

/-- `numGap M d cs` is the number of catalogues in `cs` that
miss at least `d` residues below `M`. -/
def numGap (M d : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | q :: cs => (if count q M + d ≤ M then 1 else 0) + numGap M d cs

theorem sumCounts_le (M : Nat) :
    ∀ cs : List (Nat → Bool), sumCounts cs M ≤ cs.length * M := by
  intro cs
  induction cs with
  | nil => simp [sumCounts]
  | cons a cs ih =>
    show count a M + sumCounts cs M ≤ (a :: cs).length * M
    simp only [List.length_cons]
    have h1 : (cs.length + 1) * M = cs.length * M + M := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 := count_le a M
    omega

/-- Markov bound: `k` times the number of catalogues covering
at least `k` residues is at most the total covered count. -/
theorem markov_ge (M k : Nat) :
    ∀ cs : List (Nat → Bool),
      k * numGE M k cs ≤ sumCounts cs M := by
  intro cs
  induction cs with
  | nil => simp [numGE, sumCounts]
  | cons a cs ih =>
    show k * ((if k ≤ count a M then 1 else 0) + numGE M k cs) ≤
      count a M + sumCounts cs M
    by_cases h1 : k ≤ count a M <;> simp [h1]
    · have h2 : k * (1 + numGE M k cs) = k + k * numGE M k cs := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · have h2 : k * (0 + numGE M k cs) = k * numGE M k cs := by simp
      omega

/-- Guarded-40 Markov bound. -/
theorem markov40_ge (k : Nat) (cs : List (Nat → Bool)) :
    k * numGE 40 k cs ≤ sumCounts cs 40 :=
  markov_ge 40 k cs

/-- Gap Markov bound: `d` times the number of catalogues
missing at least `d` residues, plus the total covered count,
is at most `length * M`. -/
theorem markov_gap (M d : Nat) :
    ∀ cs : List (Nat → Bool),
      d * numGap M d cs + sumCounts cs M ≤ cs.length * M := by
  intro cs
  induction cs with
  | nil => simp [numGap, sumCounts]
  | cons a cs ih =>
    show d * ((if count a M + d ≤ M then 1 else 0) + numGap M d cs) +
        (count a M + sumCounts cs M) ≤ (a :: cs).length * M
    simp only [List.length_cons]
    have hlen : (cs.length + 1) * M = cs.length * M + M := by
      rw [Nat.add_mul, Nat.one_mul]
    have hcount := count_le a M
    by_cases h1 : count a M + d ≤ M <;> simp [h1]
    · have h2 : d * (1 + numGap M d cs) = d + d * numGap M d cs := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · have h2 : d * (0 + numGap M d cs) = d * numGap M d cs := by simp
      omega

/-- Guarded-40 gap Markov bound. -/
theorem markov40_gap (d : Nat) (cs : List (Nat → Bool)) :
    d * numGap 40 d cs + sumCounts cs 40 ≤ cs.length * 40 :=
  markov_gap 40 d cs

/-- If the total covered count is below `length * k`, some
member catalogue covers fewer than `k` residues. -/
theorem exists_count_lt_of_sum_lt {cs : List (Nat → Bool)}
    {M k : Nat} (h : sumCounts cs M < cs.length * k) :
    ∃ p : Nat → Bool, p ∈ cs ∧ count p M < k := by
  rcases Classical.em (∃ p : Nat → Bool, p ∈ cs ∧ count p M < k)
    with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ p : Nat → Bool, p ∈ cs → k ≤ count p M := by
      intro p hp
      rcases Classical.em (k ≤ count p M) with hle | hle
      · exact hle
      · exact absurd ⟨p, hp, by omega⟩ hex
    have hge : ∀ cs' : List (Nat → Bool),
        (∀ p : Nat → Bool, p ∈ cs' → k ≤ count p M) →
        cs'.length * k ≤ sumCounts cs' M := by
      intro cs'
      induction cs' with
      | nil => intro _; simp [sumCounts]
      | cons a cs' ih =>
        intro h'
        show (a :: cs').length * k ≤ count a M + sumCounts cs' M
        simp only [List.length_cons]
        have h1 : (cs'.length + 1) * k = cs'.length * k + k := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 := ih (fun p hp => h' p (List.mem_cons_of_mem a hp))
        have h3 := h' a List.mem_cons_self
        omega
    have := hge cs hall
    omega

/-- A member covering fewer than `M` residues leaves a
concrete uncovered residue; such a member exists whenever
the total is below `length * M`. -/
theorem exists_gap_of_sum_lt {cs : List (Nat → Bool)} {M : Nat}
    (h : sumCounts cs M < cs.length * M) :
    ∃ p : Nat → Bool, p ∈ cs ∧ ∃ r : Nat, r < M ∧ p r = false := by
  rcases exists_count_lt_of_sum_lt h with ⟨p, hp, hlt⟩
  exact ⟨p, hp, exists_false_of_count_lt hlt⟩

/-- Total covered count below `M` means no catalogue in the
list is full below `M`. -/
theorem numGE_full_eq_zero_of_sum_lt {cs : List (Nat → Bool)}
    {M : Nat} (hM : 0 < M) (h : sumCounts cs M < M) :
    numGE M M cs = 0 := by
  have hmarkov := markov_ge M M cs
  rcases Classical.em (numGE M M cs = 0) with h0 | h0
  · exact h0
  · exfalso
    have h1 : 1 ≤ numGE M M cs := by omega
    have h2 : M * 1 ≤ M * numGE M M cs :=
      Nat.mul_le_mul_left M h1
    omega

/-- Total covered count equal to `length * M` means every
catalogue in the list is full below `M`. -/
theorem all_full_of_sum_eq {cs : List (Nat → Bool)} {M : Nat}
    (h : sumCounts cs M = cs.length * M) :
    ∀ p : Nat → Bool, p ∈ cs → ∀ r : Nat, r < M → p r = true := by
  intro p hp
  have hgap := markov_gap M 1 cs
  have hnum : numGap M 1 cs = 0 := by omega
  -- A short member would contribute to `numGap M 1`.
  have hcount : count p M = M := by
    rcases Classical.em (count p M = M) with heq | heq
    · exact heq
    · exfalso
      have hle := count_le p M
      have hshort : count p M + 1 ≤ M := by omega
      have hone : ∀ cs' : List (Nat → Bool), p ∈ cs' →
          1 ≤ numGap M 1 cs' := by
        intro cs'
        induction cs' with
        | nil => intro hmem; cases hmem
        | cons a cs' ih =>
          intro hmem
          show 1 ≤ (if count a M + 1 ≤ M then 1 else 0) +
            numGap M 1 cs'
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [if_pos hshort]; omega
          · have := ih hmem'
            split <;> omega
      have := hone cs hp
      omega
  exact all_of_count_eq hcount

/-- A nonempty list attaining the maximal total has a full
member catalogue. -/
theorem exists_full_of_sum_eq {cs : List (Nat → Bool)} {M : Nat}
    (hne : cs ≠ []) (h : sumCounts cs M = cs.length * M) :
    ∃ p : Nat → Bool, p ∈ cs ∧ ∀ r : Nat, r < M → p r = true := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons a cs =>
    exact ⟨a, List.mem_cons_self,
      all_full_of_sum_eq h a List.mem_cons_self⟩

/-- Guarded-40 maximal-total form. -/
theorem exists_full40_of_sum_eq {cs : List (Nat → Bool)}
    (hne : cs ≠ []) (h : sumCounts cs 40 = cs.length * 40) :
    ∃ p : Nat → Bool, p ∈ cs ∧ ∀ r : Nat, r < 40 → p r = true :=
  exists_full_of_sum_eq hne h

/-- Sharpness, and Markov manufactures no coverage: at
`M = 3` the list `[{0,1,2}, {0,1,2}, {}]` attains equality
in the Markov bound at `k = 3`, yet its third member is
empty, so not every member is full. -/
theorem markov_sharp_not_all_full :
    3 * numGE 3 3 [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] =
      sumCounts [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 ∧
    ¬ ∀ p : Nat → Bool,
      p ∈ [(fun r => decide (r < 3)), (fun r => decide (r < 3)),
        (fun _ => false)] →
      ∀ r : Nat, r < 3 → p r = true := by
  refine ⟨by decide, ?_⟩
  intro hall
  have h0 := hall (fun _ => false)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)) 0 (by decide)
  revert h0; decide

/-- Payment assembly: a full member catalogue, with its
covered classes paid, pays every parameter. -/
theorem q_of_markov_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M) (_hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv (hpaid (v % M) hr (hfull (v % M) hr) v rfl)

/-- Maximal-total assembly: a nonempty catalogue list whose
total covered count is `length * M`, one of whose members has
all classes paid, pays every parameter. -/
theorem q_of_sum_eq_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    (hM : 0 < M) (hne : cs ≠ [])
    (hsum : sumCounts cs M = cs.length * M)
    (hpaid : ∃ p : Nat → Bool, p ∈ cs ∧
      ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  rcases hpaid with ⟨p, hp, hpaid⟩
  exact q_of_markov_full_paid hinv hM hp
    (all_full_of_sum_eq hsum p hp) hpaid

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_markov_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M : Nat} {p : Nat → Bool}
    (hM : 0 < M) (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_markov_full_paid hinv hM hp hfull hpaid

/-- Guarded-40 form. -/
theorem q_guarded40_of_markov_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {p : Nat → Bool} (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < 40 → p r = true)
    (hpaid : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_markov_full_paid hinv (by decide) hp hfull hpaid

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_markov_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M) (hp : p ∈ cs)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hpaid : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_markov_full_paid hinv hM hp hfull hpaid

/-- Gap localization: below the maximal total some member
catalogue has a concrete uncovered residue, a class this
assembly does not pay from that member. -/
theorem exists_unpaid_gap_of_sum_lt {cs : List (Nat → Bool)}
    {M : Nat} (h : sumCounts cs M < cs.length * M) :
    ∃ p : Nat → Bool, p ∈ cs ∧ ∃ r : Nat, r < M ∧ p r = false :=
  exists_gap_of_sum_lt h

end MarkovBridge
