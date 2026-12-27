set_option maxRecDepth 10000
/- Chebyshev catalogue bridge for shortcut-invariant predicates.

MarkovBridge (n-d287b68df4) bounds how many catalogues in a
list can be large or short from the total covered count, and
SecondMomentBridge (n-1f79b3e4e8) works with multiplicity
moments over residues.  This file is the deviation analogue
over the catalogue list itself: for a target count `A`, the
total squared deviation `sumDevSq cs M A` of the covered
counts from `A` bounds how many catalogues can be far from
`A`.  No probability is involved; it is exact double counting
over the list, in natural numbers throughout.

* `chebyshev`: `t * numDevGe M A t cs <= sumDevSq cs M A` --
  at most `sumDevSq / t` catalogues have squared deviation at
  least `t` from the target `A`.
* `numDevGe_eq_zero_of_sumDevSq_lt`: total squared deviation
  below `t` (positive) means no catalogue is `t`-far.
* `exists_close_of_sumDevSq_lt`: total squared deviation
  below `length * t` forces a member with squared deviation
  below `t` from `A`.
* Full-member criterion at target `A = M`, `t = 1`: a member
  count is at most `M`, so squared deviation below `1` means
  the count is exactly `M`, i.e. the catalogue is full.
  Hence `exists_full_of_sumDevSq_lt`: total squared deviation
  from `M` below the list length forces a full member, and
  `sumDevSq_full_eq_zero` is the converse for all-full lists.
* Chebyshev manufactures no coverage: at `M = 3` the list
  `[{0,1,2}, {0,1,2}, {}]` attains equality at `A = 3`,
  `t = 9` (`9 * 1 = 9 = sumDevSq`) while its third member is
  empty (`chebyshev_sharp_not_all_full`).

Payment assembly `q_of_chebyshev_full_paid`: a catalogue
list whose total squared deviation from `M` is below its
length, every member of which has all covered classes
paid, pays every parameter via its forced full member, with Guarded (`82 + 576 * u`, including
the 40-class form) and affine Unified-style row forms.
Exhibiting a concrete catalogue list meeting the deviation
bound with its class payments remains the work; a Chebyshev
bound alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/


namespace ChebyshevBridge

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

/-- Squared distance between two naturals, written with
truncated subtraction so exactly one term is nonzero. -/
def sqDist (a b : Nat) : Nat := (a - b) * (a - b) + (b - a) * (b - a)

theorem sqDist_self (a : Nat) : sqDist a a = 0 := by
  simp [sqDist]

theorem sqDist_eq_zero_iff {a b : Nat} : sqDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold sqDist at h
    rcases Nat.le_total a b with hab | hab
    · have h1 : b - a = 0 ∨ b - a ≠ 0 := Classical.em _
      rcases h1 with h1 | h1
      · omega
      · exfalso
        have h2 : 0 < (b - a) * (b - a) :=
          Nat.mul_pos (by omega) (by omega)
        omega
    · have h1 : a - b = 0 ∨ a - b ≠ 0 := Classical.em _
      rcases h1 with h1 | h1
      · omega
      · exfalso
        have h2 : 0 < (a - b) * (a - b) :=
          Nat.mul_pos (by omega) (by omega)
        omega
  · intro h; rw [h]; exact sqDist_self b

/-- A count at most `M` with squared deviation below `1` from
`M` equals `M`. -/
theorem eq_of_le_of_sqDist_lt_one {c M : Nat} (hle : c ≤ M)
    (h : sqDist c M < 1) : c = M := by
  have h0 : sqDist c M = 0 := by omega
  exact sqDist_eq_zero_iff.mp h0

/-- Total squared deviation of the covered counts in `cs`
below `M` from the target count `A`. -/
def sumDevSq : List (Nat → Bool) → Nat → Nat → Nat
  | [], _, _ => 0
  | q :: cs, M, A => sqDist (count q M) A + sumDevSq cs M A

/-- `numDevGe M A t cs` is the number of catalogues in `cs`
whose covered count below `M` has squared deviation at
least `t` from `A`. -/
def numDevGe (M A t : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | q :: cs =>
    (if t ≤ sqDist (count q M) A then 1 else 0) + numDevGe M A t cs

/-- Chebyshev bound: `t` times the number of catalogues with
squared deviation at least `t` from `A` is at most the total
squared deviation from `A`. -/
theorem chebyshev (M A t : Nat) :
    ∀ cs : List (Nat → Bool),
      t * numDevGe M A t cs ≤ sumDevSq cs M A := by
  intro cs
  induction cs with
  | nil => simp [numDevGe, sumDevSq]
  | cons a cs ih =>
    show t * ((if t ≤ sqDist (count a M) A then 1 else 0) +
        numDevGe M A t cs) ≤
      sqDist (count a M) A + sumDevSq cs M A
    by_cases h1 : t ≤ sqDist (count a M) A <;> simp [h1]
    · have h2 : t * (1 + numDevGe M A t cs) =
          t + t * numDevGe M A t cs := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · have h2 : t * (0 + numDevGe M A t cs) =
          t * numDevGe M A t cs := by simp
      omega

/-- Guarded-40 Chebyshev bound. -/
theorem chebyshev40 (A t : Nat) (cs : List (Nat → Bool)) :
    t * numDevGe 40 A t cs ≤ sumDevSq cs 40 A :=
  chebyshev 40 A t cs

/-- Total squared deviation below a positive `t` means no
catalogue in the list is `t`-far from `A`. -/
theorem numDevGe_eq_zero_of_sumDevSq_lt {cs : List (Nat → Bool)}
    {M A t : Nat} (ht : 0 < t) (h : sumDevSq cs M A < t) :
    numDevGe M A t cs = 0 := by
  have hcheb := chebyshev M A t cs
  rcases Classical.em (numDevGe M A t cs = 0) with h0 | h0
  · exact h0
  · exfalso
    have h1 : 1 ≤ numDevGe M A t cs := by omega
    have h2 : t * 1 ≤ t * numDevGe M A t cs :=
      Nat.mul_le_mul_left t h1
    omega

/-- If the total squared deviation from `A` is below
`length * t`, some member catalogue has squared deviation
below `t` from `A`. -/
theorem exists_close_of_sumDevSq_lt {cs : List (Nat → Bool)}
    {M A t : Nat} (h : sumDevSq cs M A < cs.length * t) :
    ∃ p : Nat → Bool, p ∈ cs ∧ sqDist (count p M) A < t := by
  rcases Classical.em
      (∃ p : Nat → Bool, p ∈ cs ∧ sqDist (count p M) A < t)
    with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ p : Nat → Bool, p ∈ cs →
        t ≤ sqDist (count p M) A := by
      intro p hp
      rcases Classical.em (t ≤ sqDist (count p M) A) with hle | hle
      · exact hle
      · exact absurd ⟨p, hp, by omega⟩ hex
    have hge : ∀ cs' : List (Nat → Bool),
        (∀ p : Nat → Bool, p ∈ cs' → t ≤ sqDist (count p M) A) →
        cs'.length * t ≤ sumDevSq cs' M A := by
      intro cs'
      induction cs' with
      | nil => intro _; simp [sumDevSq]
      | cons a cs' ih =>
        intro h'
        show (a :: cs').length * t ≤
          sqDist (count a M) A + sumDevSq cs' M A
        simp only [List.length_cons]
        have h1 : (cs'.length + 1) * t = cs'.length * t + t := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 := ih (fun p hp => h' p (List.mem_cons_of_mem a hp))
        have h3 := h' a List.mem_cons_self
        omega
    have := hge cs hall
    omega

/-- Full-member criterion: total squared deviation from `M`
below the list length forces a full member catalogue. -/
theorem exists_full_of_sumDevSq_lt {cs : List (Nat → Bool)}
    {M : Nat} (h : sumDevSq cs M M < cs.length) :
    ∃ p : Nat → Bool, p ∈ cs ∧ ∀ r : Nat, r < M → p r = true := by
  have h' : sumDevSq cs M M < cs.length * 1 := by
    rw [Nat.mul_one]; exact h
  rcases exists_close_of_sumDevSq_lt h' with ⟨p, hp, hclose⟩
  have hcount : count p M = M :=
    eq_of_le_of_sqDist_lt_one (count_le p M) hclose
  exact ⟨p, hp, all_of_count_eq hcount⟩

/-- Guarded-40 full-member criterion. -/
theorem exists_full40_of_sumDevSq_lt {cs : List (Nat → Bool)}
    (h : sumDevSq cs 40 40 < cs.length) :
    ∃ p : Nat → Bool, p ∈ cs ∧ ∀ r : Nat, r < 40 → p r = true :=
  exists_full_of_sumDevSq_lt h

/-- Converse: an all-full list has total squared deviation
zero from `M`. -/
theorem sumDevSq_full_eq_zero {M : Nat} :
    ∀ cs : List (Nat → Bool),
      (∀ p : Nat → Bool, p ∈ cs → ∀ r : Nat, r < M → p r = true) →
      sumDevSq cs M M = 0 := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons a cs ih =>
    intro h
    show sqDist (count a M) M + sumDevSq cs M M = 0
    have hcount : count a M = M :=
      count_eq_of_all (h a List.mem_cons_self)
    rw [hcount, sqDist_self,
      ih (fun p hp => h p (List.mem_cons_of_mem a hp))]

/-- A member that is `1`-far from `M` leaves a concrete
uncovered residue. -/
theorem exists_gap_of_far_member {cs : List (Nat → Bool)}
    {M : Nat} {p : Nat → Bool} (hp : p ∈ cs)
    (hfar : 1 ≤ sqDist (count p M) M) :
    ∃ q : Nat → Bool, q ∈ cs ∧ ∃ r : Nat, r < M ∧ q r = false := by
  have hlt : count p M < M := by
    rcases Classical.em (count p M < M) with hlt | hlt
    · exact hlt
    · exfalso
      have hle := count_le p M
      have heq : count p M = M := by omega
      rw [heq, sqDist_self] at hfar
      omega
  exact ⟨p, hp, exists_false_of_count_lt hlt⟩

/-- Sharpness, and Chebyshev manufactures no coverage: at
`M = 3` the list `[{0,1,2}, {0,1,2}, {}]` attains equality
in the Chebyshev bound at `A = 3`, `t = 9`, yet its third
member is empty, so not every member is full. -/
theorem chebyshev_sharp_not_all_full :
    9 * numDevGe 3 3 9 [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] =
      sumDevSq [(fun r => decide (r < 3)),
        (fun r => decide (r < 3)), (fun _ => false)] 3 3 ∧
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

/-- Payment assembly: a catalogue list whose total squared
deviation from `M` is below its length has a full member;
if every member's covered classes are paid, that full member
pays every parameter. -/
theorem q_of_chebyshev_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    (hM : 0 < M) (hdev : sumDevSq cs M M < cs.length)
    (hpaid : ∀ p : Nat → Bool, p ∈ cs →
      ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  rcases exists_full_of_sumDevSq_lt hdev with ⟨p, hp, hfull⟩
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv
    (hpaid p hp (v % M) hr (hfull (v % M) hr) v rfl)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_chebyshev_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M : Nat}
    (hM : 0 < M) (hdev : sumDevSq cs M M < cs.length)
    (hpaid : ∀ p : Nat → Bool, p ∈ cs →
      ∀ r : Nat, r < M → p r = true →
        ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_chebyshev_full_paid hinv hM hdev hpaid

/-- Guarded-40 form. -/
theorem q_guarded40_of_chebyshev_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)}
    (hdev : sumDevSq cs 40 40 < cs.length)
    (hpaid : ∀ p : Nat → Bool, p ∈ cs →
      ∀ r : Nat, r < 40 → p r = true →
        ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_chebyshev_full_paid hinv (by decide) hdev hpaid

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_chebyshev_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M : Nat}
    (hM : 0 < M) (hdev : sumDevSq cs M M < cs.length)
    (hpaid : ∀ p : Nat → Bool, p ∈ cs →
      ∀ r : Nat, r < M → p r = true →
        ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_chebyshev_full_paid hinv hM hdev hpaid

/-- Gap localization: if some member is `1`-far from `M`
(equivalently short), it has a concrete uncovered residue, a
class this assembly does not pay from that member.  Such a
member exists whenever `numDevGe M M 1 cs` is positive. -/
theorem exists_unpaid_gap_of_numDevGe_pos {cs : List (Nat → Bool)}
    {M : Nat} (h : 0 < numDevGe M M 1 cs) :
    ∃ q : Nat → Bool, q ∈ cs ∧ ∃ r : Nat, r < M ∧ q r = false := by
  have hex : ∀ cs' : List (Nat → Bool),
      0 < numDevGe M M 1 cs' →
      ∃ p : Nat → Bool, p ∈ cs' ∧ 1 ≤ sqDist (count p M) M := by
    intro cs'
    induction cs' with
    | nil => intro h'; simp [numDevGe] at h'
    | cons a cs' ih =>
      intro h'
      show ∃ p : Nat → Bool, p ∈ a :: cs' ∧
        1 ≤ sqDist (count p M) M
      by_cases hfar : 1 ≤ sqDist (count a M) M
      · exact ⟨a, List.mem_cons_self, hfar⟩
      · have htail : 0 < numDevGe M M 1 cs' := by
          have h'2 : 0 < (if 1 ≤ sqDist (count a M) M then 1 else 0) +
            numDevGe M M 1 cs' := h'
          rw [if_neg hfar] at h'2
          omega
        rcases ih htail with ⟨p, hp, hpfar⟩
        exact ⟨p, List.mem_cons_of_mem a hp, hpfar⟩
  rcases hex cs h with ⟨p, hp, hfar⟩
  exact exists_gap_of_far_member hp hfar

end ChebyshevBridge
