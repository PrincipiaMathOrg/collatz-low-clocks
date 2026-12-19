set_option maxRecDepth 10000
/- Walsh (parity-character) catalogue bridge for
shortcut-invariant predicates.

ComplementBridge (n-b86ad830de) treats residual
catalogues, MajorityBridge (n-25deb56f11) at-least-two
coverage, HammingBridge (n-8f407419c3) catalogue
distance, SecondMomentBridge (n-1f79b3e4e8)
multiplicity moments, and ClosureBridge
(n-5641326ea4) catalogue completion.  This file is
the parity-character interface: split a residue
catalogue into its even and odd parts and read the
signed catalogue `f(r) = +1` if covered, `-1` if not,
against the parity character `(-1)^r`.  Standalone,
no imports.

* `evenCount p M` / `oddCount p M` count covered
  even / odd residues below `M`; they add to the
  total count (`count_eq_even_add_odd`) and are
  bounded by the numbers of even / odd residues
  available, `(M+1)/2` and `M/2`
  (`evenCount_le`, `oddCount_le`).
* A short even (resp. odd) part leaves a concrete
  uncovered even (resp. odd) residue
  (`exists_even_uncovered_of_lt`,
  `exists_odd_uncovered_of_lt`, Guarded-40 forms:
  below 20 of either parity in the 40 classes).
  Conversely maximal even and odd parts are exactly
  fullness (`full_of_even_odd_eq`).
* The bias `evenCount - oddCount` satisfies
  `|bias| <= count` and count plus/minus bias is twice
  the even / odd part, so bias and count together
  determine both parts and neither can be read as
  coverage on its own.
* The Walsh coefficient `walsh p M`, the signed
  catalogue summed against `(-1)^r`, is
  `2 * bias - (M % 2)` (`walsh_eq`).  A full
  catalogue has coefficient `M % 2` (zero for the
  Guarded 40 classes), and complementing the
  catalogue negates the coefficient
  (`walsh_comp`).  A catalogue paired across
  `(2r, 2r+1)` has equal even and odd parts, zero
  bias, and zero coefficient at even length
  (`evenCount_eq_oddCount_of_paired`,
  `walsh_paired`); the converse fails in general --
  a zero coefficient is cancellation, not pairing
  and not coverage.
* Payment assembly `q_of_even_odd_full`: maximal
  even and odd parts with every covered residue
  paid pay every parameter, with Guarded
  (`82 + 576 * u`, including the 40-class form
  `evenCount = oddCount = 20`) and affine
  Unified-style row forms.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It
exhibits no concrete Guarded/Unified catalogue,
pays no residue class, does not prove Guarded 40/40
or Unified 40/40, discharges neither callback, and
does not prove Collatz. -/

namespace WalshBridge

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

/-- `count p M` is the number of residues `r < M` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => count p M + (if p M then 1 else 0)

/-- Catalogue inclusion, pointwise. -/
def LeCat (p q : Nat → Bool) : Prop :=
  ∀ r : Nat, p r = true → q r = true

/-- The even part of a catalogue. -/
def evenCat (p : Nat → Bool) (r : Nat) : Bool :=
  p r && (r % 2 == 0)

/-- The odd part of a catalogue. -/
def oddCat (p : Nat → Bool) (r : Nat) : Bool :=
  p r && !(r % 2 == 0)

/-- Complement catalogue. -/
def compCat (p : Nat → Bool) (r : Nat) : Bool := !p r

/-- Covered even residues below `M`. -/
def evenCount (p : Nat → Bool) (M : Nat) : Nat :=
  count (evenCat p) M

/-- Covered odd residues below `M`. -/
def oddCount (p : Nat → Bool) (M : Nat) : Nat :=
  count (oddCat p) M

/-- Parity bias of the covered residues below `M`. -/
def bias (p : Nat → Bool) (M : Nat) : Int :=
  (evenCount p M : Int) - (oddCount p M : Int)

/-- Walsh coefficient: the signed catalogue
(`+1` covered, `-1` uncovered) summed against the
parity character `(-1)^r` over `r < M`. -/
def walsh (p : Nat → Bool) : Nat → Int
  | 0 => 0
  | M + 1 => walsh p M +
      (if p M then (if M % 2 = 0 then 1 else -1)
       else (if M % 2 = 0 then -1 else 1))

/-- A catalogue paired across consecutive `(2r, 2r+1)`. -/
def Paired (p : Nat → Bool) : Prop :=
  ∀ r : Nat, p (2 * r) = p (2 * r + 1)

theorem count_mono {p q : Nat → Bool} (h : LeCat p q) (M : Nat) :
    count p M ≤ count q M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0)
        ≤ count q n + (if q n then 1 else 0)
    cases hp : p n with
    | true =>
      rw [h n hp]; simp; omega
    | false => simp; omega

theorem count_congr_below {p q : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = q r) :
    count p M = count q M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0)
        = count q n + (if q n then 1 else 0)
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]

/-- Even residues below `M` number `(M+1)/2`. -/
theorem evenTotal (M : Nat) :
    count (fun r => r % 2 == 0) M = (M + 1) / 2 := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count (fun r => r % 2 == 0) n
        + (if (n % 2 == 0) then 1 else 0) = (n + 1 + 1) / 2
    rw [ih]
    by_cases hn : n % 2 = 0 <;> simp [hn] <;> omega

/-- Odd residues below `M` number `M/2`. -/
theorem oddTotal (M : Nat) :
    count (fun r => !(r % 2 == 0)) M = M / 2 := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count (fun r => !(r % 2 == 0)) n
        + (if !(n % 2 == 0) then 1 else 0) = (n + 1) / 2
    rw [ih]
    by_cases hn : n % 2 = 0 <;> simp [hn] <;> omega

/-- The even part cannot exceed the even residues available. -/
theorem evenCount_le (p : Nat → Bool) (M : Nat) :
    evenCount p M ≤ (M + 1) / 2 := by
  have h := count_mono
    (p := evenCat p) (q := fun r => r % 2 == 0)
    (fun r hr => by
      have hr' : (p r && (r % 2 == 0)) = true := hr
      simp [Bool.and_eq_true] at hr'
      simp [hr'.2]) M
  rw [evenTotal] at h
  exact h

/-- The odd part cannot exceed the odd residues available. -/
theorem oddCount_le (p : Nat → Bool) (M : Nat) :
    oddCount p M ≤ M / 2 := by
  have h := count_mono
    (p := oddCat p) (q := fun r => !(r % 2 == 0))
    (fun r hr => by
      have hr' : (p r && !(r % 2 == 0)) = true := hr
      simp [Bool.and_eq_true] at hr'
      simp [hr'.2]) M
  rw [oddTotal] at h
  exact h

/-- Even and odd parts add to the total count. -/
theorem count_eq_even_add_odd (p : Nat → Bool) (M : Nat) :
    count p M = evenCount p M + oddCount p M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0)
        = (count (evenCat p) n + (if evenCat p n then 1 else 0))
          + (count (oddCat p) n + (if oddCat p n then 1 else 0))
    unfold evenCount oddCount at ih
    rw [ih]
    cases hp : p n <;> by_cases hn : n % 2 = 0 <;>
      simp [evenCat, oddCat, hp, hn] <;> omega

/-- A short even part leaves a concrete uncovered even residue. -/
theorem exists_even_uncovered_of_lt {p : Nat → Bool} {M : Nat}
    (h : evenCount p M < (M + 1) / 2) :
    ∃ r : Nat, r < M ∧ r % 2 = 0 ∧ p r = false := by
  by_cases hc : ∃ r : Nat, r < M ∧ r % 2 = 0 ∧ p r = false
  · exact hc
  · exfalso
    have heq : evenCount p M = (M + 1) / 2 := by
      have hcong : count (evenCat p) M
          = count (fun r => r % 2 == 0) M := by
        apply count_congr_below
        intro r hr
        by_cases hpar : r % 2 = 0
        · have hpr : p r = true := by
            cases hp : p r with
            | true => rfl
            | false => exact absurd ⟨r, hr, hpar, hp⟩ hc
          simp [evenCat, hpr, hpar]
        · simp [evenCat, hpar]
      rw [evenTotal] at hcong
      exact hcong
    omega

/-- A short odd part leaves a concrete uncovered odd residue. -/
theorem exists_odd_uncovered_of_lt {p : Nat → Bool} {M : Nat}
    (h : oddCount p M < M / 2) :
    ∃ r : Nat, r < M ∧ r % 2 = 1 ∧ p r = false := by
  by_cases hc : ∃ r : Nat, r < M ∧ r % 2 = 1 ∧ p r = false
  · exact hc
  · exfalso
    have heq : oddCount p M = M / 2 := by
      have hcong : count (oddCat p) M
          = count (fun r => !(r % 2 == 0)) M := by
        apply count_congr_below
        intro r hr
        by_cases hpar : r % 2 = 0
        · simp [oddCat, hpar]
        · have hodd : r % 2 = 1 := by omega
          have hpr : p r = true := by
            cases hp : p r with
            | true => rfl
            | false => exact absurd ⟨r, hr, hodd, hp⟩ hc
          simp [oddCat, hpr]
      rw [oddTotal] at hcong
      exact hcong
    omega

/-- Guarded-40 forced even gap: fewer than 20 covered even
classes leave an uncovered even class. -/
theorem exists_even_uncovered_guarded40_of_lt {p : Nat → Bool}
    (h : evenCount p 40 < 20) :
    ∃ r : Nat, r < 40 ∧ r % 2 = 0 ∧ p r = false :=
  exists_even_uncovered_of_lt h

/-- Guarded-40 forced odd gap. -/
theorem exists_odd_uncovered_guarded40_of_lt {p : Nat → Bool}
    (h : oddCount p 40 < 20) :
    ∃ r : Nat, r < 40 ∧ r % 2 = 1 ∧ p r = false :=
  exists_odd_uncovered_of_lt h

theorem count_true (M : Nat) : count (fun _ => true) M = M := by
  induction M with
  | zero => rfl
  | succ m ih =>
    show count (fun _ => true) m + 1 = m + 1
    omega

theorem count_lt_of_false {p : Nat → Bool} :
    ∀ {M r : Nat}, r < M → p r = false → count p M < M := by
  intro M
  induction M with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr hfalse
    show count p n + (if p n then 1 else 0) < n + 1
    by_cases hr' : r = n
    · subst hr'
      rw [hfalse]; simp
      have h1 : count p r ≤ r := by
        have h2 : count p r ≤ count (fun _ => true) r :=
          count_mono (fun s _ => rfl) r
        rw [count_true] at h2
        exact h2
      omega
    · have ih' := ih (r := r) (by omega) hfalse
      cases hcn : p n <;> simp <;> omega

/-- Maximal even and odd parts are exactly fullness. -/
theorem full_of_even_odd_eq {p : Nat → Bool} {M : Nat}
    (he : evenCount p M = (M + 1) / 2)
    (ho : oddCount p M = M / 2) :
    ∀ r : Nat, r < M → p r = true := by
  intro r hr
  cases hp : p r with
  | true => rfl
  | false =>
    have hlt := count_lt_of_false hr hp
    rw [count_eq_even_add_odd, he, ho] at hlt
    omega

/-- Bias is bounded by the count: cancellation cannot
exceed coverage. -/
theorem bias_abs_le_count (p : Nat → Bool) (M : Nat) :
    (bias p M).natAbs ≤ count p M := by
  have h := count_eq_even_add_odd p M
  unfold bias
  omega

/-- Count plus bias is twice the even part. -/
theorem count_add_bias (p : Nat → Bool) (M : Nat) :
    (count p M : Int) + bias p M = 2 * (evenCount p M : Int) := by
  have h := count_eq_even_add_odd p M
  unfold bias
  omega

/-- Count minus bias is twice the odd part. -/
theorem count_sub_bias (p : Nat → Bool) (M : Nat) :
    (count p M : Int) - bias p M = 2 * (oddCount p M : Int) := by
  have h := count_eq_even_add_odd p M
  unfold bias
  omega

/-- The Walsh coefficient in terms of the bias. -/
theorem walsh_eq (p : Nat → Bool) (M : Nat) :
    walsh p M = 2 * bias p M - (M % 2 : Int) := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show walsh p n + (if p n then (if n % 2 = 0 then 1 else -1)
        else (if n % 2 = 0 then -1 else 1))
      = 2 * bias p (n + 1) - ((n + 1) % 2 : Int)
    rw [ih]
    unfold bias evenCount oddCount
    show 2 * ((count (evenCat p) n : Int) - (count (oddCat p) n : Int))
        - (n % 2 : Int)
        + (if p n then (if n % 2 = 0 then 1 else -1)
           else (if n % 2 = 0 then -1 else 1))
      = 2 * ((count (evenCat p) (n + 1) : Int)
          - (count (oddCat p) (n + 1) : Int)) - ((n + 1) % 2 : Int)
    show 2 * ((count (evenCat p) n : Int) - (count (oddCat p) n : Int))
        - (n % 2 : Int)
        + (if p n then (if n % 2 = 0 then 1 else -1)
           else (if n % 2 = 0 then -1 else 1))
      = 2 * (((count (evenCat p) n
            + (if evenCat p n then 1 else 0) : Nat) : Int)
          - ((count (oddCat p) n
            + (if oddCat p n then 1 else 0) : Nat) : Int))
        - ((n + 1) % 2 : Int)
    cases hp : p n <;> by_cases hn : n % 2 = 0 <;>
      simp [evenCat, oddCat, hp, hn] <;> omega

/-- A full catalogue has Walsh coefficient `M % 2`
(zero at even length, in particular for Guarded 40). -/
theorem walsh_of_full {p : Nat → Bool} {M : Nat}
    (hfull : ∀ r : Nat, r < M → p r = true) :
    walsh p M = (M % 2 : Int) := by
  have he : evenCount p M = (M + 1) / 2 := by
    have hcong : count (evenCat p) M
        = count (fun r => r % 2 == 0) M := by
      apply count_congr_below
      intro r hr
      by_cases hpar : r % 2 = 0 <;> simp [evenCat, hfull r hr, hpar]
    rw [evenTotal] at hcong
    exact hcong
  have ho : oddCount p M = M / 2 := by
    have hcong : count (oddCat p) M
        = count (fun r => !(r % 2 == 0)) M := by
      apply count_congr_below
      intro r hr
      by_cases hpar : r % 2 = 0 <;> simp [oddCat, hfull r hr, hpar]
    rw [oddTotal] at hcong
    exact hcong
  rw [walsh_eq]
  unfold bias
  rw [he, ho]
  omega

/-- Complementing negates the Walsh coefficient. -/
theorem walsh_comp (p : Nat → Bool) (M : Nat) :
    walsh (compCat p) M = - walsh p M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show walsh (compCat p) n
        + (if compCat p n then (if n % 2 = 0 then 1 else -1)
           else (if n % 2 = 0 then -1 else 1))
      = - (walsh p n
        + (if p n then (if n % 2 = 0 then 1 else -1)
           else (if n % 2 = 0 then -1 else 1)))
    rw [ih]
    cases hp : p n <;> by_cases hn : n % 2 = 0 <;>
      simp [compCat, hp, hn] <;> omega

/-- Complement even part is the even residues not covered. -/
theorem evenCount_comp (p : Nat → Bool) (M : Nat) :
    evenCount (compCat p) M = (M + 1) / 2 - evenCount p M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    have hle : count (evenCat p) n ≤ (n + 1) / 2 := evenCount_le p n
    show count (evenCat (compCat p)) (n + 1)
        = (n + 1 + 1) / 2 - count (evenCat p) (n + 1)
    show count (evenCat (compCat p)) n
          + (if evenCat (compCat p) n then 1 else 0)
        = (n + 1 + 1) / 2
          - (count (evenCat p) n + (if evenCat p n then 1 else 0))
    have ih' : count (evenCat (compCat p)) n
        = (n + 1) / 2 - count (evenCat p) n := ih
    rw [ih']
    cases hp : p n <;> by_cases hn : n % 2 = 0 <;>
      simp [evenCat, compCat, hp, hn] <;> omega

/-- Complement odd part is the odd residues not covered. -/
theorem oddCount_comp (p : Nat → Bool) (M : Nat) :
    oddCount (compCat p) M = M / 2 - oddCount p M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    have hle : count (oddCat p) n ≤ n / 2 := oddCount_le p n
    show count (oddCat (compCat p)) (n + 1)
        = (n + 1) / 2 - count (oddCat p) (n + 1)
    show count (oddCat (compCat p)) n
          + (if oddCat (compCat p) n then 1 else 0)
        = (n + 1) / 2
          - (count (oddCat p) n + (if oddCat p n then 1 else 0))
    have ih' : count (oddCat (compCat p)) n
        = n / 2 - count (oddCat p) n := ih
    rw [ih']
    cases hp : p n <;> by_cases hn : n % 2 = 0 <;>
      simp [oddCat, compCat, hp, hn] <;> omega

/-- Complement bias: the available parity imbalance
minus the covered bias. -/
theorem bias_comp (p : Nat → Bool) (M : Nat) :
    bias (compCat p) M = (M % 2 : Int) - bias p M := by
  have he := evenCount_le p M
  have ho := oddCount_le p M
  unfold bias
  rw [evenCount_comp, oddCount_comp]
  omega

theorem count_add_two (q : Nat → Bool) (n : Nat) :
    count q (n + 2)
      = count q n + (if q n then 1 else 0)
        + (if q (n + 1) then 1 else 0) := rfl

/-- A paired catalogue has equal even and odd parts at
even length. -/
theorem evenCount_eq_oddCount_of_paired {p : Nat → Bool}
    (hp : Paired p) (m : Nat) :
    evenCount p (2 * m) = oddCount p (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2]
    unfold evenCount oddCount
    rw [count_add_two, count_add_two]
    have ih' : count (evenCat p) (2 * m)
        = count (oddCat p) (2 * m) := ih
    rw [ih']
    have hpar1 : (2 * m) % 2 = 0 := by omega
    have hpar2 : (2 * m + 1) % 2 = 1 := by omega
    have hpair : p (2 * m + 1) = p (2 * m) := (hp m).symm
    cases hpm : p (2 * m) <;>
      simp [evenCat, oddCat, hpar1, hpar2, hpm, hpair]

/-- A paired catalogue has zero bias at even length. -/
theorem bias_paired {p : Nat → Bool} (hp : Paired p) (m : Nat) :
    bias p (2 * m) = 0 := by
  unfold bias
  rw [evenCount_eq_oddCount_of_paired hp m]
  omega

/-- A paired catalogue has zero Walsh coefficient at
even length: pairing is cancellation, not coverage. -/
theorem walsh_paired {p : Nat → Bool} (hp : Paired p) (m : Nat) :
    walsh p (2 * m) = 0 := by
  rw [walsh_eq, bias_paired hp m]
  omega

/-- A paired catalogue count at even length is twice
its even part, hence even. -/
theorem count_paired {p : Nat → Bool} (hp : Paired p) (m : Nat) :
    count p (2 * m) = 2 * evenCount p (2 * m) := by
  rw [count_eq_even_add_odd, evenCount_eq_oddCount_of_paired hp m]
  omega

/-- Payment assembly: maximal even and odd parts whose
covered residues are paid pay every parameter. -/
theorem q_of_even_odd_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (he : evenCount p M = (M + 1) / 2)
    (ho : oddCount p M = M / 2)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv
    (hp (u % M) hr (full_of_even_odd_eq he ho (u % M) hr) u rfl)

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_even_odd_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (he : evenCount p M = (M + 1) / 2)
    (ho : oddCount p M = M / 2)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_even_odd_full hinv hM he ho hp

/-- Guarded-40 form: 20 even and 20 odd classes paid. -/
theorem q_guarded40_of_even_odd {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool}
    (he : evenCount p 40 = 20)
    (ho : oddCount p 40 = 20)
    (hp : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_even_odd_full hinv (by decide) he ho hp

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_even_odd_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (he : evenCount p M = (M + 1) / 2)
    (ho : oddCount p M = M / 2)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_even_odd_full hinv hM he ho hp

/-- Gap localization: if some parameter is not paid, its
residue class is not paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % M, Nat.mod_lt u hM, fun hcp => hu (hcp u rfl)⟩

end WalshBridge
