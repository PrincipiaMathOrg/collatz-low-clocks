set_option maxRecDepth 10000
/- Compression (shifting) catalogue bridge for
shortcut-invariant predicates.

InjectionBridge (n-1f7705ece7) relabels a catalogue by an
injective map, SymmetryBridge counts symmetric catalogues,
and GreedyBridge (n-314d5e0df8) packs catalogues greedily.
This file is the shifting interface: for distinct classes
`i, j`, the compression `compress q i j` moves coverage of
`j` left to `i` whenever `i` is not already covered, and
changes nothing else.  Standalone, no imports.

* `count_compress_eq`: compression preserves the covered
  count exactly below any `M` containing both `i` and `j`.
  Shifting manufactures no coverage and destroys none; in
  particular fullness below `M` is preserved both ways
  (`compress_full_iff`), and a short catalogue stays short
  with a concrete uncovered class.
* The output is left-compressed at `(i, j)`
  (`compress_left`: covered `j` forces covered `i`),
  compression is idempotent, and it fixes exactly the
  catalogues that are already left-compressed at `(i, j)`
  (`compress_eq_self_iff`).
* Monotonicity against a left-compressed catalogue `s`
  (covered `j` forces covered `i` in `s`): shifting `q`
  left does not decrease the intersection count with `s`
  (`count_inter_compress_ge`) and does not increase the
  union count (`count_union_compress_le`).  The hypothesis
  on `s` is essential: `q = {1}`, `s = {1}`, `i = 0`,
  `j = 1` has intersection count `1` before shifting and
  `0` after (`inter_drop_without_left`).  Alignment of
  coverage on the left is what shifting buys; coverage
  itself is unchanged.
* Payment assembly `q_of_compress_full`: if the compressed
  catalogue is full below `M` then the original is full
  too, so paid original classes pay every parameter, with
  Guarded (`82 + 576 * u`, including the 40-class form)
  and affine Unified-style row forms, plus gap
  localization.  Exhibiting a concrete catalogue, proving
  it full, and paying its classes remains the work;
  compression alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does not
prove Collatz. -/


namespace CompressionBridge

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

/-- Compression of catalogue `q` at the pair `(i, j)`:
coverage of `j` moves to `i` unless `i` is already covered. -/
def compress (q : Nat → Bool) (i j r : Nat) : Bool :=
  if r = i then q i || q j
  else if r = j then q i && q j
  else q r

/-- Intersection of two catalogues. -/
def andCat (p q : Nat → Bool) (r : Nat) : Bool := p r && q r

/-- Union of two catalogues. -/
def orCat (p q : Nat → Bool) (r : Nat) : Bool := p r || q r

/-- Update a catalogue at one class. -/
def upd (p : Nat → Bool) (i : Nat) (b : Bool) (r : Nat) : Bool :=
  if r = i then b else p r

theorem count_le (p : Nat → Bool) (M : Nat) : count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0) ≤ n + 1
    split <;> omega

theorem count_eq_of_agree_below {p q : Nat → Bool} :
    ∀ {M : Nat}, (∀ r : Nat, r < M → p r = q r) →
      count p M = count q M := by
  intro M
  induction M with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show count p n + (if p n then 1 else 0) =
      count q n + (if q n then 1 else 0)
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]

/-- Updating one class changes the count by exactly the
indicator difference, stated without subtraction. -/
theorem count_upd_add {p : Nat → Bool} {i M : Nat} (b : Bool)
    (hi : i < M) :
    count (upd p i b) M + (if p i then 1 else 0) =
      count p M + (if b then 1 else 0) := by
  induction M with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = i
    · subst hn
      show count (upd p n b) n + (if upd p n b n then 1 else 0) +
          (if p n then 1 else 0) =
        count p n + (if p n then 1 else 0) + (if b then 1 else 0)
      have hagree : count (upd p n b) n = count p n :=
        count_eq_of_agree_below
          (fun r hr => by unfold upd; rw [if_neg (by omega)])
      have hupd : upd p n b n = b := by unfold upd; rw [if_pos rfl]
      rw [hagree, hupd]
      cases hp : p n <;> cases hb : b <;> simp
    · have hi' : i < n := by omega
      show count (upd p i b) n + (if upd p i b n then 1 else 0) +
          (if p i then 1 else 0) =
        count p n + (if p n then 1 else 0) + (if b then 1 else 0)
      have hupd : upd p i b n = p n := by
        unfold upd; rw [if_neg hn]
      rw [hupd]
      have := ih hi'
      omega

theorem compress_apply_other {q : Nat → Bool} {i j r : Nat}
    (hi : r ≠ i) (hj : r ≠ j) : compress q i j r = q r := by
  unfold compress; rw [if_neg hi, if_neg hj]

theorem compress_i (q : Nat → Bool) (i j : Nat) :
    compress q i j i = (q i || q j) := by
  unfold compress; rw [if_pos rfl]

theorem compress_j {q : Nat → Bool} {i j : Nat} (h : i ≠ j) :
    compress q i j j = (q i && q j) := by
  unfold compress; rw [if_neg (fun he => h he.symm), if_pos rfl]

/-- The compressed catalogue is left-compressed at `(i, j)`. -/
theorem compress_left {q : Nat → Bool} {i j : Nat} (h : i ≠ j)
    (hj : compress q i j j = true) :
    compress q i j i = true := by
  rw [compress_j h] at hj
  rw [compress_i]
  cases hqi : q i <;> cases hqj : q j <;> simp_all

/-- Compression is idempotent at the same pair. -/
theorem compress_idempotent {q : Nat → Bool} {i j : Nat}
    (h : i ≠ j) (r : Nat) :
    compress (compress q i j) i j r = compress q i j r := by
  by_cases hri : r = i
  · rw [hri]
    rw [compress_i, compress_i, compress_j h]
    cases hqi : q i <;> cases hqj : q j <;> rfl
  · by_cases hrj : r = j
    · rw [hrj]
      rw [compress_j h, compress_i, compress_j h]
      cases hqi : q i <;> cases hqj : q j <;> rfl
    · rw [compress_apply_other hri hrj]

/-- Compression fixes exactly the left-compressed catalogues. -/
theorem compress_eq_self_iff {q : Nat → Bool} {i j : Nat}
    (h : i ≠ j) :
    (∀ r : Nat, compress q i j r = q r) ↔
      (q j = true → q i = true) := by
  constructor
  · intro heq hj
    have := heq j
    rw [compress_j h, hj] at this
    cases hqi : q i with
    | true => rfl
    | false => rw [hqi] at this; simp at this
  · intro hleft r
    by_cases hri : r = i
    · rw [hri]
      rw [compress_i]
      cases hqi : q i with
      | true => rfl
      | false =>
        cases hqj : q j with
        | false => rfl
        | true => exact absurd (hleft hqj) (by rw [hqi]; simp)
    · by_cases hrj : r = j
      · rw [hrj]
        rw [compress_j h]
        cases hqj : q j with
        | false => cases q i <;> rfl
        | true => rw [hleft hqj]; rfl
      · exact compress_apply_other hri hrj

/-- Compression as two one-class updates. -/
theorem compress_eq_upd_upd {q : Nat → Bool} {i j : Nat}
    (h : i ≠ j) (r : Nat) :
    compress q i j r =
      upd (upd q i (q i || q j)) j (q i && q j) r := by
  by_cases hri : r = i
  · rw [hri]
    rw [compress_i]
    unfold upd
    rw [if_neg h, if_pos rfl]
  · by_cases hrj : r = j
    · rw [hrj]
      rw [compress_j h]
      unfold upd
      rw [if_pos rfl]
    · rw [compress_apply_other hri hrj]
      unfold upd
      rw [if_neg hrj, if_neg hri]

/-- Compression preserves the covered count exactly. -/
theorem count_compress_eq {q : Nat → Bool} {i j M : Nat}
    (h : i ≠ j) (hi : i < M) (hj : j < M) :
    count (compress q i j) M = count q M := by
  have hcount : count (compress q i j) M =
      count (upd (upd q i (q i || q j)) j (q i && q j)) M :=
    count_eq_of_agree_below
      (fun r _ => compress_eq_upd_upd h r)
  rw [hcount]
  have h1 := count_upd_add (p := upd q i (q i || q j))
    (q i && q j) hj
  have h2 := count_upd_add (p := q) (q i || q j) hi
  have hupd : upd q i (q i || q j) j = q j := by
    unfold upd; rw [if_neg (fun he => h he.symm)]
  rw [hupd] at h1
  cases hqi : q i <;> cases hqj : q j <;> simp_all <;> omega

/-- Guarded-40 count preservation. -/
theorem count_compress_guarded40 {q : Nat → Bool} {i j : Nat}
    (h : i ≠ j) (hi : i < 40) (hj : j < 40) :
    count (compress q i j) 40 = count q 40 :=
  count_compress_eq h hi hj

theorem count_eq_M_iff {p : Nat → Bool} :
    ∀ {M : Nat}, count p M = M ↔
      ∀ r : Nat, r < M → p r = true := by
  intro M
  induction M with
  | zero =>
    constructor
    · intro _ r hr; omega
    · intro _; rfl
  | succ n ih =>
    constructor
    · intro hcount r hr
      have hle := count_le p n
      have hsum : count p n + (if p n then 1 else 0) = n + 1 := hcount
      have hpn : p n = true := by
        cases hpn : p n with
        | true => rfl
        | false => rw [hpn] at hsum; simp at hsum; omega
      have hcn : count p n = n := by rw [hpn] at hsum; simp at hsum; omega
      by_cases hrn : r = n
      · subst hrn; exact hpn
      · exact (ih.mp hcn) r (by omega)
    · intro hfull
      show count p n + (if p n then 1 else 0) = n + 1
      rw [ih.mpr (fun r hr => hfull r (by omega)),
        hfull n (by omega)]
      simp

/-- Fullness is preserved both ways by compression. -/
theorem compress_full_iff {q : Nat → Bool} {i j M : Nat}
    (h : i ≠ j) (hi : i < M) (hj : j < M) :
    (∀ r : Nat, r < M → compress q i j r = true) ↔
      ∀ r : Nat, r < M → q r = true := by
  rw [← count_eq_M_iff, ← count_eq_M_iff, count_compress_eq h hi hj]

/-- A short catalogue leaves a concrete uncovered class,
before and after compression. -/
theorem exists_uncovered_of_count_lt {q : Nat → Bool} {M : Nat}
    (h : count q M < M) :
    ∃ r : Nat, r < M ∧ q r = false := by
  rcases Classical.em (∃ r : Nat, r < M ∧ q r = false) with hc | hc
  · exact hc
  · exfalso
    have hfull : ∀ r : Nat, r < M → q r = true := by
      intro r hr
      cases hqr : q r with
      | true => rfl
      | false => exact absurd ⟨r, hr, hqr⟩ hc
    have := count_eq_M_iff.mpr hfull
    omega

/-- Intersection count does not drop when shifting `q` left
against a catalogue `s` that is left-compressed at `(i, j)`. -/
theorem count_inter_compress_ge {q s : Nat → Bool} {i j M : Nat}
    (h : i ≠ j) (hi : i < M) (hj : j < M)
    (hs : s j = true → s i = true) :
    count (andCat q s) M ≤ count (andCat (compress q i j) s) M := by
  have hagree : ∀ r : Nat, r < M →
      andCat (compress q i j) s r =
        upd (upd (andCat q s) i ((q i || q j) && s i)) j
          ((q i && q j) && s j) r := by
    intro r _
    by_cases hri : r = i
    · rw [hri]
      unfold andCat upd
      rw [compress_i, if_neg h, if_pos rfl]
    · by_cases hrj : r = j
      · rw [hrj]
        unfold andCat upd
        rw [compress_j h, if_pos rfl]
      · unfold andCat upd
        rw [compress_apply_other hri hrj, if_neg hrj, if_neg hri]
  rw [count_eq_of_agree_below hagree]
  have h1 := count_upd_add (p := upd (andCat q s) i ((q i || q j) && s i))
    ((q i && q j) && s j) hj
  have h2 := count_upd_add (p := andCat q s) ((q i || q j) && s i) hi
  have hupd : upd (andCat q s) i ((q i || q j) && s i) j =
      andCat q s j := by
    unfold upd; rw [if_neg (fun he => h he.symm)]
  rw [hupd] at h1
  have hi_eq : andCat q s i = (q i && s i) := rfl
  have hj_eq : andCat q s j = (q j && s j) := rfl
  rw [hj_eq] at h1
  rw [hi_eq] at h2
  have key :
      (if (q j && s j) then 1 else 0) +
          (if (q i && s i) then 1 else 0) ≤
        (if ((q i && q j) && s j) then 1 else 0) +
          (if ((q i || q j) && s i) then 1 else 0) := by
    cases hqi : q i <;> cases hqj : q j <;>
      cases hsi : s i <;> cases hsj : s j <;> simp_all
  omega

/-- Union count does not rise when shifting `q` left against
a catalogue `s` that is left-compressed at `(i, j)`. -/
theorem count_union_compress_le {q s : Nat → Bool} {i j M : Nat}
    (h : i ≠ j) (hi : i < M) (hj : j < M)
    (hs : s j = true → s i = true) :
    count (orCat (compress q i j) s) M ≤ count (orCat q s) M := by
  have hagree : ∀ r : Nat, r < M →
      orCat (compress q i j) s r =
        upd (upd (orCat q s) i ((q i || q j) || s i)) j
          ((q i && q j) || s j) r := by
    intro r _
    by_cases hri : r = i
    · rw [hri]
      unfold orCat upd
      rw [compress_i, if_neg h, if_pos rfl]
    · by_cases hrj : r = j
      · rw [hrj]
        unfold orCat upd
        rw [compress_j h, if_pos rfl]
      · unfold orCat upd
        rw [compress_apply_other hri hrj, if_neg hrj, if_neg hri]
  rw [count_eq_of_agree_below hagree]
  have h1 := count_upd_add (p := upd (orCat q s) i ((q i || q j) || s i))
    ((q i && q j) || s j) hj
  have h2 := count_upd_add (p := orCat q s) ((q i || q j) || s i) hi
  have hupd : upd (orCat q s) i ((q i || q j) || s i) j =
      orCat q s j := by
    unfold upd; rw [if_neg (fun he => h he.symm)]
  rw [hupd] at h1
  have hi_eq : orCat q s i = (q i || s i) := rfl
  have hj_eq : orCat q s j = (q j || s j) := rfl
  rw [hj_eq] at h1
  rw [hi_eq] at h2
  have key :
      (if ((q i && q j) || s j) then 1 else 0) +
          (if ((q i || q j) || s i) then 1 else 0) ≤
        (if (q j || s j) then 1 else 0) +
          (if (q i || s i) then 1 else 0) := by
    cases hqi : q i <;> cases hqj : q j <;>
      cases hsi : s i <;> cases hsj : s j <;> simp_all
  omega

/-- The left-compressed hypothesis on `s` is essential:
without it, shifting can strictly drop the intersection. -/
theorem inter_drop_without_left :
    count (andCat (fun r => decide (r = 1))
      (fun r => decide (r = 1))) 2 = 1 ∧
    count (andCat (compress (fun r => decide (r = 1)) 0 1)
      (fun r => decide (r = 1))) 2 = 0 := by
  decide

/-- Payment assembly: compressed catalogue full below `M`
(hence the original is full) and original covered classes
paid pays every parameter. -/
theorem q_of_compress_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {q : Nat → Bool} {i j M : Nat}
    (h : i ≠ j) (hi : i < M) (hj : j < M) (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → compress q i j r = true)
    (hp : ∀ r : Nat, r < M → q r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  have hqfull := (compress_full_iff h hi hj).mp hfull
  exact q_of_paid hinv (hp (v % M) hr (hqfull (v % M) hr) v rfl)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_compress_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {q : Nat → Bool} {i j M : Nat}
    (h : i ≠ j) (hi : i < M) (hj : j < M) (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → compress q i j r = true)
    (hp : ∀ r : Nat, r < M → q r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_compress_full hinv h hi hj hM hfull hp

/-- Guarded-40 form. -/
theorem q_guarded40_of_compress_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {q : Nat → Bool} {i j : Nat}
    (h : i ≠ j) (hi : i < 40) (hj : j < 40)
    (hfull : ∀ r : Nat, r < 40 → compress q i j r = true)
    (hp : ∀ r : Nat, r < 40 → q r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_compress_full hinv h hi hj (by decide) hfull hp

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_compress_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {q : Nat → Bool} {i j M : Nat}
    (h : i ≠ j) (hi : i < M) (hj : j < M) (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → compress q i j r = true)
    (hp : ∀ r : Nat, r < M → q r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_compress_full hinv h hi hj hM hfull hp

/-- Gap localization: if some parameter is not paid, its
residue class is not paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ v : Nat, ¬ Paid (f v)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨v, hv⟩
  exact ⟨v % M, Nat.mod_lt v hM, fun hcp => hv (hcp v rfl)⟩

end CompressionBridge
