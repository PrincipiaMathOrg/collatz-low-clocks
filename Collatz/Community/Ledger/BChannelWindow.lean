import Collatz.Community.Ledger.BAppendPrepend

/-!
# Canonical `B < 3 ^ last` channel window bound

Part `lean-d87a1e333eda`, note `n-7206d6da79`. For a canonical word
(strictly increasing, every entry `≥ 2`) with last entry `q`,
`BOf pos < 3 ^ q`, in the landed `BAppendPrepend` normal form
`BOf pos = cOf pos - 3 ^ pos.length`; equivalently
`cOf pos < 3 ^ q + 3 ^ pos.length`.

Consumer: bridge item (e) `m-f3191c395625` clock-to-Step channel
window, feeding the `e = 0` join exclusion toward `noDivergentOrbit`.
Abstract arithmetic/list bound only; no Step/Q(B)/Gamma claim.
-/

namespace CollatzConjecture.BChannelWindow

open CollatzConjecture.BAppendPrepend

/-- `2 ^ (k + 1) ≤ 3 ^ k + 1` for `k ≥ 1`. -/
theorem two_pow_succ_le (k : ℕ) (hk : 1 ≤ k) : 2 ^ (k + 1) ≤ 3 ^ k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    calc 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * (3 ^ k + 1) := by exact Nat.mul_le_mul_left 2 ih
      _ ≤ 3 ^ (k + 1) + 1 := by rw [pow_succ]; omega

/-- Head of a strictly increasing word bounded by `q` satisfies
`head + length ≤ q + 1`: each of the remaining entries increments
by at least one. -/
theorem head_add_length_le :
    ∀ (pos : List ℕ) (q p : ℕ) (ps : List ℕ),
      pos = p :: ps → pos.Pairwise (· < ·) → (∀ x ∈ pos, x ≤ q) →
      p + pos.length ≤ q + 1 := by
  intro pos
  induction pos with
  | nil => intro q p ps h; simp at h
  | cons a as ih =>
    intro q p ps hpos hpair hle
    injection hpos with hps hpa
    subst hpa
    subst hps
    rcases as with _ | ⟨b, bs⟩
    · simp
      have := hle a (by simp)
      omega
    · have hpair' : (b :: bs).Pairwise (· < ·) := by
        exact (List.pairwise_cons.mp hpair).2
      have hle' : ∀ x ∈ b :: bs, x ≤ q := by
        intro x hx
        exact hle x (List.mem_cons_of_mem a hx)
      have ih' := ih q b bs rfl hpair' hle'
      have hab : a < b := by
        have h := (List.pairwise_cons.mp hpair).1 b (by simp)
        exact h
      simp only [List.length_cons] at ih' ⊢
      omega

/-- Key `cOf` bound: for a canonical word bounded by `q`,
`cOf pos + 2 ^ (q + 1) ≤ 2 ^ (q - pos.length + 1) * 3 ^ pos.length`. -/
theorem cOf_add_two_pow_le :
    ∀ (pos : List ℕ) (q : ℕ),
      pos.Pairwise (· < ·) → (∀ x ∈ pos, 2 ≤ x) → (∀ x ∈ pos, x ≤ q) →
      cOf pos + 2 ^ (q + 1) ≤ 2 ^ (q - pos.length + 1) * 3 ^ pos.length := by
  intro pos
  induction pos with
  | nil =>
    intro q _ _ _
    simp [cOf]
  | cons a as ih =>
    intro q hpair hge hle
    have hpair' : as.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    have hge' : ∀ x ∈ as, 2 ≤ x :=
      fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hle' : ∀ x ∈ as, x ≤ q :=
      fun x hx => hle x (List.mem_cons_of_mem a hx)
    have ih' := ih q hpair' hge' hle'
    have hhead := head_add_length_le (a :: as) q a as rfl hpair hle
    have ha2 : 2 ≤ a := hge a (by simp)
    simp only [List.length_cons] at hhead
    -- exponent bookkeeping
    set e := q - (as.length + 1) + 1 with he
    have hlen : as.length + 1 ≤ q := by omega
    have hexp : q - as.length + 1 = e + 1 := by omega
    have hae : a ≤ e := by omega
    have h2a : 2 ^ a ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hae
    have hcOf : cOf (a :: as) = 3 ^ as.length * 2 ^ a + cOf as := rfl
    calc cOf (a :: as) + 2 ^ (q + 1)
        = 3 ^ as.length * 2 ^ a + (cOf as + 2 ^ (q + 1)) := by
          rw [hcOf]; ring
      _ ≤ 3 ^ as.length * 2 ^ a + 2 ^ (e + 1) * 3 ^ as.length := by
          have := ih'
          rw [hexp] at this
          exact Nat.add_le_add_left this _
      _ = 3 ^ as.length * (2 ^ a + 2 ^ (e + 1)) := by ring
      _ ≤ 3 ^ as.length * (2 ^ e + 2 ^ (e + 1)) := by
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h2a _)
      _ = 2 ^ e * 3 ^ (as.length + 1) := by
          rw [pow_succ, pow_succ]; ring
      _ = 2 ^ (q - (a :: as).length + 1) * 3 ^ (a :: as).length := by
          simp [he]

/-- Canonical channel window: `BOf pos < 3 ^ q` when `q` is an entry
of the canonical word `pos` bounding every entry (in particular when
`q` is the last entry). -/
theorem BOf_lt_three_pow (pos : List ℕ) (q : ℕ)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (hq : q ∈ pos) (hle : ∀ x ∈ pos, x ≤ q) :
    BOf pos < 3 ^ q := by
  have hkey := cOf_add_two_pow_le pos q hpair hge hle
  rcases pos with _ | ⟨a, as⟩
  · simp at hq
  · have hhead := head_add_length_le (a :: as) q a as rfl hpair hle
    have ha2 : 2 ≤ a := hge a (by simp)
    simp only [List.length_cons] at hhead
    set d := as.length + 1 with hd
    have hdq : d + 1 ≤ q := by omega
    have hexp : q - d + 1 = (q - d) + 1 := by omega
    have hbound : 2 ^ (q - d + 1) * 3 ^ d ≤ 3 ^ q + 3 ^ d := by
      rw [hexp]
      have h := two_pow_succ_le (q - d) (by omega)
      calc 2 ^ (q - d + 1) * 3 ^ d ≤ (3 ^ (q - d) + 1) * 3 ^ d :=
            Nat.mul_le_mul_right _ h
        _ = 3 ^ q + 3 ^ d := by
            rw [add_mul, one_mul, ← pow_add]
            congr 1
            congr 1
            omega
    have hlen : (a :: as).length = d := rfl
    rw [hlen] at hkey
    have hpos : 0 < 2 ^ (q + 1) := by positivity
    have hcOf : cOf (a :: as) < 3 ^ q + 3 ^ d := by omega
    unfold BOf
    rw [hlen]
    have hc : (cOf (a :: as) : ℤ) < (3 ^ q + 3 ^ d : ℕ) := by
      exact_mod_cast hcOf
    push_cast at hc
    linarith

/-- Empty word: `BOf [] = -1 < 3 ^ q` for any `q`. -/
theorem BOf_nil_lt (q : ℕ) : BOf [] < 3 ^ q := by
  have h : (0 : ℤ) < 3 ^ q := by positivity
  unfold BOf cOf
  simp
  linarith

end CollatzConjecture.BChannelWindow
