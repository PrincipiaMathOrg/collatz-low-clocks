import Collatz.Community.Ledger.BChannelWindow

/-!
# BOf max bound `M(q) = 3^q - 2^(q+1)`

Part `lean-a24fbfdd1746`, note `n-3e907acd0e` reduction (1): for a
canonical word (strictly increasing channels, every entry `≥ 2`)
with every entry `≤ q` (in particular last channel `≤ q`) and
`q ≥ 2`, `BOf pos ≤ 3^q - 2^(q+1)` as integers, in the landed
`BAppendPrepend` normal form. The empty word (`BOf [] = -1`) is
included. This is the half of `lean-0f60d7831f4f` that
`SeptupleChainMod9.lean` explicitly did not formalize.

Proof: the landed key bound `cOf_add_two_pow_le` gives
`cOf pos + 2^(q+1) ≤ 2^(q - len + 1) * 3^len`; for a nonempty
canonical word `len ≤ q - 1`, so `two_pow_succ_le` bounds the
right side by `3^q + 3^len`, which rearranges to the claim.

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel
prune, feeding the `e = 0` join exclusion toward
`noDivergentOrbit`. Abstract arithmetic/list bound only;
`m(B_k) = 7` for all `k` is NOT claimed (refuted at `k = 61, 64`),
no Step/Q(B)/Gamma claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfMaxBound

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BChannelWindow

/-- Max bound: canonical word bounded by `q ≥ 2` satisfies
`BOf pos ≤ 3^q - 2^(q+1)`. -/
theorem BOf_le_max (pos : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (hle : ∀ x ∈ pos, x ≤ q) :
    BOf pos ≤ (3 : ℤ) ^ q - 2 ^ (q + 1) := by
  rcases pos with _ | ⟨a, as⟩
  · have h1 : (2 : ℤ) ^ (q + 1) ≤ 3 ^ q + 1 := by
      have h := two_pow_succ_le q (by omega)
      exact_mod_cast h
    unfold BOf cOf
    simp
    linarith
  · have hkey := cOf_add_two_pow_le (a :: as) q hpair hge hle
    have hhead := head_add_length_le (a :: as) q a as rfl hpair hle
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
    have hcOf : cOf (a :: as) + 2 ^ (q + 1) ≤ 3 ^ q + 3 ^ d :=
      le_trans hkey hbound
    unfold BOf
    rw [hlen]
    have hc : (cOf (a :: as) : ℤ) + 2 ^ (q + 1) ≤ (3 ^ q + 3 ^ d : ℕ) := by
      exact_mod_cast hcOf
    push_cast at hc
    linarith

/-- Channel form: any channel `q ≥ 2` of a canonical word with
every entry `≤ q` satisfies `BOf pos < 3^q` and
`2^q ≤ BOf pos + 3` is NOT asserted here; only the max bound and
its immediate strict consequence `BOf pos < 3^q` (since
`2^(q+1) > 0`). -/
theorem BOf_lt_of_le_max (pos : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (hle : ∀ x ∈ pos, x ≤ q) :
    BOf pos < (3 : ℤ) ^ q := by
  have h := BOf_le_max pos q hq hpair hge hle
  have hpos : (0 : ℤ) < 2 ^ (q + 1) := by positivity
  linarith

end CollatzConjecture.BOfMaxBound
