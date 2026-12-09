import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutForkFirstContact

/-! The explicit alternate suffix in Weaver, *Logarithmically delayed first
meetings with smaller Collatz orbits*, §4. The identities require neither the
ternary depth hypothesis nor the global absence of an earlier smaller visitor. -/

namespace CollatzConjecture

open Function

private theorem weaverGate_allOdd (j m : ℕ) (hm : 0 < m) :
    shortcutStep^[j] (2 ^ j * m - 1) = 3 ^ j * m - 1 := by
  have hpos : 0 < 2 ^ j * m := by positivity
  have hn : 2 ^ j * m - 1 + 1 = 2 ^ j * m := Nat.sub_add_cancel hpos
  have hpre : AllOddShortcutPrefix j (2 ^ j * m - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have h := shortcutIterate_add_one_of_allOdd hpre
  rw [hn, show 3 ^ j * (2 ^ j * m) = 2 ^ j * (3 ^ j * m) by ring] at h
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2 ^ j) h
  omega

/-- The two eight-step suffixes meet at `47 + 81 * k` through distinct odd parents. -/
theorem weaverGate_suffixFork (k : ℕ) :
    shortcutStep^[7] (1322 + 2304 * k) = 31 + 54 * k ∧
    shortcutStep^[5] (146 + 256 * k) = 125 + 216 * k ∧
    shortcutStep^[8] (1322 + 2304 * k) = 47 + 81 * k ∧
    shortcutStep^[8] (146 + 256 * k) = 47 + 81 * k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 1322 + 2304 * k = 1322 + 2 ^ 7 * (18 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[7] 1322 = 31 by decide,
      show shortcutSlope 7 1322 = 3 by decide]
    ring
  · rw [show 146 + 256 * k = 146 + 2 ^ 5 * (8 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 146 = 125 by decide,
      show shortcutSlope 5 146 = 27 by decide]
    ring
  · rw [show 1322 + 2304 * k = 1322 + 2 ^ 8 * (9 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[8] 1322 = 47 by decide,
      show shortcutSlope 8 1322 = 9 by decide]
    ring
  · rw [show 146 + 256 * k = 146 + 2 ^ 8 * k by norm_num,
      shortcutIterate_add_pow, show shortcutStep^[8] 146 = 47 by decide,
      show shortcutSlope 8 146 = 81 by decide]

/-- The gate gives an actual smaller odd visitor. If the reference origin is
a unit, the visitor is a unit as well, since their residues modulo three agree. -/
theorem weaverGate_quarterVisitor {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hgate : 3 ^ j * m % 256 = 147) :
    let b := 2 ^ (j + 2) * m - 1
    let u := 2 ^ j * m - 1
    let k := (3 ^ j * m) / 256
    b = 4 * u + 3 ∧ 0 < u ∧ Odd u ∧ u % 3 = b % 3 ∧
      shortcutStep^[(j + 2) + 7] b = 31 + 54 * k ∧
      shortcutStep^[j + 5] u = 125 + 216 * k ∧
      shortcutStep^[(j + 2) + 8] b = 47 + 81 * k ∧
      shortcutStep^[j + 8] u = 47 + 81 * k := by
  let k := (3 ^ j * m) / 256
  have hk : 3 ^ j * m = 147 + 256 * k := by dsimp [k]; omega
  have hmul : 2 ^ (j + 2) * m = 4 * (2 ^ j * m) := by simp [pow_add]; ring
  have hlarge : 1 < 2 ^ j * m := by
    cases j with
    | zero => omega
    | succ j =>
      have hpos : 0 < 2 ^ j * m := by positivity
      rw [pow_succ, show 2 ^ j * 2 * m = 2 * (2 ^ j * m) by ring]
      omega
  have hodd : Odd (2 ^ j * m - 1) := by
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ, show 2 ^ j * 2 * m = 2 * (2 ^ j * m) by ring, Nat.odd_iff]
      have hpos : 0 < 2 ^ j * m := by positivity
      omega
  have hb : 2 ^ (j + 2) * m - 1 = 4 * (2 ^ j * m - 1) + 3 := by omega
  have hOld : shortcutStep^[j + 2] (2 ^ (j + 2) * m - 1) = 1322 + 2304 * k := by
    rw [weaverGate_allOdd (j + 2) m hm, pow_add,
      show 3 ^ j * 3 ^ 2 * m = 9 * (3 ^ j * m) by ring, hk]
    omega
  have hSide : shortcutStep^[j] (2 ^ j * m - 1) = 146 + 256 * k := by
    rw [weaverGate_allOdd j m hm, hk]
    omega
  obtain ⟨hp, hq, ha, hc⟩ := weaverGate_suffixFork k
  refine ⟨hb, by omega, hodd, by omega, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm, iterate_add_apply, hOld, hp]
  · rw [Nat.add_comm, iterate_add_apply, hSide, hq]
  · rw [Nat.add_comm, iterate_add_apply, hOld, ha]
  · rw [Nat.add_comm, iterate_add_apply, hSide, hc]

/-- At an unbounded target the displayed visitor is disjoint from the old
orbit up to the advertised merger, irrespective of earlier smaller visitors. -/
theorem weaverGate_quarterVisitor_firstContact {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hgate : 3 ^ j * m % 256 = 147)
    (hescape : HasUnboundedOrbit (47 + 81 * ((3 ^ j * m) / 256))) :
    ∀ i < (j + 2) + 8, ∀ l < j + 8,
      shortcutStep^[i] (2 ^ (j + 2) * m - 1) ≠ shortcutStep^[l] (2 ^ j * m - 1) := by
  let k := (3 ^ j * m) / 256
  obtain ⟨_, _, _, _, hp, hq, _, _⟩ := weaverGate_quarterVisitor hj hm hgate
  have hp' : Odd (31 + 54 * k) := by rw [Nat.odd_iff]; omega
  have hq' : Odd (125 + 216 * k) := by rw [Nat.odd_iff]; omega
  have hne : 31 + 54 * k ≠ 125 + 216 * k := by omega
  have he : 3 * (31 + 54 * k) + 1 = 2 ^ (0 + 1) * (47 + 81 * k) := by ring
  have hf : 3 * (125 + 216 * k) + 1 = 2 ^ (2 + 1) * (47 + 81 * k) := by ring
  have h := shortcutFork_firstContact_of_independent_prefixes hp' hq' hne hescape
    hp hq he hf (by decide)
  simpa only [show (j + 2) + 7 + 1 = (j + 2) + 8 by omega,
    show j + 5 + (2 - 0) + 1 = j + 8 by omega] using h.2.2

/-- A different pair of exact terminal words makes a half-size switch. -/
theorem halfSizeGate_suffixFork (k : ℕ) :
    shortcutStep^[8] (362 + 1536 * k) = 13 + 54 * k ∧
    shortcutStep^[6] (120 + 512 * k) = 53 + 216 * k ∧
    shortcutStep^[9] (362 + 1536 * k) = 20 + 81 * k ∧
    shortcutStep^[9] (120 + 512 * k) = 20 + 81 * k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 362 + 1536 * k = 362 + 2 ^ 8 * (6 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[8] 362 = 13 by decide,
      show shortcutSlope 8 362 = 9 by decide]
    ring
  · rw [show 120 + 512 * k = 120 + 2 ^ 6 * (8 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[6] 120 = 53 by decide,
      show shortcutSlope 6 120 = 27 by decide]
    ring
  · rw [show 362 + 1536 * k = 362 + 2 ^ 9 * (3 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[9] 362 = 20 by decide,
      show shortcutSlope 9 362 = 27 by decide]
    ring
  · rw [show 120 + 512 * k = 120 + 2 ^ 9 * k by norm_num,
      shortcutIterate_add_pow, show shortcutStep^[9] 120 = 20 by decide,
      show shortcutSlope 9 120 = 81 by decide]

/-- The half-size switch produces an actual smaller odd visitor. -/
theorem halfSizeGate_visitor {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hgate : 3 ^ j * m % 512 = 121) :
    let b := 2 ^ (j + 1) * m - 1
    let u := 2 ^ j * m - 1
    let k := (3 ^ j * m) / 512
    b = 2 * u + 1 ∧ 0 < u ∧ Odd u ∧
      shortcutStep^[(j + 1) + 8] b = 13 + 54 * k ∧
      shortcutStep^[j + 6] u = 53 + 216 * k ∧
      shortcutStep^[(j + 1) + 9] b = 20 + 81 * k ∧
      shortcutStep^[j + 9] u = 20 + 81 * k := by
  let k := (3 ^ j * m) / 512
  have hk : 3 ^ j * m = 121 + 512 * k := by dsimp [k]; omega
  have hmul : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by rw [pow_succ]; ring
  have hu : 0 < 2 ^ j * m - 1 ∧ Odd (2 ^ j * m - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hpos : 0 < 2 ^ i * m := by positivity
    rw [pow_succ, show 2 ^ i * 2 * m = 2 * (2 ^ i * m) by ring, Nat.odd_iff]
    omega
  have hb : 2 ^ (j + 1) * m - 1 = 2 * (2 ^ j * m - 1) + 1 := by omega
  have hOld : shortcutStep^[j + 1] (2 ^ (j + 1) * m - 1) = 362 + 1536 * k := by
    rw [weaverGate_allOdd (j + 1) m hm, pow_succ,
      show 3 ^ j * 3 * m = 3 * (3 ^ j * m) by ring, hk]
    omega
  have hSide : shortcutStep^[j] (2 ^ j * m - 1) = 120 + 512 * k := by
    rw [weaverGate_allOdd j m hm, hk]
    omega
  obtain ⟨hp, hq, ha, hc⟩ := halfSizeGate_suffixFork k
  refine ⟨hb, hu.1, hu.2, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm, iterate_add_apply, hOld, hp]
  · rw [Nat.add_comm, iterate_add_apply, hSide, hq]
  · rw [Nat.add_comm, iterate_add_apply, hOld, ha]
  · rw [Nat.add_comm, iterate_add_apply, hSide, hc]

/-- Distinct terminal parents certify an independent half-size visitor at an
unbounded target. -/
theorem halfSizeGate_visitor_firstContact {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hgate : 3 ^ j * m % 512 = 121)
    (hescape : HasUnboundedOrbit (20 + 81 * ((3 ^ j * m) / 512))) :
    ∀ i < (j + 1) + 9, ∀ l < j + 9,
      shortcutStep^[i] (2 ^ (j + 1) * m - 1) ≠ shortcutStep^[l] (2 ^ j * m - 1) := by
  let k := (3 ^ j * m) / 512
  obtain ⟨_, _, _, hp, hq, _, _⟩ := halfSizeGate_visitor hj hm hgate
  have hp' : Odd (13 + 54 * k) := by rw [Nat.odd_iff]; omega
  have hq' : Odd (53 + 216 * k) := by rw [Nat.odd_iff]; omega
  have hne : 13 + 54 * k ≠ 53 + 216 * k := by omega
  have he : 3 * (13 + 54 * k) + 1 = 2 ^ (0 + 1) * (20 + 81 * k) := by ring
  have hf : 3 * (53 + 216 * k) + 1 = 2 ^ (2 + 1) * (20 + 81 * k) := by ring
  have h := shortcutFork_firstContact_of_independent_prefixes hp' hq' hne hescape
    hp hq he hf (by decide)
  simpa only [show (j + 1) + 8 + 1 = (j + 1) + 9 by omega,
    show j + 6 + (2 - 0) + 1 = j + 9 by omega] using h.2.2

#print axioms weaverGate_suffixFork
#print axioms weaverGate_quarterVisitor
#print axioms weaverGate_quarterVisitor_firstContact
#print axioms halfSizeGate_suffixFork
#print axioms halfSizeGate_visitor
#print axioms halfSizeGate_visitor_firstContact

end CollatzConjecture
