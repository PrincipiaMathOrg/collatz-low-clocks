import Collatz.Ledger.HLScopeBranches
import Collatz.Ledger.ShortcutEndpointChildren

/-!
# A modular obstruction to unrestricted affine arrivals

A ternary residue match and opposite final parity suffice.  The word on a
dyadic representative gives the full relative gain, without searching for
a particular positive visitor.  All pairs of clocks may be used together.
-/

namespace CollatzConjecture.HLScopeBranches

open Function Finset

/-- A certificate on a dyadic representative, independent of the unknown
positive lift that realizes it. -/
structure Entry (m d i r : ℕ) : Prop where
  depth : 0 < d
  date : 0 < i
  small : r < 2^d
  matched : shortcutStep^[d] r = shortcutStep^[i] m % (3^shortcutOddCount d r)
  split : ¬ (Even (shortcutStep^[d-1] r) ↔ Even (shortcutStep^[i-1] m))

def visitor (m d i r : ℕ) : ℕ :=
  r + 2^d * (shortcutStep^[i] m / 3^shortcutOddCount d r)

variable {m d i r : ℕ}

theorem Entry.hit (E : Entry m d i r) :
    shortcutStep^[d] (visitor m d i r) = shortcutStep^[i] m := by
  rw [visitor, shortcutIterate_add_pow, E.matched, shortcutSlope_eq_three_pow, Nat.mod_add_div]

theorem Entry.pos (E : Entry m d i r) (hm : 0 < m) : 0 < visitor m d i r := by
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i m
  have hp : 0 < shortcutStep^[d] (visitor m d i r) := by
    rw [E.hit, ← hj]
    exact iterate_collatzStep_pos hm j
  by_contra! h
  have zero : shortcutStep 0 = 0 := by decide
  rw [Nat.eq_zero_of_le_zero h, Function.iterate_fixed zero] at hp
  exact (Nat.lt_irrefl _ hp)

theorem Entry.first (E : Entry m d i r) (hu : HasUnboundedOrbit m) :
    FirstShortcutContact m (visitor m d i r) d i := by
  refine ⟨E.hit,?_⟩
  rintro t ht ⟨j,hj⟩
  have hlag := (shortcutWitnessLags_eq hu hj E.hit).1
  have eq : shortcutStep^[d-1] (visitor m d i r) = shortcutStep^[i-1] m := by
    have h := congrArg (shortcutStep^[d-1-t]) hj
    rw [← iterate_add_apply, ← iterate_add_apply, show d-1-t+t = d-1 by omega,
      show d-1-t+j = i-1 by omega] at h
    exact h
  apply E.split
  rw [← eq, visitor]
  exact (shortcut_parity_before_of_add_pow (j := d-1) (t := d) (by have := E.depth; omega)
    r _).symm

theorem Entry.residue (E : Entry m d i r) : visitor m d i r % 2^d = r := by
  rw [visitor, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt E.small]

theorem visitor_gain (m d i r : ℕ) : gain d (visitor m d i r) = gain d r := by
  rw [gain, visitor, shortcutOddCount_add_pow, gain]

/-- The exact affine budget in the finite data of the ternary matches. -/
theorem entry_price {α : Type*} {S : Finset α} {k : ℕ} {p q z : α → ℕ}
    (hm : 0 < m) (hu : HasUnboundedOrbit m)
    (h : ∀ a ∈ S, Entry m (p a) (q a) (z a))
    (distinct : Set.InjOn (fun a => (p a, q a, z a)) S)
    (cap : ∀ u v : ℕ, (S.filter fun a => p a = u ∧ q a = v).card ≤ 2^k) :
    (∑ a ∈ S, gain (p a) (z a) / gain (q a) m) ≤
      shortcutLimitScore m * (16384 * (k : ℝ) + 6820000) := by
  let y := fun a => visitor m (p a) (q a) (z a)
  have B : Batch S m k y p q := by
    refine ⟨fun a ha => (h a ha).pos hm, ?_, fun a ha => (h a ha).first hu,cap⟩
    intro a ha b hb eq
    have A := h a ha
    have B := h b hb
    obtain ⟨dp,dq⟩ := clocks hu (A.first hu) (B.first hu) (h := 0) eq (by simp)
    have dz : z a = z b := by
      have ra : y a % 2^(p a) = z a := A.residue
      have rb : y b % 2^(p b) = z b := B.residue
      rw [← ra, ← rb, eq, dp]
    exact distinct ha hb (by simp only [dp,dq,dz])
  simpa only [y, visitor_gain] using B.price hm hu

/-- One successful test per pair may be chosen at arbitrary clocks. -/
theorem entry_summable {p q z : ℕ → ℕ} (hm : 0 < m) (hu : HasUnboundedOrbit m)
    (h : ∀ n, Entry m (p n) (q n) (z n))
    (distinct : Injective (fun a => (p a,q a))) :
    Summable (fun n => gain (p n) (z n) / gain (q n) m) := by
  refine summable_of_sum_range_le (c := shortcutLimitScore m * (16384 * (0 : ℕ) + 6820000))
    (fun _ => by unfold gain; positivity) ?_
  intro N
  refine entry_price (k := 0) hm hu (fun a _ => h a) ?_ ?_
  · intro a _ b _ eq
    simp only [Prod.mk.injEq] at eq
    exact distinct (by simp [eq.1,eq.2.1])
  · intro u v
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨_,au,av⟩ := mem_filter.mp ha
    obtain ⟨_,bu,bv⟩ := mem_filter.mp hb
    exact distinct (by simp only [au,av,bu,bv])

/-- A harmonic sequence of individually inexpensive affine matches already
forces boundedness. -/
theorem harmonic_bounded {p q z : ℕ → ℕ} {c : ℝ} (hm : 0 < m) (hc : 0 < c)
    (h : ∀ n, Entry m (p n) (q n) (z n))
    (distinct : Injective (fun a => (p a,q a)))
    (price : ∀ n : ℕ, c / ((n : ℝ)+1) ≤ gain (p n) (z n) / gain (q n) m) :
    HasBoundedOrbit m := by
  by_contra bad
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit m).mpr bad
  have hs := Summable.of_nonneg_of_le (fun n => by positivity) price
    (entry_summable hm hu h distinct)
  have shifted : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    convert hs.mul_left c⁻¹ using 1
    ext n
    push_cast
    field_simp [hc.ne']
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1 shifted)

/-- The three odd visitors to the same date in the progression through 41.
Their individual relative gains are all below one. -/
theorem three_entries (t : ℕ) :
    let x := 41 + 72*t
    Entry x 3 3 5 ∧ Entry x 4 3 3 ∧ Entry x 5 3 23 ∧
      gain 3 5 / gain 3 x + gain 4 3 / gain 3 x + gain 5 23 / gain 3 x = 19 / 12 := by
  let x := 41 + 72*t
  have hx : x = 41 + 2^3*(9*t) := by dsimp only [x]; ring
  have ht : shortcutStep^[3] x = 47 + 81*t := by
    rw [hx, shortcutIterate_add_pow, show shortcutStep^[3] 41 = 47 by decide,
      show shortcutSlope 3 41 = 9 by decide]
    ring
  have he : ¬Even (shortcutStep^[3-1] x) := by
    rw [hx, shortcut_parity_before_of_add_pow (by decide : 3-1 < 3)]
    decide
  have ho : shortcutOddCount 3 x = 2 := by
    rw [hx,shortcutOddCount_add_pow]
    decide
  change Entry x 3 3 5 ∧ Entry x 4 3 3 ∧ Entry x 5 3 23 ∧
      gain 3 5 / gain 3 x + gain 4 3 / gain 3 x + gain 5 23 / gain 3 x = 19 / 12
  refine ⟨⟨by decide,by decide,by decide,?_,?_⟩,⟨by decide,by decide,by decide,?_,?_⟩,
    ⟨by decide,by decide,by decide,?_,?_⟩,?_⟩
  · rw [ht,show shortcutStep^[3] 5 = 2 by decide,show shortcutOddCount 3 5 = 1 by decide]
    norm_num
    omega
  · exact fun e => he (e.mp (by decide))
  · rw [ht,show shortcutStep^[4] 3 = 2 by decide,show shortcutOddCount 4 3 = 2 by decide]
    norm_num
    omega
  · exact fun e => he (e.mp (by decide))
  · rw [ht,show shortcutStep^[5] 23 = 20 by decide,show shortcutOddCount 5 23 = 3 by decide]
    norm_num
    omega
  · exact fun e => he (e.mp (by decide))
  · unfold gain
    rw [ho,show shortcutOddCount 3 5 = 1 by decide,show shortcutOddCount 4 3 = 2 by decide,
      show shortcutOddCount 5 23 = 3 by decide]
    norm_num

#print axioms Entry.first
#print axioms entry_price
#print axioms entry_summable
#print axioms harmonic_bounded
#print axioms three_entries

end CollatzConjecture.HLScopeBranches
