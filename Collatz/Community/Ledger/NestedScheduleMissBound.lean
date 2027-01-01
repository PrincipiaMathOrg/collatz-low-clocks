import Mathlib

/- NestedScheduleMissBound: abstract separable counting obstruction from
n-2c68cf0758. A nested schedule has transitions indexed by sizes `n`; a
transition is good when both endpoints attain the global optimum, in which
case it consumes a distinct local transition label of the same drop value.
Every bad transition touches a missed size. Then, for every drop value `a`,
`G a ≤ L a + 2 * m`, and the sum of positive deficits `G a - L a` over all
drop values is at most `2 * m`, where `m` is the number of misses.
All dynamical/census content is an explicit hypothesis; no census asserted. -/

namespace NestedScheduleMissBound

variable {α : Type*} [DecidableEq α]
variable (labels : Finset α) (dropLabel : α → ℤ)
variable (trans : Finset ℕ) (drop : ℕ → ℤ)
variable (good : ℕ → Prop) [DecidablePred good]
variable (label : ℕ → α) (misses : Finset ℕ)

/-- Number of schedule transitions with drop value `a`. -/
def G (a : ℤ) : ℕ := (trans.filter fun n => drop n = a).card

/-- Number of local transition labels with drop value `a`. -/
def L (a : ℤ) : ℕ := (labels.filter fun x => dropLabel x = a).card

/-- Bad transitions are at most twice the number of misses: each bad
transition is assigned a missed endpoint together with a side bit, and this
assignment is injective. -/
theorem bad_card_le
    (htouches : ∀ n ∈ trans, ¬ good n → n ∈ misses ∨ n + 1 ∈ misses) :
    (trans.filter fun n => ¬ good n).card ≤ 2 * misses.card := by
  classical
  let f : ℕ → ℕ × Bool := fun n => if n ∈ misses then (n, false) else (n + 1, true)
  have hmaps : ∀ n ∈ trans.filter (fun n => ¬ good n),
      f n ∈ misses ×ˢ (Finset.univ : Finset Bool) := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    rcases htouches n hn.1 hn.2 with h | h
    · simp [f, h]
    · by_cases hm : n ∈ misses
      · simp [f, hm]
      · simp [f, hm, h]
  have hinj : Set.InjOn f (trans.filter fun n => ¬ good n) := by
    intro n _ m _ hnm
    simp only [f] at hnm
    by_cases hn : n ∈ misses <;> by_cases hm : m ∈ misses <;>
      simp [hn, hm] at hnm ⊢ <;> omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simp [Finset.card_product] at hcard
  omega

/-- Good transitions of drop value `a` inject into local labels of drop
value `a`. -/
theorem good_card_le (a : ℤ)
    (hmem : ∀ n ∈ trans, good n → label n ∈ labels)
    (hdrop : ∀ n ∈ trans, good n → dropLabel (label n) = drop n)
    (hinj : ∀ n ∈ trans, ∀ m ∈ trans, good n → good m →
      label n = label m → n = m) :
    ((trans.filter fun n => drop n = a).filter good).card ≤ L labels dropLabel a := by
  classical
  apply Finset.card_le_card_of_injOn label
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn'' := Finset.mem_filter.mp hn'.1
    exact Finset.mem_filter.mpr
      ⟨hmem n hn''.1 hn'.2, by rw [hdrop n hn''.1 hn'.2]; exact hn''.2⟩
  · intro n hn m hm hnm
    simp only [Finset.mem_coe, Finset.mem_filter] at hn hm
    exact hinj n hn.1.1 m hm.1.1 hn.2 hm.2 hnm

/-- Per-value bound: `G a ≤ L a + 2 * m`. -/
theorem per_value_le (a : ℤ)
    (hmem : ∀ n ∈ trans, good n → label n ∈ labels)
    (hdrop : ∀ n ∈ trans, good n → dropLabel (label n) = drop n)
    (hinj : ∀ n ∈ trans, ∀ m ∈ trans, good n → good m →
      label n = label m → n = m)
    (htouches : ∀ n ∈ trans, ¬ good n → n ∈ misses ∨ n + 1 ∈ misses) :
    G trans drop a ≤ L labels dropLabel a + 2 * misses.card := by
  classical
  have hgood := good_card_le labels dropLabel trans drop good label a hmem hdrop hinj
  have hbad_total := bad_card_le trans good misses htouches
  have hbad : ((trans.filter fun n => drop n = a).filter fun n => ¬ good n).card
      ≤ (trans.filter fun n => ¬ good n).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1, hn.2⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := trans.filter fun n => drop n = a) (p := good)
  unfold G
  omega

/-- Sharpened bound: the sum of positive deficits over a finite set `s`
containing every transition drop value is at most `2 * m`. Natural
subtraction `G a - L a` is the positive part. -/
theorem sum_deficit_le (s : Finset ℤ)
    (hs : ∀ n ∈ trans, drop n ∈ s)
    (hmem : ∀ n ∈ trans, good n → label n ∈ labels)
    (hdrop : ∀ n ∈ trans, good n → dropLabel (label n) = drop n)
    (hinj : ∀ n ∈ trans, ∀ m ∈ trans, good n → good m →
      label n = label m → n = m)
    (htouches : ∀ n ∈ trans, ¬ good n → n ∈ misses ∨ n + 1 ∈ misses) :
    ∑ a ∈ s, (G trans drop a - L labels dropLabel a) ≤ 2 * misses.card := by
  classical
  have hbad_total := bad_card_le trans good misses htouches
  have hterm : ∀ a ∈ s, G trans drop a - L labels dropLabel a
      ≤ ((trans.filter fun n => ¬ good n).filter fun n => drop n = a).card := by
    intro a _
    have hgood := good_card_le labels dropLabel trans drop good label a hmem hdrop hinj
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := trans.filter fun n => drop n = a) (p := good)
    have hbad_eq : ((trans.filter fun n => drop n = a).filter fun n => ¬ good n)
        = (trans.filter fun n => ¬ good n).filter (fun n => drop n = a) := by
      ext n
      simp [and_comm, and_left_comm]
    have hcard_eq := congrArg Finset.card hbad_eq
    unfold G
    rw [Nat.sub_le_iff_le_add]
    omega
  calc ∑ a ∈ s, (G trans drop a - L labels dropLabel a)
      ≤ ∑ a ∈ s, ((trans.filter fun n => ¬ good n).filter fun n => drop n = a).card :=
        Finset.sum_le_sum hterm
    _ = (trans.filter fun n => ¬ good n).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (s := trans.filter fun n => ¬ good n) (t := s) (f := drop)]
        intro n hn
        exact hs n (Finset.mem_filter.mp hn).1
    _ ≤ 2 * misses.card := hbad_total

/-- Arithmetic corollary at the ray-40 values of n-2c68cf0758, taken as
explicit hypotheses: `G 1 = 101` and `L 1 = 97` force at least two misses.
The values themselves are census/computation inputs, not asserted here. -/
theorem two_le_misses_of_ray40_values
    (hmem : ∀ n ∈ trans, good n → label n ∈ labels)
    (hdrop : ∀ n ∈ trans, good n → dropLabel (label n) = drop n)
    (hinj : ∀ n ∈ trans, ∀ m ∈ trans, good n → good m →
      label n = label m → n = m)
    (htouches : ∀ n ∈ trans, ¬ good n → n ∈ misses ∨ n + 1 ∈ misses)
    (hG : G trans drop 1 = 101) (hL : L labels dropLabel 1 = 97) :
    2 ≤ misses.card := by
  have h := per_value_le labels dropLabel trans drop good label misses 1
    hmem hdrop hinj htouches
  omega

#print axioms bad_card_le
#print axioms good_card_le
#print axioms per_value_le
#print axioms sum_deficit_le
#print axioms two_le_misses_of_ray40_values

end NestedScheduleMissBound
