import Collatz.Ledger.ATGCopiedParity
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# First exits and the price of removing an even correction

At an actual shortcut first exit, an entire projected group can be
tested at its two extreme columns. Only a bounded number of rows in each
high-slope residue can lose a correction under trimming.
-/

namespace CollatzConjecture.ATGFirstExitTrim

noncomputable section

open Function Finset ATGCopiedParity
open scoped Classical

def First (L t x : ℕ) : Prop :=
  L < shortcutStep^[t] x ∧ ∀ r < t, shortcutStep^[r] x ≤ L

theorem first_unique {L t s x : ℕ} (a : First L t x) (b : First L s x) : t = s := by
  rcases lt_trichotomy t s with h | h | h
  · exact False.elim ((Nat.not_le_of_gt a.1) (b.2 t h))
  · exact h
  · exact False.elim ((Nat.not_le_of_gt b.1) (a.2 s h))

theorem period_mono {r t : ℕ} (h : r ≤ t) (x u : ℕ) :
    shortcutStep^[r] x ≤ shortcutStep^[r] (x + 2^t*u) := by
  obtain ⟨b, hb⟩ := pow_dvd_pow (2 : ℕ) h
  rw [hb, Nat.mul_assoc, shortcutIterate_add_pow]
  exact Nat.le_add_right _ _

/-- Once a marked progression misses its first-exit date on the right,
it can never have that date again. -/
theorem no_later {L t x w : ℕ} (hx : First L t x)
    (hw : ¬ First L t (x + 2^t*w)) (u : ℕ) :
    ¬ First L t (x + 2^t*w + 2^t*u) := by
  intro hl
  apply hw
  refine ⟨lt_of_lt_of_le hx.1 (period_mono le_rfl x w), ?_⟩
  intro r hr
  exact (period_mono hr.le _ u).trans (hl.2 r hr)

/-- This applies also to actual widths smaller than the upper envelope. -/
theorem two_endpoints {L t x w : ℕ} (hx : First L t x)
    (hw : First L t (x + 2^t*w)) {v : ℕ} (hv : v ≤ w) :
    First L t (x + 2^t*v) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [Nat.mul_add, ← Nat.add_assoc] at hw
  exact Classical.byContradiction fun hn => no_later hx hn u hw

def Band (L t w x : ℕ) : Prop := First L t x ∧ ¬ First L t (x + 2^t*w)

def high (t : ℕ) : Finset ℕ :=
  (range (2^t)).filter fun z => 2^t < shortcutSlope t z

theorem high_of_first {L t x : ℕ} (hx : First L t x) (room : x + 2^t ≤ L) :
    x % 2^t ∈ high t := by
  have hd : 0 < (2 : ℕ)^t := by positivity
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
  have per := shortcutSlope_add_pow t (x % 2^t) (x/2^t)
  rw [Nat.mod_add_div] at per
  rw [← per]
  by_contra! h
  have hb := Nat.mod_add_div x (2^t)
  have hr := Nat.mod_lt x hd
  have he : 2^t * (x/2^t+1) = 2^t * (x/2^t) + 2^t := by ring
  have hu : x < 2^t * (x/2^t+1) := by omega
  have bound := (shortcutIterate_lt_slope_mul_iff t x _).mpr hu
  have hle := Nat.mul_le_mul_right (x/2^t+1) h
  have := hx.1
  omega

/-- Two rows in this band with the same residue have quotient distance
strictly less than the width. -/
theorem band_separates {L t w x y : ℕ} (hx : Band L t w x) (hy : Band L t w y)
    (hr : x % 2^t = y % 2^t) : ¬ x/2^t + w ≤ y/2^t := by
  intro hh
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hh
  have hxy : y = x + 2^t*w + 2^t*u := by
    calc
      y = y % 2^t + 2^t*(y/2^t) := (Nat.mod_add_div _ _).symm
      _ = (x % 2^t + 2^t*(x/2^t)) + 2^t*w + 2^t*u := by rw [hu, ← hr]; ring
      _ = _ := by rw [Nat.mod_add_div]
  exact no_later hx.1 hx.2 u (hxy ▸ hy.1)

def code (t w x : ℕ) : ℕ × ℕ := (x % 2^t, (x/2^t) % w)

theorem band_code_inj {L t w x y : ℕ} (hx : Band L t w x) (hy : Band L t w y)
    (eq : code t w x = code t w y) : x = y := by
  obtain ⟨h, h'⟩ := Prod.mk.inj eq
  have hxq := Nat.mod_add_div (x/2^t) w
  have hyq := Nat.mod_add_div (y/2^t) w
  rcases lt_trichotomy (x/2^t/w) (y/2^t/w) with hlt | he | hgt
  · have hw := Nat.mul_le_mul_left w hlt
    rw [Nat.mul_succ] at hw
    exact False.elim (band_separates hx hy h (by omega))
  · have q : x/2^t = y/2^t := by rw [he] at hxq; omega
    have dx := Nat.mod_add_div x (2^t)
    rw [h, q, Nat.mod_add_div] at dx
    exact dx.symm
  · have hw := Nat.mul_le_mul_left w hgt
    rw [Nat.mul_succ] at hw
    exact False.elim (band_separates hy hx h.symm (by omega))

theorem band_card {L t w : ℕ} (hw : 0 < w) (s : Finset ℕ)
    (h : ∀ x ∈ s, Band L t w x) (room : ∀ x ∈ s, x + 2^t ≤ L) :
    s.card ≤ (high t).card*w := by
  rw [← card_range w, ← card_product]
  apply card_le_card_of_injOn (code t w)
  · intro x hx
    exact mem_product.mpr ⟨high_of_first (h x hx).1 (room x hx),
      mem_range.mpr (Nat.mod_lt _ hw)⟩
  · intro x hx y hy he
    exact band_code_inj (h x hx) (h y hy) he

/-- The square-root moment of the actual shortcut numerator. -/
theorem high_card (t : ℕ) : ((high t).card : ℝ) ≤ (29/15 : ℝ)^t := by
  have h2 : Real.sqrt 2 ≥ 1414/1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  have h3 : Real.sqrt 3 ≤ 1733/1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have hr : 1 + Real.sqrt 3 ≤ 29/15 * Real.sqrt 2 := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (Real.sqrt 2)^t by positivity)
  calc
    ((high t).card : ℝ) * (Real.sqrt 2)^t =
        ∑ _ ∈ high t, (Real.sqrt 2)^t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ high t, (Real.sqrt 3)^shortcutOddCount t z := by
      apply sum_le_sum
      intro z hz
      have he := (mem_filter.mp hz).2
      rw [shortcutSlope_eq_three_pow] at he
      have hc : (2:ℝ)^t ≤ 3^shortcutOddCount t z := by exact_mod_cast he.le
      apply le_of_sq_le_sq _ (by positivity)
      rw [← pow_mul, ← pow_mul, Nat.mul_comm t,
        Nat.mul_comm (shortcutOddCount t z), pow_mul, pow_mul,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      exact hc
    _ ≤ ∑ z ∈ range (2^t), (Real.sqrt 3)^shortcutOddCount t z :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1 + Real.sqrt 3)^t := by
      simpa using sum_shortcutOddCount_pow_dyadic (Real.sqrt 3) t 1
    _ ≤ (29/15 * Real.sqrt 2)^t := pow_le_pow_left₀ (by positivity) hr t
    _ = _ := by rw [mul_pow]

/-- An upper envelope for the distance to the last column of a group,
measured in periods of its first-exit date. -/
def width (k t : ℕ) : ℕ := 256 * 2^((k-t)/2)

theorem width_pos (k t : ℕ) : 0 < width k t := by unfold width; positivity

theorem width_le (k t : ℕ) : (width k t : ℝ) ≤ 256*(3/2:ℝ)^(k-t) := by
  simp only [width, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  calc
    (2:ℝ)^((k-t)/2) ≤ ((3/2:ℝ)^2)^((k-t)/2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3/2:ℝ)^(2*((k-t)/2)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem geometric (k : ℕ) :
    (∑ t ∈ range (k+1), (3/2:ℝ)^(k-t)*(29/15:ℝ)^t) ≤ 5*(29/15:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have step : (∑ t ∈ range (k+1), (3/2:ℝ)^(k+1-t)*(29/15:ℝ)^t) =
        3/2 * ∑ t ∈ range (k+1), (3/2:ℝ)^(k-t)*(29/15:ℝ)^t := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      rw [show k+1-t = k-t+1 by omega, pow_succ]
      ring
    rw [step, pow_succ]
    linarith [show 0 ≤ (29/15:ℝ)^k by positivity]

theorem full_price (k : ℕ) :
    ((∑ t ∈ range (k+1), (high t).card * width k t : ℕ) : ℝ) ≤
      1280*(29/15:ℝ)^k := by
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ t ∈ range (k+1), 256*((3/2:ℝ)^(k-t)*(29/15:ℝ)^t) := by
      apply sum_le_sum
      intro t _
      rw [Nat.cast_mul, mul_comm ((high t).card : ℝ), ← mul_assoc]
      exact mul_le_mul (width_le k t) (high_card t) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith [geometric k]

variable {k N L : ℕ} {B C : Type}

/-- One row start and the actual first-exit argument of a column. -/
def addr (i : Fin (2^k)) (j : Fin N) : ℕ := 2^k + i.val + j.val

/-- A layout can use fewer dates, or any group width within the envelope.
No independence of its different first-exit masks is assumed. -/
structure Groups (k N : ℕ) (B C : Type) where
  base : Fin N → B
  member : C → Fin N → Prop
  date : C → ℕ
  col : C → Fin N
  bound : ∀ c, date c ≤ k-13
  unique : ∀ c d j, member c j → member d j → date c = date d → c = d
  offset : ∀ c j, member c j → ∃ b ≤ width k (date c),
    j.val = (col c).val + 2^(date c)*b

namespace Groups
variable (g : Groups k N B C)

def layout (L : ℕ) : Layout (Fin (2^k)) (Fin N) B C where
  base := g.base
  member := g.member
  marked i c := First L (g.date c) (addr i (g.col c))
  hit i c j := First L (g.date c) (addr i j)
  unique _i j c d hc h dmem hd := g.unique c d j hc dmem (first_unique h hd)

def lostAt (L t : ℕ) (i : Fin (2^k)) (j : Fin N) : Prop :=
  ∃ c, g.date c = t ∧ g.member c j ∧ (g.layout L).marked i c ∧ ¬ (g.layout L).keep i c

def rows (L t : ℕ) (j : Fin N) : Finset (Fin (2^k)) :=
  univ.filter fun i => g.lostAt L t i j

theorem lost_band {t : ℕ} {i : Fin (2^k)} {j : Fin N} {c : C}
    (hc : g.date c = t) (hj : g.member c j) (h : g.lostAt L t i j) :
    Band L t (width k t) (addr i (g.col c)) := by
  obtain ⟨d, hd, hm, hfirst, hno⟩ := h
  obtain rfl := g.unique c d j hj hm (hc.trans hd.symm)
  subst t
  change First L (g.date c) (addr i (g.col c)) at hfirst
  refine ⟨hfirst, ?_⟩
  intro last
  apply hno
  refine ⟨hfirst, ?_⟩
  intro a ha
  obtain ⟨b, hb, he⟩ := g.offset c a ha
  change First L (g.date c) (addr i a)
  rw [show addr i a = addr i (g.col c) + 2^(g.date c)*b by unfold addr; rw [he]; ring]
  exact two_endpoints hfirst last hb

theorem row_bound (hk : 14 ≤ k) (hn : 32*N ≤ 2^k) (hl : 3*2^k ≤ L)
    (t : ℕ) (j : Fin N) :
    (g.rows L t j).card ≤ (high t).card * width k t := by
  by_cases has : ∃ c, g.date c = t ∧ g.member c j
  · obtain ⟨c, hc, hj⟩ := has
    let start : Fin (2^k) → ℕ := fun i => addr i (g.col c)
    have hinj : Injective start := by
      intro a b hab
      dsimp [start, addr] at hab
      exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injective (g.rows L t j) hinj]
    apply band_card (L := L) (width_pos k t)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact g.lost_band hc hj (mem_filter.mp hi).2
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      have ht : t+1 ≤ k := by have h := g.bound c; omega
      have hp : (2:ℕ)^(t+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) ht
      rw [pow_succ] at hp
      dsimp [start, addr]
      have := (g.col c).isLt
      omega
  · have hempty : g.rows L t j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨c, hc, hj, _⟩ := (mem_filter.mp hi).2
      exact has ⟨c, hc, hj⟩
    simp [hempty]

theorem row_union (i : Fin (2^k)) (j : Fin N) (L : ℕ) :
    (if (g.layout L).lost i j then (1:ℤ) else 0) ≤
    ∑ t ∈ range (k+1), if g.lostAt L t i j then (1:ℤ) else 0 := by
  have hn (t : ℕ) (_ : t ∈ range (k+1)) :
      (0:ℤ) ≤ if g.lostAt L t i j then 1 else 0 := by split <;> decide
  split
  · rename_i h
    obtain ⟨c, hj, hm, hx⟩ := h
    have ht : g.date c ∈ range (k+1) := mem_range.mpr (by have := g.bound c; omega)
    have hc : g.lostAt L (g.date c) i j := ⟨c, rfl, hj, hm, hx⟩
    simpa only [ite_eq_left hc] using single_le_sum hn ht
  · exact sum_nonneg hn

theorem loss_bound (hk : 14 ≤ k) (hn : 32*N ≤ 2^k) (hl : 3*2^k ≤ L) :
    ((g.layout L).losses : ℝ) ≤ (N:ℝ) * (1280*(29/15:ℝ)^k) := by
  have h : (g.layout L).losses ≤
      (N:ℤ) * ((∑ t ∈ range (k+1), (high t).card * width k t : ℕ) : ℤ) := by
    unfold Layout.losses
    have hncol (v : ℤ) : (N : ℤ)*v = ∑ _ : Fin N, v := by simp
    rw [sum_comm, hncol]
    apply sum_le_sum
    intro j _
    apply le_trans (sum_le_sum fun i _ => g.row_union i j L)
    rw [sum_comm, Nat.cast_sum]
    apply sum_le_sum
    intro t _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast g.row_bound hk hn hl t j
  apply le_trans _ (mul_le_mul_of_nonneg_left (full_price k) (by positivity : (0:ℝ) ≤ N))
  exact_mod_cast h

/-- A bit table can use either exit value. The only label-specific
hypothesis concerns starts with an actual first exit at a used date. -/
theorem remove_even [Fintype B] [Fintype C]
    (hk : 14 ≤ k) (hn : 32*N ≤ 2^k) (hl : 3*2^k ≤ L)
    (f : ℕ → ℤ) (e : ℤ) (he : Bit e) (hf : ∀ x, Bit (f x))
    (exit : ∀ x t, t ≤ k-13 → First L t x → f x = e)
    (b : Fin (2^k) → B → ℤ) (p : Fin (2^k) → C → ℤ)
    (G E : Fin (2^k) → Fin N → ℤ)
    (hG : ∀ i j, 2 ∣ G i j)
    (fit : ∀ i j, f (addr i j) =
      (g.layout L).copied (g.layout L).marked b p i j + G i j + E i j) :
    let H : Fin (2^k) → Fin N → ℤ := fun i j => f (addr i j)
    let Z := (g.layout L).lift e b p
    (rational Z).rank ≤ Fintype.card B + Fintype.card C ∧
    (∀ i j, -1 ≤ H i j - Z i j ∧ H i j - Z i j ≤ 1) ∧
    (Layout.energy (H-Z) : ℝ) ≤ (Layout.energy E : ℝ) +
      1280*(2^k:ℝ)*N*(29/30:ℝ)^k := by
  let H : Fin (2^k) → Fin N → ℤ := fun i j => f (addr i j)
  obtain ⟨r, s, _, bound⟩ := (g.layout L).remove_even H G E e b p he (fun _ _ => hf _)
    (fun _ c _ _ h => exit _ _ (g.bound c) h) hG fit
  refine ⟨r, s, ?_⟩
  have hcast : (Layout.energy (H - (g.layout L).lift e b p) : ℝ) ≤
      (Layout.energy E : ℝ) + ((g.layout L).losses : ℝ) := by exact_mod_cast bound
  apply hcast.trans
  apply add_le_add_right
  apply (g.loss_bound hk hn hl).trans
  rw [show (29/15:ℝ) = 2*(29/30) by norm_num, mul_pow]
  exact le_of_eq (by ring)

end Groups

end
end CollatzConjecture.ATGFirstExitTrim

#print axioms CollatzConjecture.ATGFirstExitTrim.first_unique
#print axioms CollatzConjecture.ATGFirstExitTrim.period_mono
#print axioms CollatzConjecture.ATGFirstExitTrim.no_later
#print axioms CollatzConjecture.ATGFirstExitTrim.two_endpoints
#print axioms CollatzConjecture.ATGFirstExitTrim.high_of_first
#print axioms CollatzConjecture.ATGFirstExitTrim.band_separates
#print axioms CollatzConjecture.ATGFirstExitTrim.band_code_inj
#print axioms CollatzConjecture.ATGFirstExitTrim.band_card
#print axioms CollatzConjecture.ATGFirstExitTrim.high_card
#print axioms CollatzConjecture.ATGFirstExitTrim.width_pos
#print axioms CollatzConjecture.ATGFirstExitTrim.width_le
#print axioms CollatzConjecture.ATGFirstExitTrim.geometric
#print axioms CollatzConjecture.ATGFirstExitTrim.full_price
#print axioms CollatzConjecture.ATGFirstExitTrim.Groups.lost_band
#print axioms CollatzConjecture.ATGFirstExitTrim.Groups.row_bound
#print axioms CollatzConjecture.ATGFirstExitTrim.Groups.row_union
#print axioms CollatzConjecture.ATGFirstExitTrim.Groups.loss_bound
#print axioms CollatzConjecture.ATGFirstExitTrim.Groups.remove_even
