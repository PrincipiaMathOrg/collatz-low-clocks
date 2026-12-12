import Collatz.Community.Ledger.ThreeRow314OwnHeightTwoRank

/-! # Row 314 own height 1: the certificate framework

Row 314 is `B = 82 + 288 * h` with own clause `46 + 162 * h`, which is always even. Exact own
height 1 (`2 ∥ 46 + 162 * h`) is `h` even, i.e. `B = 82 + 576 * t`; with own heights 2..5 (and
`≥ 6`) already paid, this is the last slice of the row-314 own clause.

This file holds the dyadic gate framework for own height 1 and a dyadic coverage tree checker. The
147 leaves (periods 32..512) are in `ThreeRow314OwnHeightOneLeaves1`; one
dyadic tree proves every residue covered with `treeCovers`. Every gate helper is in `Cheap7`,
avoids `Height6`, `H224six`, and lies off row 314 altogether (`Safe1`: `9 c ≢ 2 mod 32`, which fails on
every row-314 form), and is at most `2^34` times the source.

Credit: the certificate framework is by the authors of `ThreeHeightSixGateCertificates`,
`ThreeHeightSixFullRank`, `ThreeRow224HeightSixRank` and `ThreeRow224HeightSixFullRank`. The
leaves were found by an exact two-sided meet search.
-/

namespace CollatzConjecture.ThreeRow314OwnHeightOneCertificates
open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Form value upper endpoint Avoids Height6 Gate connects Leaf)
open ThreeRow224HeightSixCertificates (H224six Safe' safe_at')
open ThreeRow314OwnHeightFiveCertificates (H314own5)
open ThreeRow314OwnHeightFourCertificates (H314own4)
open ThreeRow314OwnHeightThreeCertificates (H314own3)
open ThreeRow314OwnHeightTwoCertificates (H314own2)
open private endpoint_value upper_value mod_val avoids_at label endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- Exact own height 1 on row 314: `c % 288 = 82` and `2^1 ∥ 46 + 162 * (c / 288)`. -/
def H314own1 (c : ℕ) : Prop :=
  c % 288 = 82 ∧ 2 ^ 1 ∣ 46 + 162 * (c / 288) ∧ ¬ 2 ^ 2 ∣ 46 + 162 * (c / 288)

/-- `Safe'`, and on row 314 the helper also has own height 0 (`9 c ≢ 2 mod 32`), so in fact no
helper lies on row 314. -/
def Safe1 (f : Form) : Prop :=
  Safe' f ∧ (f.constant % 288 = 82 → Avoids (9 * f.constant) (9 * f.slope) 32 2)

instance (f : Form) : Decidable (Safe1 f) := by
  unfold Safe1
  infer_instance

theorem safe_at1 {f : Form} (safe : Safe1 f) (k : ℕ) :
    Cheap7 (value f k) ∧ ¬ H224six (value f k) ∧ ¬ Height6 (value f k) ∧
      ¬ H314own5 (value f k) ∧ ¬ H314own4 (value f k) ∧ ¬ H314own3 (value f k) ∧
      ¬ H314own2 (value f k) ∧ ¬ H314own1 (value f k) ∧
      value f k % 9 = 1 := by
  obtain ⟨s, extra⟩ := safe
  obtain ⟨cheap, n224, n6, _, unit⟩ := safe_at' s k
  let c := value f k
  have mul (x : ℕ) : x * c = x * f.constant + (x * f.slope) * k := by
    unfold c value
    ring
  have low : c % 288 = 82 → ¬ 2 ∣ 46 + 162 * (c / 288) := by
    rintro row ⟨u, hu⟩
    rcases s with ⟨start, stride, _⟩ | ⟨start, stride, _⟩ | ⟨start, stride, _⟩
    · have r := mod_val f k _ _ start stride
      change c % 288 = 244 at r
      omega
    · have r := mod_val f k _ _ start stride
      change c % 144 = 91 at r
      omega
    · have am := avoids_at (extra start) k
      rw [← mul 9] at am
      exact am (by omega)
  refine ⟨cheap, n224, n6, ?_, ?_, ?_, ?_, ?_, unit⟩
  · rintro ⟨row, ⟨u, hu⟩, _⟩
    exact low row ⟨16 * u, by change 46 + 162 * (c / 288) = 32 * u at hu; omega⟩
  · rintro ⟨row, ⟨u, hu⟩, _⟩
    exact low row ⟨8 * u, by change 46 + 162 * (c / 288) = 16 * u at hu; omega⟩
  · rintro ⟨row, ⟨u, hu⟩, _⟩
    exact low row ⟨4 * u, by change 46 + 162 * (c / 288) = 8 * u at hu; omega⟩
  · rintro ⟨row, ⟨u, hu⟩, _⟩
    exact low row ⟨2 * u, by change 46 + 162 * (c / 288) = 4 * u at hu; omega⟩
  · rintro ⟨row, hd, _⟩
    exact low row hd

def Gate.Valid1 (source : Form) (g : Gate) : Prop :=
  0 < g.form.constant ∧ 2 ^ g.clocks ∣ g.form.slope ∧ Safe1 g.form ∧
    g.form.constant ≤ 2 ^ 34 * source.constant ∧ g.form.slope ≤ 2 ^ 34 * source.slope

instance (source : Form) (g : Gate) : Decidable (Gate.Valid1 source g) := by
  unfold Gate.Valid1
  infer_instance

private theorem gate_sound1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : Gate.Valid1 source g) (k : ℕ)
    (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → ¬ H314own4 n → ¬ H314own3 n → ¬ H314own2 n → ¬ H314own1 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value source k → (P n ↔ P (9 * n - 1))) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨pos, precise, safe, base, step⟩ := ok
  obtain ⟨cheap, no224, no6, no5, no4, no3, no2, no1, unit⟩ := safe_at1 safe k
  have bound : value g.form k ≤ 2 ^ 34 * value source k := calc
    _ ≤ 2 ^ 34 * source.constant + (2 ^ 34 * source.slope) * k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value; ring
  have pay := buy (value g.form k) cheap no224 no6 no5 no4 no3 no2 no1 (by unfold value; omega) unit bound
  obtain ⟨low, high⟩ := endpoints_labels inv (k := k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using same
  · simpa [Gate.entry, Gate.exit, h] using same.symm

private theorem connects_sound1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (Gate.Valid1 source g)) = true) (path : connects x gs y = true)
    (k : ℕ) (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → ¬ H314own4 n → ¬ H314own3 n → ¬ H314own2 n → ¬ H314own1 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value source k → (P n ↔ P (9 * n - 1))) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x = y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨e, next⟩ := Bool.and_eq_true_iff.mp path
    have eq : x = g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate_sound1 inv (of_decide_eq_true first) k buy).trans (ih rest next)

/-- Source form for row 314 own height 1: `B = 82 + 576 * (seed + period * v)`. -/
def Leaf.source1 (l : Leaf) : Form := ⟨82 + 576 * l.seed, 576 * l.period⟩

def Leaf.Valid1 (l : Leaf) : Prop :=
  2 ^ l.clocks ∣ (Leaf.source1 l).slope ∧
  (l.gates.all fun g => decide (Gate.Valid1 (Leaf.source1 l) g)) = true ∧
  connects (endpoint (Leaf.source1 l) l.clocks) l.gates
    (endpoint (upper (Leaf.source1 l)) l.clocks) = true

instance (l : Leaf) : Decidable (Leaf.Valid1 l) := by
  unfold Leaf.Valid1
  infer_instance

theorem Leaf.sound1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : Leaf.Valid1 l) (v : ℕ)
    (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → ¬ H314own4 n → ¬ H314own3 n → ¬ H314own2 n → ¬ H314own1 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value (Leaf.source1 l) v → (P n ↔ P (9 * n - 1))) :
    P (value (Leaf.source1 l) v) ↔ P (9 * value (Leaf.source1 l) v - 1) := by
  obtain ⟨precise, checked, path⟩ := valid
  have hpos : 0 < (Leaf.source1 l).constant := by
    change 0 < 82 + 576 * l.seed; omega
  obtain ⟨left, right⟩ := endpoints_labels inv (k := v) hpos precise
  exact left.trans ((connects_sound1 inv checked path v buy).trans right.symm)

/-! ## Dyadic coverage trees

`treeCovers L f s p` walks the dyadic tree below the class `t ≡ s mod p` (at most `f` levels),
stopping at a class that is exactly some leaf's class. -/

def hitsAt (L : List Leaf) (s p : ℕ) : Bool :=
  L.any (fun l => l.seed == s && l.period == p)

def treeCovers (L : List Leaf) : ℕ → ℕ → ℕ → Bool
  | 0, s, p => hitsAt L s p
  | f + 1, s, p => hitsAt L s p || (treeCovers L f s (2 * p) && treeCovers L f (s + p) (2 * p))

private theorem hitsAt_sound {L : List Leaf} {s p : ℕ} (h : hitsAt L s p = true) (t : ℕ)
    (ht : t % p = s) : ∃ l ∈ L, t % l.period = l.seed := by
  obtain ⟨l, mem, e⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  exact ⟨l, mem, by rw [e.1, e.2]; exact ht⟩

private theorem mod_split {t s p : ℕ} (hp : 0 < p) (ht : t % p = s) :
    t % (2 * p) = s ∨ t % (2 * p) = s + p := by
  have h1 : t % (2 * p) % p = t % p := Nat.mod_mod_of_dvd t (Dvd.intro_left 2 rfl)
  have h2 : t % (2 * p) < 2 * p := Nat.mod_lt t (by omega)
  have h3 := Nat.div_add_mod (t % (2 * p)) p
  have h4 : t % (2 * p) / p < 2 := Nat.div_lt_of_lt_mul (by omega)
  generalize t % (2 * p) / p = q at h3 h4
  rw [h1, ht] at h3
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega

theorem treeCovers_sound (L : List Leaf) (f : ℕ) :
    ∀ s p, 0 < p → treeCovers L f s p = true →
      ∀ t, t % p = s → ∃ l ∈ L, t % l.period = l.seed := by
  induction f with
  | zero => intro s p _ h t ht; exact hitsAt_sound h t ht
  | succ f ih =>
    intro s p hp h t ht
    simp only [treeCovers, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact hitsAt_sound h t ht
    · rcases mod_split hp ht with k | k
      · exact ih s (2 * p) (by omega) h1 t k
      · exact ih (s + p) (2 * p) (by omega) h2 t k

#print axioms safe_at1
#print axioms Leaf.sound1
#print axioms treeCovers_sound
end CollatzConjecture.ThreeRow314OwnHeightOneCertificates
