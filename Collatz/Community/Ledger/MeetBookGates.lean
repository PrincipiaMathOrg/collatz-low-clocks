import Collatz.Community.Ledger.Row303HeightFourMeetBook

/-!
Shared kernel for meet books at the base level of `ThreeHeightSixRank.W`.
A caller `B` whose price is `W B = κ * B` may use the agreement `P c ↔ P (9 c - 1)` at a helper
site `c` when the site is uniformly one of
* a row-303 height-4 number (price `81 c`),
* a row-224 number of height at most 7 (price `4617 c` off the class `c / 288 ≡ 9 (mod 12)`,
  and at most `7296 c` in general),
* a row-314 cheap number with `c / 288 ≢ 3 (mod 4)` (price `2^44 * 57 * 243 * c`),
and its price is below `κ * B` on the whole cell. Exact prices for the row-224 and row-314 sites
are proved here; a leaf is a cell `k ≡ seed (mod period)` with a gate word joining the forward
orbits of `B` and `9 B - 1`.
-/

namespace CollatzConjecture.MeetBookGates

open TriplingNineStackedThree
open ThreeHeightSixGateCertificates
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7)
open Row303HeightFourMeetBook (price303 price224)
open private endpoints_labels mod_val from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Exact price of a row-224 number of height at most 7 off the class `b / 288 ≡ 9 (mod 12)`. -/
theorem price224_exact (b : ℕ) (row : b % 288 = 244) (cheap : Cheap7 b)
    (plain : (b / 288) % 12 ≠ 9) : ThreeHeightSixRank.W b = 4617 * b := by
  rcases cheap with ⟨r, h8⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
  · have nh6 : ¬Height6 b := by
      rintro ⟨bad, _⟩
      omega
    have d13 : ¬2^13 ∣ 56 + 72 * (b / 288) := by omega
    have d21 : ¬2^21 ∣ b - 20 := by omega
    have e6 : ThreeHeightSixRank.W b = ThreeCompanionSevenRank.W b :=
      if_pos ⟨Or.inl ⟨r, h8⟩, nh6⟩
    have e7 : ThreeCompanionSevenRank.W b = ThreeDeepShiftRank.W b :=
      if_pos (Or.inl ⟨r, h8⟩)
    have e8 : ThreeDeepShiftRank.W b = ThreeAllRowsDropRank.W b :=
      if_pos (Or.inl ⟨r, h8⟩)
    have e9 : ThreeAllRowsDropRank.W b = ThreeHeightFourNineRank.W b :=
      if_pos (Or.inl ⟨r, d13⟩)
    have e10 : ThreeHeightFourNineRank.W b = ThreeHeightFourTransferRank.W b :=
      if_pos (Or.inl ⟨r, d21⟩)
    have e11 : ThreeHeightFourTransferRank.W b = 57 * ThreeSharedEndpointRank.W b :=
      if_neg (by rintro ⟨bad, _⟩; omega)
    have e12 : ThreeSharedEndpointRank.W b = 81 * b := by
      obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
      unfold ThreeSharedEndpointRank.W
      split
      · rename_i h
        rcases h with h | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (Or.inl (by omega)) h
        · omega
        · omega
        · omega
      · split
        · rename_i h
          omega
        · rw [residueRank_224]
          split <;> omega
    have total : ThreeHeightSixRank.W b = 57 * (81 * b) := by
      rw [e6, e7, e8, e9, e10, e11, e12]
    omega
  · omega
  · omega

/-- Exact price of a cheap row-314 number with `b / 288 ≢ 3 (mod 4)`. -/
theorem price314_exact (b : ℕ) (row : b % 288 = 82) (cheap : Cheap7 b)
    (plain : (b / 288) % 4 ≠ 3) : ThreeHeightSixRank.W b = 243669368901206016 * b := by
  rcases cheap with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨r, own, comp, seed⟩
  · omega
  · omega
  · have nh6 : ¬Height6 b := by
      rintro ⟨bad, _⟩
      omega
    have comp8 : ¬2^8 ∣ 56 + 216 * (b / 288) := by omega
    have plainMark : b % 9437184 ≠ 6010930 := by omega
    have e6 : ThreeHeightSixRank.W b = ThreeCompanionSevenRank.W b :=
      if_pos ⟨Or.inr (Or.inr ⟨r, own, comp, seed⟩), nh6⟩
    have e7 : ThreeCompanionSevenRank.W b = ThreeDeepShiftRank.W b :=
      if_pos (Or.inr (Or.inr ⟨r, own, comp, seed⟩))
    have e8 : ThreeDeepShiftRank.W b = ThreeAllRowsDropRank.W b :=
      if_pos (Or.inr (Or.inr ⟨r, own, comp8, seed⟩))
    have e9 : ThreeAllRowsDropRank.W b = 16777216 * ThreeHeightFourNineRank.W b :=
      if_neg (by
        rintro (⟨bad, _⟩ | ⟨bad, _⟩ | bad)
        · omega
        · omega
        · exact plainMark bad)
    have e10 : ThreeHeightFourNineRank.W b = 1048576 * ThreeHeightFourTransferRank.W b :=
      if_neg (by
        rintro (⟨bad, _⟩ | ⟨bad, _⟩ | bad)
        · omega
        · omega
        · exact plainMark bad)
    have e11 : ThreeHeightFourTransferRank.W b = 57 * ThreeSharedEndpointRank.W b :=
      if_neg (by rintro ⟨bad, _⟩; omega)
    have e12 : ThreeSharedEndpointRank.W b = 243 * b := by
      obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
      unfold ThreeSharedEndpointRank.W
      split
      · rename_i c
        rcases c with c | ⟨c, _⟩ | ⟨c, _⟩ | ⟨_, c⟩
        · exact absurd (Or.inr (Or.inr (by omega))) c
        · omega
        · omega
        · omega
      · split
        · rename_i c
          omega
        · rw [residueRank_314]
          split <;> omega
    have total : ThreeHeightSixRank.W b = 16777216 * (1048576 * (57 * (243 * b))) := by
      rw [e6, e7, e8, e9, e10, e11, e12]
    omega

/-- A helper gate whose site is uniformly priced below a caller of price `κ * B`. -/
def GoodGate (κ : ℕ) (source : Form) (g : Gate) : Prop :=
  0 < g.form.constant ∧ 2^g.clocks ∣ g.form.slope ∧ Safe g.form ∧ g.form.slope % 288 = 0 ∧
    ((g.form.constant % 288 = 91 ∧ 81 * g.form.constant < κ * source.constant ∧
        81 * g.form.slope ≤ κ * source.slope) ∨
      (g.form.constant % 288 = 244 ∧ g.form.slope % 3456 = 0 ∧
        g.form.constant % 3456 ≠ 2836 ∧ 4617 * g.form.constant < κ * source.constant ∧
        4617 * g.form.slope ≤ κ * source.slope) ∨
      (g.form.constant % 288 = 244 ∧ 7296 * g.form.constant < κ * source.constant ∧
        7296 * g.form.slope ≤ κ * source.slope) ∨
      (g.form.constant % 288 = 82 ∧ g.form.slope % 1152 = 0 ∧
        g.form.constant % 1152 ≠ 946 ∧
        243669368901206016 * g.form.constant < κ * source.constant ∧
        243669368901206016 * g.form.slope ≤ κ * source.slope))

instance (κ : ℕ) (source : Form) (g : Gate) : Decidable (GoodGate κ source g) := by
  unfold GoodGate
  infer_instance

private theorem scale_lt {m κ c s C S : ℕ} (u : ℕ) (hc : m * c < κ * C) (hs : m * s ≤ κ * S) :
    m * (c + s * u) < κ * (C + S * u) := by
  have e1 : m * (c + s * u) = m * c + (m * s) * u := by ring
  have e2 : κ * (C + S * u) = κ * C + (κ * S) * u := by ring
  rw [e1, e2]
  exact Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right u hs)

theorem gate_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {κ : ℕ} {source : Form} {g : Gate} (ok : GoodGate κ source g) (u : ℕ)
    (caller : ThreeHeightSixRank.W (value source u) = κ * value source u)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (value source u)) :
    P (value g.entry u) ↔ P (value g.exit u) := by
  obtain ⟨pos, precise, safe, fixed, kind⟩ := ok
  obtain ⟨cheapSite, _, unit⟩ := safe_at safe u
  have lt : ThreeHeightSixRank.W (value g.form u) < ThreeHeightSixRank.W (value source u) := by
    rw [caller]
    rcases kind with ⟨r, c, s⟩ | ⟨r, flat, off, c, s⟩ | ⟨r, c, s⟩ | ⟨r, flat, off, c, s⟩
    · rw [price303 _ (mod_val g.form u _ _ r fixed) cheapSite]
      exact scale_lt u c s
    · have rowv : value g.form u % 288 = 244 := mod_val g.form u _ _ r fixed
      have cls : value g.form u % 3456 = g.form.constant % 3456 :=
        mod_val g.form u _ _ rfl flat
      have plain : (value g.form u / 288) % 12 ≠ 9 := by omega
      rw [price224_exact _ rowv cheapSite plain]
      exact scale_lt u c s
    · have fee := price224 _ (mod_val g.form u _ _ r fixed) cheapSite
      have top : 7296 * value g.form u < κ * value source u := scale_lt u c s
      exact lt_of_le_of_lt fee top
    · have rowv : value g.form u % 288 = 82 := mod_val g.form u _ _ r fixed
      have cls : value g.form u % 1152 = g.form.constant % 1152 :=
        mod_val g.form u _ _ rfl flat
      have plain : (value g.form u / 288) % 4 ≠ 3 := by omega
      rw [price314_exact _ rowv cheapSite plain]
      exact scale_lt u c s
  have pay := below (value g.form u) (by unfold value; omega) unit lt
  obtain ⟨low, high⟩ := endpoints_labels inv (k:=u) pos precise
  have forward := low.symm.trans (pay.trans high)
  cases direction : g.backwards
  · simpa [Gate.entry, Gate.exit, direction] using forward
  · simpa [Gate.entry, Gate.exit, direction] using forward.symm

theorem path_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {κ : ℕ} {source : Form} {path : List Gate} {a b : Form}
    (fees : path.all (fun g => decide (GoodGate κ source g)) = true)
    (valid : connects a path b = true) (u : ℕ)
    (caller : ThreeHeightSixRank.W (value source u) = κ * value source u)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (value source u)) :
    P (value a u) ↔ P (value b u) := by
  induction path generalizing a with
  | nil =>
    rw [show a = b from of_decide_eq_true valid]
  | cons g tail ih =>
    have ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp fees
    have ⟨first, next⟩ := Bool.and_eq_true_iff.mp valid
    rw [show a = g.entry from of_decide_eq_true first]
    exact (gate_sound inv (of_decide_eq_true ok) u caller below).trans (ih rest next)

/-- A cell `k ≡ seed (mod period)` with its gate word. -/
structure Leaf where
  seed : ℕ
  period : ℕ
  clock : ℕ
  gates : List Gate

def Leaf.source (e0 : ℕ) (l : Leaf) : Form := ⟨e0 + 288 * l.seed, 288 * l.period⟩

def Leaf.Valid (κ e0 : ℕ) (l : Leaf) : Prop :=
  2^l.clock ∣ (l.source e0).slope ∧
    l.gates.all (fun g => decide (GoodGate κ (l.source e0) g)) = true ∧
    connects (endpoint (l.source e0) l.clock) l.gates
      (endpoint (upper (l.source e0)) l.clock) = true

instance (κ e0 : ℕ) (l : Leaf) : Decidable (l.Valid κ e0) := by
  unfold Leaf.Valid
  infer_instance

theorem leaf_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {κ e0 : ℕ} (base : 0 < e0) {l : Leaf} (valid : l.Valid κ e0) {k : ℕ}
    (phase : k % l.period = l.seed)
    (caller : ThreeHeightSixRank.W (e0 + 288 * k) = κ * (e0 + 288 * k))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (e0 + 288 * k)) :
    P (e0 + 288 * k) ↔ P (9 * (e0 + 288 * k) - 1) := by
  obtain ⟨precision, fees, path⟩ := valid
  let u := k / l.period
  have split : k = l.seed + l.period * u := by
    simpa only [phase, u] using (Nat.mod_add_div k l.period).symm
  have price : e0 + 288 * k = value (l.source e0) u := calc
    _ = e0 + 288 * (l.seed + l.period * u) := congrArg (fun j : ℕ => e0 + 288 * j) split
    _ = _ := by unfold value Leaf.source; ring
  rw [price] at below caller ⊢
  have pos : 0 < (l.source e0).constant := by change 0 < e0 + 288 * l.seed; omega
  obtain ⟨low, high⟩ := endpoints_labels inv (k:=u) pos precision
  exact low.trans ((path_sound inv fees path u caller below).trans high.symm)

/-- Row 224, height 3: `W B = 4617 B` for `B = 244 + 288 k`, `k` even. -/
theorem caller224 (k : ℕ) (even : k % 2 = 0) :
    ThreeHeightSixRank.W (244 + 288 * k) = 4617 * (244 + 288 * k) :=
  price224_exact _ (by omega) (Or.inl ⟨by omega, by omega⟩) (by omega)

/-- Row 314, own height 1 and companion height 3: `W B = 2^44 * 57 * 243 * B` for
`B = 82 + 288 k`, `k` even and positive. -/
theorem caller314 (k : ℕ) (even : k % 2 = 0) (pos : 0 < k) :
    ThreeHeightSixRank.W (82 + 288 * k) = 243669368901206016 * (82 + 288 * k) :=
  price314_exact _ (by omega) (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))
    (by omega)

#print axioms leaf_sound
#print axioms caller224
#print axioms caller314
end CollatzConjecture.MeetBookGates
