import Collatz.Community.Ledger.Row314FloorKeptPayment
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog

/-! # Called Floor atoms of the five cell-18 price-1 helpers: generic part (part lean-403cee9b5f1d)

For the helper `d` of each cell-18 class, an atom is a residue class of the helper parameter on
which `d` is `Row314FootCallerCheap.Called` identically:
- `d = value g.form t'` for a gate `g` of a `Paired f gs` book;
- `Foot (value f t')` via a `CompanionBook` gate `G`;
- `t'` is affine in the atom parameter.

`called_of` turns the numerical side conditions `WitOk` into `Called` for every parameter.
`not_raised_shift` propagates `¬ Raised` along slopes divisible by `9437184`.

For each class `K`:
- `floorB_K` is the clause-2 Floor of the buyer for **every** parameter, via one CompanionBook gate on
  the source row;
- `goodB_K` says the buyer is never Raised;
- `atom_K` assembles `Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L)` from a
  `Called` witness through `Row314FloorKeptPayment.cell18_classK_swapped_of_floor`. -/

namespace CollatzConjecture.Row314FloorAtomsCalled
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314LocalizedFootprints (LowDonors)
open Row314FootCallerCheap (Paired Called)

set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

/-- Numerical side conditions for a `Called` witness on the progression `a + s*t`. -/
def WitOk (f : Form) (g G : Gate) (a s : ℕ) : Prop :=
  0 < g.form.slope ∧ s % g.form.slope = 0 ∧ g.form.constant ≤ a ∧
  (a - g.form.constant) % g.form.slope = 0 ∧
  (f.slope * (s / g.form.slope)) % G.form.slope = 0 ∧
  (f.constant + f.slope * ((a - g.form.constant) / g.form.slope)) % G.form.slope =
    G.form.constant % G.form.slope

instance (f : Form) (g G : Gate) (a s : ℕ) : Decidable (WitOk f g G a s) := by
  unfold WitOk
  infer_instance

theorem called_of {f : Form} {gs : List Gate} (pair : Paired f gs) {g : Gate} (mem : g ∈ gs)
    {Gs : List Gate} (book : Row314FootRank.CompanionBook Gs) {G : Gate} (memG : G ∈ Gs)
    {a s : ℕ} (ok : WitOk f g G a s) (t : ℕ) : Called (a + s * t) := by
  obtain ⟨pos, h1, h2, h3, h4, h5⟩ := ok
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h1
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h3
  have dq : s / g.form.slope = q := by rw [hq]; exact Nat.mul_div_cancel_left q pos
  have dk : (a - g.form.constant) / g.form.slope = k := by rw [hk]; exact Nat.mul_div_cancel_left k pos
  rw [dq] at h4
  rw [dk] at h5
  obtain ⟨p, hp⟩ := Nat.dvd_of_mod_eq_zero h4
  refine ⟨f, gs, pair, g, mem, k + q * t, ⟨Gs, book, G, memG, ?_⟩, ?_⟩
  · have e : f.slope * (q * t) = G.form.slope * (p * t) := by
      rw [← Nat.mul_assoc, hp, Nat.mul_assoc]
    show (f.constant + f.slope * (k + q * t)) % G.form.slope = G.form.constant % G.form.slope
    rw [Nat.mul_add, e, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    exact h5
  · show a + s * t = g.form.constant + g.form.slope * (k + q * t)
    have ea : a = g.form.constant + g.form.slope * k := by omega
    rw [ea, hq, Nat.mul_add, Nat.mul_assoc]
    omega

theorem not_raised_shift {a s : ℕ} (hs : s % 9437184 = 0)
    (ha : ¬ Row314OwnThreeFourFive.Raised a) (t : ℕ) :
    ¬ Row314OwnThreeFourFive.Raised (a + s * t) := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hs
  rw [Nat.mul_assoc]
  generalize q * t = k
  unfold Row314OwnThreeFourFive.Raised at *
  omega

/-! ## Cell-18 class0 (`z = 0 + 8 w`) -/

def B0 (w : ℕ) : ℕ := 7888395046188220416 * (0 + 8 * w) + 3206462978931802930
def d0 (w : ℕ) : ℕ := 2196172075676256 * (0 + 8 * w) + 892696729155634

theorem d0_shift (r m t : ℕ) : d0 (r + 2^m * t) = d0 r + (17569376605410048 * 2^m) * t := by
  unfold d0
  ring

theorem floorB_0 (w : ℕ) : Row314StratifiedPrice.Floor LowDonors (B0 w) := by
  refine Or.inr (Or.inl ⟨38658166702013 + 760840571584512 * w, ?_, ?_⟩)
  · show B0 w = 82 + 288 * (127 + 288 * (38658166702013 + 760840571584512 * w))
    unfold B0
    omega
  · refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54,
      Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem _, ?_⟩
    show (82 + 288 * (226 + 512 * (38658166702013 + 760840571584512 * w))) % 13060694016 = 14031830674 % 13060694016
    have h : 82 + 288 * (226 + 512 * (38658166702013 + 760840571584512 * w)) = 14031830674 + 13060694016 * (436452964 + 8589934592 * w) := by
      omega
    rw [h]
    exact Nat.add_mul_mod_self_left _ _ _

theorem goodB_0 (w : ℕ) : ¬ Row314OwnThreeFourFive.Raised (B0 w) := by
  have e : B0 w = 3206462978931802930 + 63107160369505763328 * w := by unfold B0; omega
  rw [e]
  exact not_raised_shift (by decide) (by decide) w

theorem atom_0 {m r : ℕ} {f : Form} {gs : List Gate} (pair : Paired f gs) {g : Gate} (mem : g ∈ gs)
    {Gs : List Gate} (book : Row314FootRank.CompanionBook Gs) {G : Gate} (memG : G ∈ Gs)
    (ok : WitOk f g G (d0 r) (17569376605410048 * 2^m))
    (nr : ¬ Row314OwnThreeFourFive.Raised (d0 r)) (ms : (17569376605410048 * 2^m) % 9437184 = 0) (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B0 (r + 2^m * t)) := by
  have hc := called_of pair mem book memG ok t
  have hn := not_raised_shift ms nr t
  rw [← d0_shift] at hc hn
  exact Row314FloorKeptPayment.cell18_class0_swapped_of_floor L (r + 2^m * t) (floorB_0 _)
    (Or.inl (Or.inl hc)) (goodB_0 _) hn

/-! ## Cell-18 class1 (`z = 4 + 8 w`) -/

def B1 (w : ℕ) : ℕ := 212986666247081951232 * (4 + 8 * w) + 136736030290606801714
def d1 (w : ℕ) : ℕ := 59296646043258912 * (4 + 8 * w) + 38068054364006578

theorem d1_shift (r m t : ℕ) : d1 (r + 2^m * t) = d1 r + (474373168346071296 * 2^m) * t := by
  unfold d1
  ring

theorem floorB_1 (w : ℕ) : Row314StratifiedPrice.Floor LowDonors (B1 w) := by
  refine Or.inr (Or.inl ⟨11919882032201661 + 20542695432781824 * w, ?_, ?_⟩)
  · show B1 w = 82 + 288 * (127 + 288 * (11919882032201661 + 20542695432781824 * w))
    unfold B1
    omega
  · refine ⟨Row314FootRank.b6561_858, Row314FootRank.CompanionBook.of6561_858,
      Row314FootRank.b6561_858[12]'(by decide +kernel), List.getElem_mem _, ?_⟩
    show (82 + 288 * (226 + 512 * (11919882032201661 + 20542695432781824 * w))) % 5509980288 = 6230707858 % 5509980288
    have h : 82 + 288 * (226 + 512 * (11919882032201661 + 20542695432781824 * w)) = 6230707858 + 5509980288 * (318995356256 + 549755813888 * w) := by
      omega
    rw [h]
    exact Nat.add_mul_mod_self_left _ _ _

theorem goodB_1 (w : ℕ) : ¬ Row314OwnThreeFourFive.Raised (B1 w) := by
  have e : B1 w = 988682695278934606642 + 1703893329976655609856 * w := by unfold B1; omega
  rw [e]
  exact not_raised_shift (by decide) (by decide) w

theorem atom_1 {m r : ℕ} {f : Form} {gs : List Gate} (pair : Paired f gs) {g : Gate} (mem : g ∈ gs)
    {Gs : List Gate} (book : Row314FootRank.CompanionBook Gs) {G : Gate} (memG : G ∈ Gs)
    (ok : WitOk f g G (d1 r) (474373168346071296 * 2^m))
    (nr : ¬ Row314OwnThreeFourFive.Raised (d1 r)) (ms : (474373168346071296 * 2^m) % 9437184 = 0) (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B1 (r + 2^m * t)) := by
  have hc := called_of pair mem book memG ok t
  have hn := not_raised_shift ms nr t
  rw [← d1_shift] at hc hn
  exact Row314FloorKeptPayment.cell18_class1_swapped_of_floor L (r + 2^m * t) (floorB_1 _)
    (Or.inl (Or.inl hc)) (goodB_1 _) hn

/-! ## Cell-18 class2 (`z = 1 + 8 w`) -/

def B2 (w : ℕ) : ℕ := 638959998741245853696 * (1 + 8 * w) + 125405805408689046322
def d2 (w : ℕ) : ℕ := 177889938129776736 * (1 + 8 * w) + 34913658146385106

theorem d2_shift (r m t : ℕ) : d2 (r + 2^m * t) = d2 r + (1423119505038213888 * 2^m) * t := by
  unfold d2
  ring

theorem floorB_2 (w : ℕ) : Row314StratifiedPrice.Floor LowDonors (B2 w) := by
  refine Or.inr (Or.inl ⟨9215444205125565 + 61628086298345472 * w, ?_, ?_⟩)
  · show B2 w = 82 + 288 * (127 + 288 * (9215444205125565 + 61628086298345472 * w))
    unfold B2
    omega
  · refine ⟨Row314FootRank.b2187_674, Row314FootRank.CompanionBook.of2187_674,
      Row314FootRank.b2187_674[6]'(by decide +kernel), List.getElem_mem _, ?_⟩
    show (82 + 288 * (226 + 512 * (9215444205125565 + 61628086298345472 * w))) % 16529940864 = 21625767442 % 16529940864
    have h : 82 + 288 * (226 + 512 * (9215444205125565 + 61628086298345472 * w)) = 21625767442 + 16529940864 * (82206739387 + 549755813888 * w) := by
      omega
    rw [h]
    exact Nat.add_mul_mod_self_left _ _ _

theorem goodB_2 (w : ℕ) : ¬ Row314OwnThreeFourFive.Raised (B2 w) := by
  have e : B2 w = 764365804149934900018 + 5111679989929966829568 * w := by unfold B2; omega
  rw [e]
  exact not_raised_shift (by decide) (by decide) w

theorem atom_2 {m r : ℕ} {f : Form} {gs : List Gate} (pair : Paired f gs) {g : Gate} (mem : g ∈ gs)
    {Gs : List Gate} (book : Row314FootRank.CompanionBook Gs) {G : Gate} (memG : G ∈ Gs)
    (ok : WitOk f g G (d2 r) (1423119505038213888 * 2^m))
    (nr : ¬ Row314OwnThreeFourFive.Raised (d2 r)) (ms : (1423119505038213888 * 2^m) % 9437184 = 0) (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B2 (r + 2^m * t)) := by
  have hc := called_of pair mem book memG ok t
  have hn := not_raised_shift ms nr t
  rw [← d2_shift] at hc hn
  exact Row314FloorKeptPayment.cell18_class2_swapped_of_floor L (r + 2^m * t) (floorB_2 _)
    (Or.inl (Or.inl hc)) (goodB_2 _) hn

/-! ## Cell-18 class3 (`z = 2 + 8 w`) -/

def B3 (w : ℕ) : ℕ := 638959998741245853696 * (2 + 8 * w) + 255183835198101635890
def d3 (w : ℕ) : ℕ := 177889938129776736 * (2 + 8 * w) + 71044567335258994

theorem d3_shift (r m t : ℕ) : d3 (r + 2^m * t) = d3 r + (1423119505038213888 * 2^m) * t := by
  unfold d3
  ring

theorem floorB_3 (w : ℕ) : Row314StratifiedPrice.Floor LowDonors (B3 w) := by
  refine Or.inr (Or.inl ⟨18483601377804221 + 61628086298345472 * w, ?_, ?_⟩)
  · show B3 w = 82 + 288 * (127 + 288 * (18483601377804221 + 61628086298345472 * w))
    unfold B3
    omega
  · refine ⟨Row314FootRank.b243_203, Row314FootRank.CompanionBook.of243_203,
      Row314FootRank.b243_203[4]'(by decide +kernel), List.getElem_mem _, ?_⟩
    show (82 + 288 * (226 + 512 * (18483601377804221 + 61628086298345472 * w))) % 8264970432 = 15176431954 % 8264970432
    have h : 82 + 288 * (226 + 512 * (18483601377804221 + 61628086298345472 * w)) = 15176431954 + 8264970432 * (329767413831 + 1099511627776 * w) := by
      omega
    rw [h]
    exact Nat.add_mul_mod_self_left _ _ _

theorem goodB_3 (w : ℕ) : ¬ Row314OwnThreeFourFive.Raised (B3 w) := by
  have e : B3 w = 1533103832680593343282 + 5111679989929966829568 * w := by unfold B3; omega
  rw [e]
  exact not_raised_shift (by decide) (by decide) w

theorem atom_3 {m r : ℕ} {f : Form} {gs : List Gate} (pair : Paired f gs) {g : Gate} (mem : g ∈ gs)
    {Gs : List Gate} (book : Row314FootRank.CompanionBook Gs) {G : Gate} (memG : G ∈ Gs)
    (ok : WitOk f g G (d3 r) (1423119505038213888 * 2^m))
    (nr : ¬ Row314OwnThreeFourFive.Raised (d3 r)) (ms : (1423119505038213888 * 2^m) % 9437184 = 0) (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B3 (r + 2^m * t)) := by
  have hc := called_of pair mem book memG ok t
  have hn := not_raised_shift ms nr t
  rw [← d3_shift] at hc hn
  exact Row314FloorKeptPayment.cell18_class3_swapped_of_floor L (r + 2^m * t) (floorB_3 _)
    (Or.inl (Or.inl hc)) (goodB_3 _) hn

/-! ## Cell-18 class4 (`z = 7 + 8 w`) -/

def B4 (w : ℕ) : ℕ := 5750639988671212683264 * (7 + 8 * w) + 1120071561280085541682
def d4 (w : ℕ) : ℕ := 1601009443167990624 * (7 + 8 * w) + 311834013286526866

theorem d4_shift (r m t : ℕ) : d4 (r + 2^m * t) = d4 r + (12808075545343924992 * 2^m) * t := by
  unfold d4
  ring

theorem floorB_4 (w : ℕ) : Row314StratifiedPrice.Floor LowDonors (B4 w) := by
  refine Or.inr (Or.inl ⟨498825128785428413 + 554652776685109248 * w, ?_, ?_⟩)
  · show B4 w = 82 + 288 * (127 + 288 * (498825128785428413 + 554652776685109248 * w))
    unfold B4
    omega
  · refine ⟨Row314FootRank.b19683_12894, Row314FootRank.CompanionBook.of19683_12894,
      Row314FootRank.b19683_12894[7]'(by decide +kernel), List.getElem_mem _, ?_⟩
    show (82 + 288 * (226 + 512 * (498825128785428413 + 554652776685109248 * w))) % 297538935552 = 492454744210 % 297538935552
    have h : 82 + 288 * (226 + 512 * (498825128785428413 + 554652776685109248 * w)) = 492454744210 + 297538935552 * (247210530794 + 274877906944 * w) := by
      omega
    rw [h]
    exact Nat.add_mul_mod_self_left _ _ _

theorem goodB_4 (w : ℕ) : ¬ Row314OwnThreeFourFive.Raised (B4 w) := by
  have e : B4 w = 41374551481978574324530 + 46005119909369701466112 * w := by unfold B4; omega
  rw [e]
  exact not_raised_shift (by decide) (by decide) w

theorem atom_4 {m r : ℕ} {f : Form} {gs : List Gate} (pair : Paired f gs) {g : Gate} (mem : g ∈ gs)
    {Gs : List Gate} (book : Row314FootRank.CompanionBook Gs) {G : Gate} (memG : G ∈ Gs)
    (ok : WitOk f g G (d4 r) (12808075545343924992 * 2^m))
    (nr : ¬ Row314OwnThreeFourFive.Raised (d4 r)) (ms : (12808075545343924992 * 2^m) % 9437184 = 0) (L t : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (B4 (r + 2^m * t)) := by
  have hc := called_of pair mem book memG ok t
  have hn := not_raised_shift ms nr t
  rw [← d4_shift] at hc hn
  exact Row314FloorKeptPayment.cell18_class4_swapped_of_floor L (r + 2^m * t) (floorB_4 _)
    (Or.inl (Or.inl hc)) (goodB_4 _) hn

#print axioms called_of
#print axioms atom_0
end CollatzConjecture.Row314FloorAtomsCalled
