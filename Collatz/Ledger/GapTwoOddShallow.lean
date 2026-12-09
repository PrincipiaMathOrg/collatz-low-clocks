import Collatz.Ledger.EvenTriplingReduction
import Collatz.Ledger.GapTwoRationalRestart

/-! The one-odd-step tripling comparison follows from the odd gap-two
comparisons at dyadic depths one and two. -/

namespace CollatzConjecture

open Function

private abbrev OddShallowAgreement (P : ℕ → Prop) :=
  ∀ z : ℕ, z % 3 = 2 → z % 2 = 1 → ¬ 8 ∣ z + 1 → (P z ↔ P (9 * z + 2))

private theorem oddShallow_at_iterate {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem oddShallow_of_iterate {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {n x y : ℕ}
    (h : shortcutStep^[n] x = y) : P x ↔ P y :=
  h ▸ oddShallow_at_iterate hp n x

private structure AffineState where
  origin : ℕ
  slope : ℕ

private def AffineState.eval (s : AffineState) (k : ℕ) := s.origin + s.slope * k

private def AffineState.companion (s : AffineState) : AffineState :=
  ⟨9 * s.origin + 2, 9 * s.slope⟩

private theorem AffineState.companion_eval (s : AffineState) (k : ℕ) :
    s.companion.eval k = 9 * s.eval k + 2 := by
  unfold AffineState.companion AffineState.eval
  ring

private def AffineState.admissible (s : AffineState) : Bool :=
  decide (s.origin % 3 = 2 ∧ s.origin % 2 = 1 ∧ (s.origin + 1) % 8 ≠ 0 ∧ 24 ∣ s.slope)

private def AffineState.common (a b : AffineState) (i j : ℕ) : Bool :=
  decide (2 ^ i ∣ a.slope ∧ 2 ^ j ∣ b.slope ∧
    shortcutStep^[i] a.origin = shortcutStep^[j] b.origin ∧
    shortcutSlope i a.origin * (a.slope / 2 ^ i) =
      shortcutSlope j b.origin * (b.slope / 2 ^ j))

private theorem AffineState.iterate_eval (a : AffineState) (i k : ℕ)
    (hd : 2 ^ i ∣ a.slope) :
    shortcutStep^[i] (a.eval k) =
      shortcutStep^[i] a.origin + (shortcutSlope i a.origin * (a.slope / 2 ^ i)) * k := by
  obtain ⟨v, hv⟩ := hd
  have hs : a.eval k = a.origin + 2 ^ i * (a.slope / 2 ^ i * k) := by
    rw [AffineState.eval, hv, Nat.mul_div_cancel_left _ (by positivity : 0 < (2 : ℕ) ^ i)]
    ring
  rw [hs, shortcutIterate_add_pow, mul_assoc]

private theorem AffineState.common_iterate {a b : AffineState} {i j : ℕ}
    (h : a.common b i j = true) (k : ℕ) :
    shortcutStep^[i] (a.eval k) = shortcutStep^[j] (b.eval k) := by
  have hc : 2 ^ i ∣ a.slope ∧ 2 ^ j ∣ b.slope ∧
      shortcutStep^[i] a.origin = shortcutStep^[j] b.origin ∧
      shortcutSlope i a.origin * (a.slope / 2 ^ i) =
        shortcutSlope j b.origin * (b.slope / 2 ^ j) := of_decide_eq_true h
  obtain ⟨ha, hb, horigin, hslope⟩ := hc
  rw [a.iterate_eval i k ha, b.iterate_eval j k hb, horigin, hslope]

private theorem AffineState.common_label {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {a b : AffineState} {i j : ℕ}
    (h : a.common b i j = true) (k : ℕ) : P (a.eval k) ↔ P (b.eval k) :=
  (oddShallow_of_iterate hp (AffineState.common_iterate h k)).trans
    (oddShallow_at_iterate hp j _).symm

private theorem AffineState.admissible_label {P : ℕ → Prop} (hodd : OddShallowAgreement P)
    {s : AffineState} (h : s.admissible = true) (k : ℕ) :
    P (s.eval k) ↔ P (s.companion.eval k) := by
  have hc : s.origin % 3 = 2 ∧ s.origin % 2 = 1 ∧ (s.origin + 1) % 8 ≠ 0 ∧
      24 ∣ s.slope := of_decide_eq_true h
  obtain ⟨h3, h2, h8, w, hw⟩ := hc
  have he : s.eval k = s.origin + 24 * (w * k) := by
    rw [AffineState.eval, hw, mul_assoc]
  rw [s.companion_eval]
  apply hodd
  · rw [he]; omega
  · rw [he]; omega
  · rw [Nat.dvd_iff_mod_eq_zero, he]; omega

private structure ComparisonLink where
  source : AffineState
  reverse : Bool
  fromClock : ℕ
  entryClock : ℕ

private def ComparisonLink.entry (x : ComparisonLink) : AffineState :=
  if x.reverse then x.source.companion else x.source

private def ComparisonLink.exit (x : ComparisonLink) : AffineState :=
  if x.reverse then x.source else x.source.companion

private theorem ComparisonLink.label {P : ℕ → Prop} {x : ComparisonLink} (k : ℕ)
    (h : P (x.source.eval k) ↔ P (x.source.companion.eval k)) :
    P (x.entry.eval k) ↔ P (x.exit.eval k) := by
  cases hd : x.reverse
  · simpa [ComparisonLink.entry, ComparisonLink.exit, hd] using h
  · simpa [ComparisonLink.entry, ComparisonLink.exit, hd] using h.symm

private def checkChainWith (allowed : AffineState → Bool) (target : AffineState) (finish : ℕ × ℕ) :
    List ComparisonLink → AffineState → Bool
  | [], start => start.common target finish.1 finish.2
  | link :: links, start =>
      (start.common link.entry link.fromClock link.entryClock && allowed link.source) &&
        checkChainWith allowed target finish links link.exit

private abbrev checkChain := checkChainWith AffineState.admissible

private theorem chain_label_with {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {allowed : AffineState → Bool} {target : AffineState} {finish : ℕ × ℕ}
    {links : List ComparisonLink} {start : AffineState}
    (hc : checkChainWith allowed target finish links start = true) (k : ℕ)
    (hl : ∀ s, allowed s = true → (P (s.eval k) ↔ P (s.companion.eval k))) :
    P (start.eval k) ↔ P (target.eval k) := by
  induction links generalizing start with
  | nil => exact AffineState.common_label hp hc k
  | cons link rest ih =>
    change ((_ && _) && _) = true at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hmeet, hcmp⟩, hrest⟩ := hc
    exact (AffineState.common_label hp hmeet k).trans
      ((ComparisonLink.label k (hl _ hcmp)).trans (ih hrest))

private theorem chain_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hodd : OddShallowAgreement P) {target : AffineState} {finish : ℕ × ℕ}
    {links : List ComparisonLink} {start : AffineState}
    (hc : checkChain target finish links start = true) (k : ℕ) :
    P (start.eval k) ↔ P (target.eval k) :=
  chain_label_with hp hc k (fun _ hs => AffineState.admissible_label hodd hs k)

private structure ComparisonProgression where
  depth : ℕ
  modulus : ℕ
  residue : ℕ
  links : List ComparisonLink
  finish : ℕ × ℕ

private def ComparisonProgression.unit (r : ComparisonProgression) : AffineState :=
  ⟨r.residue, r.modulus⟩

private def ComparisonProgression.phase (r : ComparisonProgression) : AffineState :=
  ⟨3 ^ (r.depth + 2) * r.residue - 1, 3 ^ (r.depth + 2) * r.modulus⟩

private def ComparisonProgression.valid (r : ComparisonProgression) : Bool :=
  decide (r.modulus ∣ 972 ∧ 0 < r.residue) && checkChain r.unit r.finish r.links r.phase

private def ComparisonProgression.fits (h u : ℕ) (r : ComparisonProgression) : Bool :=
  decide (r.depth = h ∧ u % r.modulus = r.residue)

/- Each row fixes a progression for the odd factor of the original base.
A link gives the two clocks for meeting the entry arm of its odd comparison. -/
private def shallowProgressions : List ComparisonProgression := [
  ⟨0, 324, 1, [
    ⟨⟨5, 1944⟩, false, 0, 1⟩,
    ⟨⟨65, 24576⟩, true, 0, 10⟩,
    ⟨⟨11, 3888⟩, false, 9, 0⟩,
    ⟨⟨35, 12288⟩, true, 0, 8⟩], (10, 0)⟩,
  ⟨0, 324, 109, [
    ⟨⟨4121, 12288⟩, true, 2, 12⟩,
    ⟨⟨515, 1536⟩, true, 3, 0⟩], (7, 0)⟩,
  ⟨0, 324, 217, [
    ⟨⟨16451, 24576⟩, true, 0, 11⟩,
    ⟨⟨32915, 49152⟩, true, 13, 14⟩,
    ⟨⟨1157, 1728⟩, true, 8, 0⟩], (4, 0)⟩,
  ⟨0, 108, 37, [
    ⟨⟨1049, 3072⟩, true, 0, 8⟩,
    ⟨⟨131, 384⟩, true, 3, 0⟩], (5, 0)⟩,
  ⟨0, 324, 181, [
    ⟨⟨857, 1536⟩, true, 0, 7⟩], (7, 0)⟩,
  ⟨0, 324, 289, [
    ⟨⟨1733, 1944⟩, false, 0, 1⟩,
    ⟨⟨10955, 12288⟩, true, 0, 9⟩,
    ⟨⟨3467, 3888⟩, false, 8, 0⟩,
    ⟨⟨4109, 4608⟩, true, 0, 5⟩], (7, 0)⟩,
  ⟨0, 972, 73, [
    ⟨⟨3107, 41472⟩, false, 0, 7⟩,
    ⟨⟨1841, 24576⟩, true, 0, 4⟩], (11, 0)⟩,
  ⟨0, 972, 397, [
    ⟨⟨40139, 98304⟩, true, 0, 13⟩,
    ⟨⟨4763, 11664⟩, false, 11, 0⟩,
    ⟨⟨5645, 13824⟩, true, 0, 5⟩], (7, 0)⟩,
  ⟨0, 972, 721, [
    ⟨⟨18221, 24576⟩, true, 2, 13⟩], (11, 0)⟩,
  ⟨0, 108, 55, [
    ⟨⟨659, 1296⟩, false, 2, 4⟩,
    ⟨⟨2400269, 4718592⟩, false, 1, 16⟩,
    ⟨⟨3125, 6144⟩, true, 17, 9⟩], (9, 0)⟩,
  ⟨0, 108, 91, [
    ⟨⟨323, 384⟩, true, 2, 7⟩], (5, 0)⟩,
  ⟨0, 108, 19, [
    ⟨⟨227, 1296⟩, false, 2, 4⟩,
    ⟨⟨269, 1536⟩, true, 0, 5⟩], (7, 0)⟩,
  ⟨1, 36, 5, [
    ⟨⟨269, 1944⟩, false, 2, 3⟩,
    ⟨⟨425, 3072⟩, true, 0, 7⟩,
    ⟨⟨53, 384⟩, true, 3, 0⟩], (5, 0)⟩,
  ⟨1, 36, 23, [
    ⟨⟨2939, 4608⟩, true, 0, 7⟩,
    ⟨⟨125453, 196608⟩, true, 7, 14⟩,
    ⟨⟨1241, 1944⟩, false, 13, 0⟩,
    ⟨⟨1961, 3072⟩, true, 0, 7⟩,
    ⟨⟨245, 384⟩, true, 3, 0⟩], (5, 0)⟩,
  ⟨2, 36, 25, [
    ⟨⟨1349, 1944⟩, false, 0, 1⟩,
    ⟨⟨272909, 393216⟩, true, 0, 14⟩,
    ⟨⟨2699, 3888⟩, false, 13, 0⟩,
    ⟨⟨4265, 6144⟩, true, 0, 7⟩,
    ⟨⟨533, 768⟩, true, 3, 0⟩], (6, 0)⟩,
  ⟨2, 36, 7, [
    ⟨⟨755, 3888⟩, false, 2, 4⟩,
    ⟨⟨1193, 6144⟩, true, 0, 7⟩,
    ⟨⟨149, 768⟩, true, 3, 0⟩], (6, 0)⟩,
  ⟨3, 36, 17, [
    ⟨⟨5507, 11664⟩, false, 2, 4⟩,
    ⟨⟨11603, 24576⟩, true, 0, 9⟩,
    ⟨⟨725, 1536⟩, true, 4, 0⟩], (7, 0)⟩,
  ⟨3, 36, 35, [
    ⟨⟨107507, 110592⟩, true, 0, 10⟩,
    ⟨⟨11945, 12288⟩, true, 0, 0⟩,
    ⟨⟨1493, 1536⟩, true, 3, 0⟩], (7, 0)⟩,
  ⟨4, 36, 13, [
    ⟨⟨6317, 17496⟩, false, 0, 1⟩,
    ⟨⟨8873, 24576⟩, true, 0, 10⟩,
    ⟨⟨1109, 3072⟩, true, 3, 0⟩], (8, 0)⟩,
  ⟨4, 36, 31, [
    ⟨⟨15065, 17496⟩, false, 0, 1⟩,
    ⟨⟨21161, 24576⟩, true, 0, 10⟩,
    ⟨⟨2645, 3072⟩, true, 3, 0⟩], (8, 0)⟩,
  ⟨5, 36, 29, [
    ⟨⟨28187, 34992⟩, false, 0, 2⟩,
    ⟨⟨39593, 49152⟩, true, 0, 10⟩,
    ⟨⟨4949, 6144⟩, true, 3, 0⟩], (9, 0)⟩,
  ⟨5, 36, 11, [
    ⟨⟨10691, 34992⟩, false, 0, 2⟩,
    ⟨⟨15017, 49152⟩, true, 0, 10⟩,
    ⟨⟨1877, 6144⟩, true, 3, 0⟩], (9, 0)⟩,
  ⟨6, 36, 1, [
    ⟨⟨2915, 104976⟩, false, 0, 2⟩,
    ⟨⟨5459, 196608⟩, true, 0, 12⟩,
    ⟨⟨341, 12288⟩, true, 4, 0⟩], (10, 0)⟩,
  ⟨6, 36, 19, [
    ⟨⟨55403, 104976⟩, false, 0, 2⟩,
    ⟨⟨103763, 196608⟩, true, 0, 12⟩,
    ⟨⟨6485, 12288⟩, true, 4, 0⟩], (10, 0)⟩,
  ⟨7, 36, 5, [
    ⟨⟨65609, 472392⟩, false, 0, 1⟩,
    ⟨⟨13980803, 100663296⟩, true, 0, 22⟩,
    ⟨⟨3413, 24576⟩, true, 14, 2⟩], (11, 0)⟩,
  ⟨7, 36, 23, [
    ⟨⟨301805, 472392⟩, false, 0, 1⟩,
    ⟨⟨64312451, 100663296⟩, true, 0, 22⟩,
    ⟨⟨15701, 24576⟩, true, 14, 2⟩], (11, 0)⟩,
  ⟨8, 36, 25, [
    ⟨⟨984149, 1417176⟩, false, 0, 1⟩,
    ⟨⟨78643121, 113246208⟩, true, 0, 19⟩,
    ⟨⟨34133, 49152⟩, true, 11, 3⟩], (12, 0)⟩,
  ⟨8, 36, 7, [
    ⟨⟨275561, 1417176⟩, false, 0, 1⟩,
    ⟨⟨22020017, 113246208⟩, true, 0, 19⟩,
    ⟨⟨9557, 49152⟩, true, 11, 3⟩], (12, 0)⟩,
  ⟨9, 36, 17, [
    ⟨⟨2007665, 4251528⟩, false, 0, 1⟩,
    ⟨⟨160432049, 339738624⟩, true, 0, 19⟩,
    ⟨⟨46421, 98304⟩, true, 11, 4⟩], (13, 0)⟩,
  ⟨9, 36, 35, [
    ⟨⟨4133429, 4251528⟩, false, 0, 1⟩,
    ⟨⟨330301361, 339738624⟩, true, 0, 19⟩,
    ⟨⟨95573, 98304⟩, true, 11, 4⟩], (13, 0)⟩,
  ⟨10, 36, 13, [
    ⟨⟨5111795, 14155776⟩, true, 0, 17⟩,
    ⟨⟨511757, 1417176⟩, true, 16, 0⟩,
    ⟨⟨1109, 3072⟩, true, 3, 10⟩], (8, 0)⟩,
  ⟨10, 36, 31, [
    ⟨⟨2031611, 2359296⟩, true, 0, 16⟩,
    ⟨⟨48758699, 56623104⟩, true, 8, 11⟩,
    ⟨⟨2645, 3072⟩, true, 19, 8⟩], (8, 0)⟩,
  ⟨11, 36, 29, [
    ⟨⟨3801083, 4718592⟩, true, 0, 17⟩,
    ⟨⟨1141613, 1417176⟩, true, 16, 0⟩,
    ⟨⟨4949, 6144⟩, true, 0, 8⟩], (9, 0)⟩,
  ⟨11, 36, 11, [
    ⟨⟨1441787, 4718592⟩, true, 0, 17⟩,
    ⟨⟨433025, 1417176⟩, true, 16, 0⟩,
    ⟨⟨1877, 6144⟩, true, 0, 8⟩], (9, 0)⟩,
  ⟨12, 36, 1, [
    ⟨⟨262139, 9437184⟩, true, 0, 18⟩,
    ⟨⟨78731, 2834352⟩, true, 16, 0⟩,
    ⟨⟨341, 12288⟩, true, 0, 8⟩], (10, 0)⟩,
  ⟨12, 36, 19, [
    ⟨⟨4980731, 9437184⟩, true, 0, 18⟩,
    ⟨⟨1495907, 2834352⟩, true, 16, 0⟩,
    ⟨⟨6485, 12288⟩, true, 0, 8⟩], (10, 0)⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem shallowProgressions_valid : shallowProgressions.all ComparisonProgression.valid = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem shallowProgressions_cover :
    (List.range 13).all (fun h => (List.range 972).all (fun u =>
      !(decide (u % 2 = 1 ∧ (2 ^ h * u) % 9 = 1)) ||
        shallowProgressions.any (ComparisonProgression.fits h u))) = true := by
  decide

private theorem oddShallow_lowPhase {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hodd : OddShallowAgreement P)
    {h u : ℕ} (hh : h < 13) (hu : u % 2 = 1) (hb : (2 ^ h * u) % 9 = 1) :
    P (3 ^ (h + 2) * u - 1) ↔ P u := by
  let v := u % 972
  have hv : v < 972 := Nat.mod_lt _ (by decide)
  have hv₂ : v % 2 = 1 := by dsimp only [v]; omega
  have hv₉ : (2 ^ h * v) % 9 = 1 := by
    rw [Nat.mul_mod, show v % 9 = u % 9 by dsimp only [v]; omega, ← Nat.mul_mod]
    exact hb
  have hcover := List.all_eq_true.mp shallowProgressions_cover h (List.mem_range.mpr hh)
  have hhit := List.all_eq_true.mp hcover v (List.mem_range.mpr hv)
  simp only [hv₂, hv₉, and_self, decide_true, Bool.not_true, Bool.false_or] at hhit
  obtain ⟨r, hmem, hfit⟩ := List.any_eq_true.mp hhit
  have hfits : r.depth = h ∧ v % r.modulus = r.residue := of_decide_eq_true hfit
  obtain ⟨hrh, hrv⟩ := hfits
  have hrow := List.all_eq_true.mp shallowProgressions_valid r hmem
  change (_ && _) = true at hrow
  rw [Bool.and_eq_true] at hrow
  obtain ⟨hvalid, hchain⟩ := hrow
  have hdata : r.modulus ∣ 972 ∧ 0 < r.residue := of_decide_eq_true hvalid
  obtain ⟨hrm, hrpos⟩ := hdata
  have hrmod : u % r.modulus = r.residue := by
    dsimp only [v] at hrv
    rwa [Nat.mod_mod_of_dvd _ hrm] at hrv
  let k := u / r.modulus
  have huk : r.unit.eval k = u := by
    simpa only [ComparisonProgression.unit, AffineState.eval, hrmod, k] using
      (Nat.mod_add_div u r.modulus)
  have hphase : r.phase.eval k = 3 ^ (h + 2) * u - 1 := by
    have hres : 0 < 3 ^ (h + 2) * r.residue := by positivity
    have hshape : 3 ^ (h + 2) * u =
        3 ^ (h + 2) * r.residue + (3 ^ (h + 2) * r.modulus) * k := by
      rw [← huk]
      unfold ComparisonProgression.unit AffineState.eval
      ring
    dsimp only [ComparisonProgression.phase, AffineState.eval]
    rw [hrh]
    omega
  simpa only [huk, hphase] using chain_label hp hodd hchain k

private theorem oddShallow_halve {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (h u : ℕ) :
    P (2 ^ h * u) ↔ P u := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, show (2 : ℕ) ^ h * 2 * u = 2 * (2 ^ h * u) by ring]
    have he (v : ℕ) : shortcutStep (2 * v) = v := by
      rw [shortcutStep, ite_eq_left (show Even (2 * v) from ⟨v, by omega⟩)]
      omega
    have hstep := hp (2 * (2 ^ h * u))
    rw [he] at hstep
    exact hstep.trans ih

private def oddShallow_shiftBase (d q u : ℕ) : ℕ := 2 ^ 29 * (3 ^ d * (2 ^ q * u)) - 115

private theorem oddShallow_largeShift_from {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (d q u : ℕ) (hu : 0 < u)
    (hc : P (oddShallow_shiftBase d q u) ↔ P (9 * oddShallow_shiftBase d q u + 2)) :
    P (3 ^ (q + (14 + d)) * u - 1) ↔ P (3 ^ (q + (21 + d)) * u - 1) := by
  let r := 3 ^ d * (2 ^ q * u)
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let c := 536870797 + 2 ^ 29 * t
  have hbase : oddShallow_shiftBase d q u = c := by
    change 536870912 * r - 115 = 536870797 + 536870912 * t
    omega
  rw [hbase] at hc
  have hleft : shortcutStep^[29] c = 3 ^ 21 * r - 1 := by
    dsimp only [c]
    rw [shortcutIterate_add_pow, show shortcutStep^[29] 536870797 = 10460353202 by decide,
      show shortcutSlope 29 536870797 = 10460353203 by decide, ht]
    change 10460353202 + 10460353203 * t = 10460353203 * (t + 1) - 1
    omega
  have hright : shortcutStep^[29] (9 * c + 2) = 3 ^ 14 * r - 1 := by
    rw [show 9 * c + 2 = 4831837175 + 2 ^ 29 * (9 * t) by dsimp only [c]; ring,
      shortcutIterate_add_pow, show shortcutStep^[29] 4831837175 = 4782968 by decide,
      show shortcutSlope 29 4831837175 = 531441 by decide, ht]
    change 4782968 + 531441 * (9 * t) = 4782969 * (t + 1) - 1
    omega
  have hpad (j : ℕ) : P (3 ^ j * r - 1) ↔ P (3 ^ (q + (j + d)) * u - 1) := by
    have hs := adaptive_odd_shift q (3 ^ (j + d) * u) (by positivity)
    have hinput : (2 : ℕ) ^ q * (3 ^ (j + d) * u) = 3 ^ j * r := by
      dsimp only [r]
      rw [pow_add]
      ring
    have hout : (3 : ℕ) ^ (q + (j + d)) * u = 3 ^ q * (3 ^ (j + d) * u) := by
      rw [pow_add, mul_assoc]
    rw [hinput, ← hout] at hs
    exact oddShallow_of_iterate hp hs
  have hl := (oddShallow_of_iterate hp hleft).trans (hpad 21)
  have hr' := (oddShallow_of_iterate hp hright).trans (hpad 14)
  exact hr'.symm.trans (hc.symm.trans hl)

private theorem oddShallow_largeAdjacent_from {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (d q u : ℕ) (hu : Odd u)
    (hc : ∀ t : ℕ, P (oddShallow_shiftBase d t u) ↔ P (9 * oddShallow_shiftBase d t u + 2)) :
    P (3 ^ (q + (14 + d)) * u - 1) ↔ P (3 ^ (q + (15 + d)) * u - 1) := by
  let a := 3 ^ (q + (14 + d)) * u
  have ha₂ : a % 2 = 1 := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul hu)
  have ha₁ : 3 ^ (q + (15 + d)) * u = 3 * a := by
    dsimp only [a]
    rw [show q + (15 + d) = q + (14 + d) + 1 by omega, pow_succ]
    ring
  by_cases ha : a % 4 = 3
  · rw [ha₁]; exact adaptive_free_phase hp ha
  have hshift := oddShallow_largeShift_from hp d q u hu.pos (hc q)
  have hnext := oddShallow_largeShift_from hp d (q + 1) u hu.pos (hc (q + 1))
  have hgood : (3 ^ 7 * a) % 4 = 3 := by change (2187 * a) % 4 = 3; omega
  have hs₁ : 3 ^ (q + (21 + d)) * u = 3 ^ 7 * a := by
    dsimp only [a]; rw [show q + (21 + d) = q + (14 + d) + 7 by omega, pow_add]; ring
  have hs₂ : 3 ^ (q + 1 + (21 + d)) * u = 3 * (3 ^ 7 * a) := by
    rw [show q + 1 + (21 + d) = q + (21 + d) + 1 by omega, pow_succ]
    rw [← hs₁]
    ring
  rw [hs₁] at hshift
  rw [show q + 1 + (14 + d) = q + (15 + d) by omega, hs₂] at hnext
  exact hshift.trans ((adaptive_free_phase hp hgood).trans hnext.symm)

private theorem oddShallow_largeAdjacent {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hodd : OddShallowAgreement P)
    (q u : ℕ) (hu : Odd u) :
    P (3 ^ (q + 15) * u - 1) ↔ P (3 ^ (q + 16) * u - 1) := by
  apply oddShallow_largeAdjacent_from hp 1 q u hu
  intro t
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero
    (show 2 ^ t * u ≠ 0 by have := hu.pos; positivity)
  have hz : oddShallow_shiftBase 1 t u = 1610612621 + 1610612736 * w := by
    unfold oddShallow_shiftBase
    rw [hw]
    change 536870912 * (3 * (w + 1)) - 115 = _
    omega
  rw [hz]
  apply hodd
  · omega
  · omega
  · rw [Nat.dvd_iff_mod_eq_zero]; omega

private theorem oddShallow_anchor {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hodd : OddShallowAgreement P)
    {h u : ℕ} (hu : 0 < u) (hb : (2 ^ h * u) % 9 = 1) :
    P u ↔ P (3 ^ (h + 5) * u - 1) := by
  let b := 2 ^ h * u
  let c := 48 * (b / 9) + 5
  have hcb : 3 * c + 1 = 16 * b := by
    dsimp only [c]; change b % 9 = 1 at hb; omega
  have hc₂ : c % 2 = 1 := by dsimp only [c]; omega
  have hcmp : P c ↔ P (9 * c + 2) := by
    apply hodd c (by dsimp only [c]; omega) hc₂
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp only [c]
    omega
  have ht : shortcutStep c = 8 * b := by
    rw [shortcutStep, ite_eq_right (by simpa only [Nat.even_iff] using (show c % 2 ≠ 0 by omega)), hcb]
    omega
  have hl : P c ↔ P u := by
    have hx : 8 * b = 2 ^ (h + 3) * u := by dsimp only [b]; rw [pow_add]; ring
    exact ((hp c).trans (by rw [ht, hx])).trans (oddShallow_halve hp _ u)
  have hx : 9 * c + 2 = 2 ^ (h + 4) * (3 * u) - 1 := by
    have hx' : 2 ^ (h + 4) * (3 * u) = 48 * b := by dsimp only [b]; rw [pow_add]; ring
    rw [hx']
    omega
  have hy : 3 ^ (h + 4) * (3 * u) = 3 ^ (h + 5) * u := by
    rw [show h + 5 = (h + 4) + 1 by omega, pow_succ]
    ring
  have hr : P (9 * c + 2) ↔ P (3 ^ (h + 5) * u - 1) := by
    rw [hx, ← hy]
    exact oddShallow_of_iterate hp (adaptive_odd_shift _ _ (by positivity))
  exact hl.symm.trans (hcmp.trans hr)

/-- Odd gap-two comparisons at depths one and two suffice for all
tripling comparisons in the one-odd-step coordinates. -/
theorem shortcutInvariant_triplingBase_of_oddShallowGapTwo {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hodd : ∀ z : ℕ, z % 3 = 2 → z % 2 = 1 → ¬ 8 ∣ z + 1 → (P z ↔ P (9 * z + 2)))
    {b : ℕ} (hb : b % 9 = 1) : P b ↔ P (9 * b - 1) := by
  obtain ⟨h, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show b ≠ 0 by omega)
  have hend : P (9 * (2 ^ h * u) - 1) ↔ P (3 ^ (h + 2) * u - 1) := by
    rw [show 9 * (2 ^ h * u) = 2 ^ h * (9 * u) by ring,
      show (3 : ℕ) ^ (h + 2) * u = 3 ^ h * (9 * u) by rw [pow_add]; ring]
    exact oddShallow_of_iterate hp (adaptive_odd_shift h (9 * u) (by have := hu.pos; positivity))
  refine (oddShallow_halve hp h u).trans ((?_ : P u ↔ P (3 ^ (h + 2) * u - 1)).trans hend.symm)
  by_cases hh : h < 13
  · exact (oddShallow_lowPhase hp hodd hh (Nat.odd_iff.mp hu) hb).symm
  let q := h - 13
  have hq : q + 13 = h := by dsimp only [q]; omega
  have h₀ := oddShallow_largeAdjacent hp hodd q u hu
  have h₁ := oddShallow_largeAdjacent hp hodd (q + 1) u hu
  have h₂ := oddShallow_largeAdjacent hp hodd (q + 2) u hu
  have hpath : P (3 ^ (h + 2) * u - 1) ↔ P (3 ^ (h + 5) * u - 1) := by
    rw [show h + 2 = q + 15 by omega, show h + 5 = q + 2 + 16 by omega]
    rw [show q + 1 + 15 = q + 16 by omega] at h₁
    rw [show q + 2 + 15 = q + 1 + 16 by omega] at h₂
    exact h₀.trans (h₁.trans h₂)
  exact (oddShallow_anchor hp hodd hu.pos hb).trans hpath.symm

private theorem oddShallow_tripling {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hodd : OddShallowAgreement P)
    {m : ℕ} (hm : m % 12 = 1) : P m ↔ P (3 * m) := by
  let k := m / 12
  let b := 9 * k + 1
  have hm' : m = 12 * k + 1 := by dsimp only [k]; omega
  have hl : shortcutStep^[2] m = b := by
    rw [show m = 1 + 2 ^ 2 * (3 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    dsimp only [b]
    omega
  have hr : shortcutStep^[2] (3 * m) = 9 * b - 1 := by
    rw [show 3 * m = 3 + 2 ^ 2 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 3 = 8 by decide, show shortcutSlope 2 3 = 9 by decide]
    dsimp only [b]
    omega
  have hc := shortcutInvariant_triplingBase_of_oddShallowGapTwo hp hodd
    (b := b) (by dsimp only [b]; omega)
  exact (oddShallow_of_iterate hp hl).trans (hc.trans (oddShallow_of_iterate hp hr).symm)

/-- Convergence comparisons at the two odd shallow depths suffice for Collatz. -/
theorem collatz_of_oddShallowGapTwo
    (hodd : ∀ z : ℕ, z % 3 = 2 → z % 2 = 1 → ¬ 8 ∣ z + 1 →
      (ReachesOne z ↔ ReachesOne (9 * z + 2))) (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate 1 x
    rw [← show collatzStep^[k] x = shortcutStep x by simpa only [iterate_one] using hk]
    exact (reachesOne_iff_iterate k x).symm
  exact collatz_of_unitOneTripling_oneOddStep (fun _ hm => oddShallow_tripling hp hodd hm) n hn

/-- Boundedness comparisons on the same domain suffice to rule out divergence. -/
theorem noDivergentOrbit_of_oddShallowGapTwo
    (hodd : ∀ z : ℕ, z % 3 = 2 → z % 2 = 1 → ¬ 8 ∣ z + 1 →
      (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2))) : NoDivergentOrbit := by
  have hp (x : ℕ) : HasBoundedOrbit x ↔ HasBoundedOrbit (shortcutStep x) :=
    hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0) (by simp)
  apply noDivergentOrbit_of_unitOneTripling
  intro r hro hr₃
  exact shortcutInvariant_unitOneTripling_of_oneOddStep hp
    (fun s h₄ h₃ => oddShallow_tripling hp hodd (m := s) (by omega)) hro hr₃

private theorem oddShallow_first_exit (k : ℕ) :
    shortcutStep^[2] (12 * k + 5) = 9 * k + 4 ∧
    shortcutStep^[2] (9 * (12 * k + 5) + 2) = 27 * (9 * k + 4) - 1 := by
  constructor
  · rw [show 12 * k + 5 = 5 + 2 ^ 2 * (3 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 5 = 4 by decide, show shortcutSlope 2 5 = 3 by decide]
    ring
  · rw [show 9 * (12 * k + 5) + 2 = 47 + 2 ^ 2 * (27 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 47 = 107 by decide, show shortcutSlope 2 47 = 9 by decide]
    omega

private theorem oddShallow_second_exit (k : ℕ) :
    shortcutStep^[3] (24 * k + 11) = 27 * k + 13 ∧
    shortcutStep^[3] (9 * (24 * k + 11) + 2) = 3 * (27 * k + 13) - 1 := by
  constructor
  · rw [show 24 * k + 11 = 11 + 2 ^ 3 * (3 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 11 = 13 by decide, show shortcutSlope 3 11 = 9 by decide]
    ring
  · rw [show 9 * (24 * k + 11) + 2 = 101 + 2 ^ 3 * (27 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 101 = 38 by decide, show shortcutSlope 3 101 = 3 by decide]
    omega

private theorem oddShallow_exit_iff {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (d e v : ℕ) (hv : 0 < v) :
    (P (2 ^ e * v) ↔ P (3 ^ d * (2 ^ e * v) - 1)) ↔ (P v ↔ P (3 ^ (e + d) * v - 1)) := by
  have h := adaptive_odd_shift e (3 ^ d * v) (by positivity)
  rw [show (2 : ℕ) ^ e * (3 ^ d * v) = 3 ^ d * (2 ^ e * v) by ring,
    show (3 : ℕ) ^ e * (3 ^ d * v) = 3 ^ (e + d) * v by rw [pow_add, mul_assoc]] at h
  exact iff_congr (oddShallow_halve hp e v) (oddShallow_of_iterate hp h)

private theorem oddShallow_pow_not_dvd {d e v : ℕ} (hv : Odd v) (he : e < d) :
    ¬ (2 : ℕ) ^ d ∣ 2 ^ e * v := by
  rintro ⟨w, hw⟩
  rw [show d = e + (d - e) by omega, pow_add, mul_assoc] at hw
  have hvw := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hw
  have hpow : 2 ∣ (2 : ℕ) ^ (d - e) := by
    simpa using (pow_dvd_pow (2 : ℕ) (show 1 ≤ d - e by omega))
  have hd : 2 ∣ v := by rw [hvw]; exact dvd_mul_of_dvd_left hpow _
  have h0 := Nat.mod_eq_zero_of_dvd hd
  have h1 := Nat.odd_iff.mp hv
  omega

private theorem oddShallow_anchor_exponent {v : ℕ} (hv : v % 3 ≠ 0) :
    ∃ e : ℕ, 13 ≤ e ∧ e < 25 ∧ (2 ^ e * v) % 9 = 4 ∧ ¬ 27 ∣ 2 * (2 ^ e * v) + 1 := by
  have hfin : ∀ r : Fin 27, r.val % 3 ≠ 0 →
      ∃ e : Fin 25, 13 ≤ e.val ∧ (2 ^ e.val * r.val) % 9 = 4 ∧
        (2 * (2 ^ e.val * r.val) + 1) % 27 ≠ 0 := by decide
  let r : Fin 27 := ⟨v % 27, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by change v % 27 % 3 ≠ 0; omega
  obtain ⟨e, he, h9, h27⟩ := hfin r hr
  refine ⟨e.val, he, e.isLt, ?_, ?_⟩
  · rw [Nat.mul_mod, show v % 9 = r.val % 9 by change v % 9 = v % 27 % 9; omega,
      ← Nat.mul_mod]
    exact h9
  · rw [Nat.dvd_iff_mod_eq_zero]
    have hr' : v = r.val + 27 * (v / 27) := (Nat.mod_add_div _ _).symm
    have hs : 2 * (2 ^ e.val * v) + 1 =
        2 * (2 ^ e.val * r.val) + 1 + 27 * (2 * 2 ^ e.val * (v / 27)) := by
      calc
        _ = 2 * (2 ^ e.val * (r.val + 27 * (v / 27))) + 1 := by rw [← hr']
        _ = _ := by ring
    rw [hs]
    omega

private abbrev OddShallowAnchorAgreement (P : ℕ → Prop) :=
  ∀ z : ℕ, z % 12 = 5 → ¬ 9 ∣ z + 1 → ¬ 2 ^ 25 ∣ (3 * z + 1) / 4 →
    (P z ↔ P (9 * z + 2))

private theorem oddShallow_highPhase_from_anchors {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hanchor : OddShallowAnchorAgreement P)
    {v : ℕ} (hvo : Odd v) (hvu : v % 3 ≠ 0) {j : ℕ} (hj : 16 ≤ j) :
    P v ↔ P (3 ^ j * v - 1) := by
  have hcmp (q : ℕ) : P (oddShallow_shiftBase 2 q v) ↔ P (9 * oddShallow_shiftBase 2 q v + 2) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero
      (show 2 ^ q * v ≠ 0 by have := hvo.pos; positivity)
    have hbase : oddShallow_shiftBase 2 q v = 4831838093 + 4831838208 * t := by
      unfold oddShallow_shiftBase
      rw [ht]
      change 536870912 * (9 * (t + 1)) - 115 = _
      omega
    rw [hbase]
    apply hanchor
    · omega
    · rw [Nat.dvd_iff_mod_eq_zero]; omega
    · intro h
      have hd : 4 ∣ (3 * (4831838093 + 4831838208 * t) + 1) / 4 :=
        (by decide : 4 ∣ (2 : ℕ) ^ 25).trans h
      have he := Nat.mod_eq_zero_of_dvd hd
      omega
  have hchain (q : ℕ) : P (3 ^ 16 * v - 1) ↔ P (3 ^ (q + 16) * v - 1) := by
    induction q with
    | zero => rfl
    | succ q ih => exact ih.trans (oddShallow_largeAdjacent_from hp 2 q v hvo hcmp)
  have hphase (n : ℕ) (hn : 16 ≤ n) : P (3 ^ 16 * v - 1) ↔ P (3 ^ n * v - 1) := by
    simpa only [show (n - 16) + 16 = n by omega] using hchain (n - 16)
  obtain ⟨e, he, he25, hy, hs⟩ := oddShallow_anchor_exponent hvu
  let y := 2 ^ e * v
  let k := y / 9
  have hy' : y = 9 * k + 4 := by change y % 9 = 4 at hy; dsimp only [k]; omega
  have hsmall : P (12 * k + 5) ↔ P (9 * (12 * k + 5) + 2) := by
    apply hanchor _ (by omega)
    · rw [Nat.dvd_iff_mod_eq_zero] at hs ⊢
      change (2 * y + 1) % 27 ≠ 0 at hs
      omega
    · have h := oddShallow_pow_not_dvd hvo he25
      simpa only [show (3 * (12 * k + 5) + 1) / 4 = y by omega] using h
  obtain ⟨hl, hr⟩ := oddShallow_first_exit k
  have hbase : P y ↔ P (27 * y - 1) := by
    rw [hy']
    exact (oddShallow_of_iterate hp hl).symm.trans (hsmall.trans (oddShallow_of_iterate hp hr))
  have h0 := (oddShallow_exit_iff hp 3 e v hvo.pos).mp hbase
  exact h0.trans ((hphase (e + 3) (by omega)).symm.trans (hphase j hj))

private theorem oddShallow_second_cofactor_unit {e v : ℕ} (hy : (2 ^ e * v) % 3 = 1) :
    v % 3 ≠ 0 := by
  intro h
  obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero h
  have hd : 3 ∣ 2 ^ e * v := ⟨2 ^ e * w, by rw [hw]; ring⟩
  have h0 := Nat.mod_eq_zero_of_dvd hd
  omega

/-- The short post-exit comparisons and a fixed band of ternary-valuation-one
anchors supply both odd shallow comparison families. -/
theorem shortcutInvariant_oddShallowGapTwo_of_shortExits {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hfirst : ∀ y : ℕ, y % 9 = 4 → ¬ 2 ^ 13 ∣ y → (P y ↔ P (27 * y - 1)))
    (hsecond : ∀ y : ℕ, y % 27 = 13 → ¬ 2 ^ 15 ∣ y → (P y ↔ P (3 * y - 1)))
    (hanchor : ∀ z : ℕ, z % 12 = 5 → ¬ 9 ∣ z + 1 → ¬ 2 ^ 25 ∣ (3 * z + 1) / 4 →
      (P z ↔ P (9 * z + 2))) {z : ℕ}
    (hz₃ : z % 3 = 2) (hz₂ : z % 2 = 1) (hz₈ : ¬ 8 ∣ z + 1) : P z ↔ P (9 * z + 2) := by
  rw [Nat.dvd_iff_mod_eq_zero] at hz₈
  by_cases hz₄ : z % 4 = 1
  · let k := z / 12
    have hz : z = 12 * k + 5 := by dsimp only [k]; omega
    let y := 9 * k + 4
    have hy₉ : y % 9 = 4 := by dsimp only [y]; omega
    obtain ⟨e, v, hvo, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (show y ≠ 0 by dsimp only [y]; omega)
    have hcmp : P y ↔ P (27 * y - 1) := by
      by_cases h : e < 13
      · exact hfirst y hy₉ (by rw [hfac]; exact oddShallow_pow_not_dvd hvo h)
      · have hvu := oddShallow_second_cofactor_unit (by rw [← hfac]; omega : (2 ^ e * v) % 3 = 1)
        rw [hfac]
        exact (oddShallow_exit_iff hp 3 e v hvo.pos).mpr
          (oddShallow_highPhase_from_anchors hp hanchor hvo hvu (show 16 ≤ e + 3 by omega))
    obtain ⟨hl, hr⟩ := oddShallow_first_exit k
    rw [hz]
    exact (oddShallow_of_iterate hp hl).trans (hcmp.trans (oddShallow_of_iterate hp hr).symm)
  · let k := z / 24
    have hz : z = 24 * k + 11 := by dsimp only [k]; omega
    let y := 27 * k + 13
    have hy₂₇ : y % 27 = 13 := by dsimp only [y]; omega
    obtain ⟨e, v, hvo, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (show y ≠ 0 by dsimp only [y]; omega)
    have hcmp : P y ↔ P (3 * y - 1) := by
      by_cases h : e < 15
      · exact hsecond y hy₂₇ (by rw [hfac]; exact oddShallow_pow_not_dvd hvo h)
      · have hvu := oddShallow_second_cofactor_unit (by rw [← hfac]; omega : (2 ^ e * v) % 3 = 1)
        rw [hfac]
        exact (oddShallow_exit_iff hp 1 e v hvo.pos).mpr
          (oddShallow_highPhase_from_anchors hp hanchor hvo hvu (show 16 ≤ e + 1 by omega))
    obtain ⟨hl, hr⟩ := oddShallow_second_exit k
    rw [hz]
    exact (oddShallow_of_iterate hp hl).trans (hcmp.trans (oddShallow_of_iterate hp hr).symm)

/-- The two short post-exit families and the ternary-valuation-one anchors
suffice for the full positive-integer Collatz statement. -/
theorem collatz_of_shortOddShallowExits
    (hfirst : ∀ y : ℕ, y % 9 = 4 → ¬ 2 ^ 13 ∣ y → (ReachesOne y ↔ ReachesOne (27 * y - 1)))
    (hsecond : ∀ y : ℕ, y % 27 = 13 → ¬ 2 ^ 15 ∣ y → (ReachesOne y ↔ ReachesOne (3 * y - 1)))
    (hanchor : ∀ z : ℕ, z % 12 = 5 → ¬ 9 ∣ z + 1 → ¬ 2 ^ 25 ∣ (3 * z + 1) / 4 →
      (ReachesOne z ↔ ReachesOne (9 * z + 2))) (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate 1 x
    rw [← show collatzStep^[k] x = shortcutStep x by simpa only [iterate_one] using hk]
    exact (reachesOne_iff_iterate k x).symm
  exact collatz_of_oddShallowGapTwo
    (fun _ => shortcutInvariant_oddShallowGapTwo_of_shortExits hp hfirst hsecond hanchor) n hn

private theorem oddShallow_signed_replay (l k b c w : ℕ) (hw : 0 < w)
    (hb : b ≤ 2 ^ l) (hc : c ≤ 3 ^ k)
    (hbase : shortcutStep^[l] (2 ^ l - b) = 3 ^ k - c)
    (hslope : shortcutSlope l (2 ^ l - b) = 3 ^ k) :
    shortcutStep^[l] (2 ^ l * w - b) = 3 ^ k * w - c := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hin : 2 ^ l * t.succ - b = 2 ^ l - b + 2 ^ l * t := by
    rw [Nat.succ_eq_add_one, mul_add, mul_one]
    omega
  have hout : 3 ^ k * t.succ - c = 3 ^ k - c + 3 ^ k * t := by
    rw [Nat.succ_eq_add_one, mul_add, mul_one]
    omega
  rw [hin, shortcutIterate_add_pow, hbase, hslope, hout]

private theorem oddShallow_anchor_progression_conditions {a b : ℕ} (t : ℕ)
    (ha : a % 12 = 5) (hs : (a + 1) % 9 ≠ 0) (hd : (3 * a + 1) % 32 ≠ 0)
    (hb : 288 ∣ b) :
    (a + b * t) % 12 = 5 ∧ ¬ 9 ∣ a + b * t + 1 ∧ ¬ 2 ^ 25 ∣ (3 * (a + b * t) + 1) / 4 := by
  obtain ⟨k, rfl⟩ := hb
  rw [mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · omega
  · rw [Nat.dvd_iff_mod_eq_zero]; omega
  · intro h
    let x := k * t
    let n := 3 * (a + 288 * x) + 1
    have hn : n = (3 * a + 1) + 32 * (27 * x) := by dsimp only [n]; ring
    have ha' : a = 5 + 12 * (a / 12) := by
      have he := Nat.mod_add_div a 12
      rw [ha] at he
      exact he.symm
    have han : 4 ∣ 3 * a + 1 := ⟨4 + 9 * (a / 12), by
      calc
        3 * a + 1 = 3 * (5 + 12 * (a / 12)) + 1 := congrArg (fun q => 3 * q + 1) ha'
        _ = _ := by ring⟩
    have hn4 : 4 ∣ n := by
      rw [hn]
      exact han.add (dvd_mul_of_dvd_left (by decide) _)
    have h4 : 4 * (n / 4) = n := by
      have he := Nat.mod_add_div n 4
      rwa [Nat.mod_eq_zero_of_dvd hn4, zero_add] at he
    have h8 : 8 ∣ n / 4 := (by decide : 8 ∣ (2 : ℕ) ^ 25).trans h
    obtain ⟨w, hw⟩ := h8
    have h32 : 32 ∣ n := ⟨w, by rw [← h4, hw]; ring⟩
    have hm := Nat.mod_eq_zero_of_dvd h32
    rw [hn, Nat.add_mul_mod_self_left] at hm
    exact hd hm

private theorem oddShallow_anchor_progression {P : ℕ → Prop}
    (hanchor : OddShallowAnchorAgreement P) {a b : ℕ} (t : ℕ)
    (ha : a % 12 = 5) (hs : (a + 1) % 9 ≠ 0) (hd : (3 * a + 1) % 32 ≠ 0)
    (hb : 288 ∣ b) : P (a + b * t) ↔ P (9 * (a + b * t) + 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := oddShallow_anchor_progression_conditions t ha hs hd hb
  exact hanchor _ h₁ h₂ h₃

private def oddShallow_minusSeven (r s v : ℕ) : ℕ := 2 ^ r * 3 ^ s * v - 7

private theorem oddShallow_minusSeven_period {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (r s v : ℕ) (hv : 0 < v) :
    P (oddShallow_minusSeven (r + 3) s v) ↔ P (oddShallow_minusSeven r (s + 2) v) := by
  have h := oddShallow_signed_replay 3 2 7 7 (2 ^ r * 3 ^ s * v)
    (by positivity) (by decide) (by decide) (by decide) (by decide)
  unfold oddShallow_minusSeven
  have hl : (2 : ℕ) ^ (r + 3) * 3 ^ s * v = 2 ^ 3 * (2 ^ r * 3 ^ s * v) := by
    rw [pow_add]; ring
  have hr : (2 : ℕ) ^ r * 3 ^ (s + 2) * v = 3 ^ 2 * (2 ^ r * 3 ^ s * v) := by
    rw [pow_add]; ring
  rw [hl, hr]
  exact oddShallow_of_iterate hp h

private theorem oddShallow_minusSeven_sameIndex {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {v : ℕ} (hv : 0 < v)
    (r s t u : ℕ) (hi : 2 * r + 3 * s = 2 * t + 3 * u) :
    P (oddShallow_minusSeven r s v) ↔ P (oddShallow_minusSeven t u v) := by
  by_cases hr : 3 ≤ r
  · have hl := oddShallow_minusSeven_period hp (r - 3) s v hv
    rw [show r - 3 + 3 = r by omega] at hl
    exact hl.trans (oddShallow_minusSeven_sameIndex hp hv (r - 3) (s + 2) t u (by omega))
  by_cases ht : 3 ≤ t
  · have hl := oddShallow_minusSeven_period hp (t - 3) u v hv
    rw [show t - 3 + 3 = t by omega] at hl
    exact (oddShallow_minusSeven_sameIndex hp hv r s (t - 3) (u + 2) (by omega)).trans hl.symm
  have hrt : r = t := by omega
  have hsu : s = u := by omega
  simp only [hrt, hsu]
termination_by r + t
decreasing_by all_goals omega

private def oddShallow_minusSeven_at (i v : ℕ) : ℕ :=
  oddShallow_minusSeven ((2 * i) % 3) ((i - 2 * ((2 * i) % 3)) / 3) v

private theorem oddShallow_minusSeven_index (i : ℕ) (hi : 36 ≤ i) :
    2 * ((2 * i) % 3) + 3 * ((i - 2 * ((2 * i) % 3)) / 3) = i := by omega

private theorem oddShallow_minusSeven_link {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hanchor : OddShallowAnchorAgreement P)
    {v i : ℕ} (hv : 0 < v) (hi : 36 ≤ i) :
    P (oddShallow_minusSeven_at i v) ↔ P (oddShallow_minusSeven_at (i + 1) v) := by
  let d := if (i + 1) % 2 = 0 then 2 else 3
  let p := (i + 11 - 3 * d) / 2
  have hd : 2 ≤ d := by dsimp [d]; split <;> omega
  have hpar : (i + 11 - 3 * d) % 2 = 0 := by dsimp [d]; split <;> omega
  have hp₀ : 19 ≤ p := by dsimp [p, d]; split <;> omega
  have hpi : 2 * p + 3 * d = i + 11 := by
    have hdb : d ≤ 3 := by dsimp [d]; split <;> omega
    dsimp only [p]
    omega
  let w := 2 ^ (p - 19) * 3 ^ (d - 2) * v
  have hw : 0 < w := by dsimp only [w]; positivity
  have hprod : 2 ^ p * 3 ^ d * v = 4718592 * w := by
    dsimp only [w]
    rw [show (2 : ℕ) ^ p = 2 ^ 19 * 2 ^ (p - 19) by rw [← pow_add, show 19 + (p - 19) = p by omega],
      show (3 : ℕ) ^ d = 3 ^ 2 * 3 ^ (d - 2) by rw [← pow_add, show 2 + (d - 2) = d by omega]]
    ring
  let c := 2 ^ p * 3 ^ d * v - 187
  have hcmp : P c ↔ P (9 * c + 2) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    have hc : c = 4718405 + 4718592 * t := by dsimp only [c]; rw [hprod, ht]; omega
    rw [hc]
    exact oddShallow_anchor_progression hanchor t (by decide) (by decide) (by decide) (by decide)
  have hl : shortcutStep^[11] c = oddShallow_minusSeven (p - 11) (d + 4) v := by
    have ht := oddShallow_signed_replay 11 4 187 7 (2 ^ (p - 11) * 3 ^ d * v)
      (by positivity) (by decide) (by decide) (by decide) (by decide)
    unfold oddShallow_minusSeven
    rw [show (2 : ℕ) ^ 11 * (2 ^ (p - 11) * 3 ^ d * v) = 2 ^ p * 3 ^ d * v by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, show 11 + (p - 11) = p by omega],
      show (3 : ℕ) ^ 4 * (2 ^ (p - 11) * 3 ^ d * v) = 2 ^ (p - 11) * 3 ^ (d + 4) * v by
        rw [pow_add]; ring] at ht
    exact ht
  have hr : shortcutStep^[19] (9 * c + 2) = oddShallow_minusSeven (p - 19) (d + 9) v := by
    have hx : 9 * c + 2 = 2 ^ 19 * (2 ^ (p - 19) * 3 ^ (d + 2) * v) - 1681 := by
      have h9 : (2 : ℕ) ^ 19 * (2 ^ (p - 19) * 3 ^ (d + 2) * v) =
          9 * (2 ^ p * 3 ^ d * v) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, show 19 + (p - 19) = p by omega, pow_add]; ring
      dsimp only [c]
      rw [h9, hprod]
      omega
    rw [hx]
    unfold oddShallow_minusSeven
    have ht := oddShallow_signed_replay 19 7 1681 7 (2 ^ (p - 19) * 3 ^ (d + 2) * v)
      (by positivity) (by decide) (by decide) (by decide) (by decide)
    rw [show (3 : ℕ) ^ 7 * (2 ^ (p - 19) * 3 ^ (d + 2) * v) =
        2 ^ (p - 19) * 3 ^ (d + 9) * v by
          rw [show d + 9 = (d + 2) + 7 by omega, pow_add]; ring] at ht
    exact ht
  unfold oddShallow_minusSeven_at
  have hl' := oddShallow_minusSeven_sameIndex hp hv (p - 11) (d + 4)
    ((2 * (i + 1)) % 3) ((i + 1 - 2 * ((2 * (i + 1)) % 3)) / 3)
    (by rw [oddShallow_minusSeven_index (i + 1) (by omega)]; omega)
  have hr' := oddShallow_minusSeven_sameIndex hp hv (p - 19) (d + 9)
    ((2 * i) % 3) ((i - 2 * ((2 * i) % 3)) / 3)
    (by rw [oddShallow_minusSeven_index i hi]; omega)
  exact hr'.symm.trans ((oddShallow_of_iterate hp hr).symm.trans
    (hcmp.symm.trans ((oddShallow_of_iterate hp hl).trans hl')))

set_option maxRecDepth 4096 in
private theorem oddShallow_minusSeven_seed {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hanchor : OddShallowAnchorAgreement P)
    {v : ℕ} (hvo : Odd v) (hvu : v % 3 ≠ 0) : P v ↔ P (oddShallow_minusSeven 9 8 v) := by
  let c := 37748736 * v - 79
  have hcmp : P c ↔ P (9 * c + 2) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hvo.pos.ne'
    have hc : 37748736 * t.succ - 79 = 37748657 + 37748736 * t := by omega
    dsimp only [c]
    rw [hc]
    exact oddShallow_anchor_progression hanchor t (by decide) (by decide) (by decide) (by decide)
  have hl : shortcutStep^[11] c = 2 ^ 11 * (3 ^ 5 * v) - 1 := by
    dsimp only [c]
    have h := oddShallow_signed_replay 11 3 79 1 (18432 * v)
      (by have := hvo.pos; positivity) (by decide) (by decide) (by decide) (by decide)
    rw [← mul_assoc, ← mul_assoc] at h
    rw [← mul_assoc]
    exact h
  have hr : shortcutStep^[13] (9 * c + 2) = oddShallow_minusSeven 9 8 v := by
    have hx : 9 * c + 2 = 2 ^ 13 * (41472 * v) - 709 := by
      have hv := hvo.pos
      have hc : c + 79 = 37748736 * v := by dsimp only [c]; omega
      rw [← mul_assoc, show (2 : ℕ) ^ 13 * 41472 = 9 * 37748736 by decide,
        mul_assoc, ← hc]
      omega
    rw [hx]
    have h := oddShallow_signed_replay 13 4 709 7 (41472 * v)
      (by have := hvo.pos; positivity) (by decide) (by decide) (by decide) (by decide)
    unfold oddShallow_minusSeven
    rw [← mul_assoc, ← mul_assoc, show (3 : ℕ) ^ 4 * 41472 = 2 ^ 9 * 3 ^ 8 by decide] at h
    simpa only [← mul_assoc] using h
  have hpad := adaptive_odd_shift 11 (3 ^ 5 * v) (by have := hvo.pos; positivity)
  have hp' : P c ↔ P (3 ^ 16 * v - 1) := by
    rw [show (3 : ℕ) ^ 11 * (3 ^ 5 * v) = 3 ^ 16 * v by ring] at hpad
    exact (oddShallow_of_iterate hp hl).trans (oddShallow_of_iterate hp hpad)
  exact (oddShallow_highPhase_from_anchors hp hanchor hvo hvu (by decide : 16 ≤ 16)).trans
    (hp'.symm.trans (hcmp.trans (oddShallow_of_iterate hp hr)))

private theorem oddShallow_minusSeven_highPhase {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hanchor : OddShallowAnchorAgreement P)
    {r s v : ℕ} (hvo : Odd v) (hvu : v % 3 ≠ 0) (hi : 36 ≤ 2 * r + 3 * s) :
    P v ↔ P (oddShallow_minusSeven r s v) := by
  have hchain (q : ℕ) : P (oddShallow_minusSeven_at 36 v) ↔
      P (oddShallow_minusSeven_at (36 + q) v) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      exact ih.trans (oddShallow_minusSeven_link hp hanchor hvo.pos (by omega : 36 ≤ 36 + q))
  have hphase (i : ℕ) (h : 36 ≤ i) :
      P (oddShallow_minusSeven_at 36 v) ↔ P (oddShallow_minusSeven_at i v) := by
    simpa only [show 36 + (i - 36) = i by omega] using hchain (i - 36)
  have hseed : P (oddShallow_minusSeven 9 8 v) ↔ P (oddShallow_minusSeven_at 42 v) := by
    unfold oddShallow_minusSeven_at
    exact oddShallow_minusSeven_sameIndex hp hvo.pos _ _ _ _ (by decide)
  have htarget : P (oddShallow_minusSeven_at (2 * r + 3 * s) v) ↔
      P (oddShallow_minusSeven r s v) := by
    unfold oddShallow_minusSeven_at
    apply oddShallow_minusSeven_sameIndex hp hvo.pos
    exact oddShallow_minusSeven_index _ hi
  exact (oddShallow_minusSeven_seed hp hanchor hvo hvu).trans
    (hseed.trans ((hphase 42 (by decide)).symm.trans ((hphase _ hi).trans htarget)))

/-- The fixed anchor comparisons give agreement whenever the binary and ternary
valuations of the shifted base have sum at least sixteen. -/
theorem shortcutInvariant_gapTwo_of_highMixedValuation {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hanchor : ∀ z : ℕ, z % 12 = 5 → ¬ 9 ∣ z + 1 → ¬ 2 ^ 25 ∣ (3 * z + 1) / 4 →
      (P z ↔ P (9 * z + 2))) {r s v : ℕ}
    (hvo : Odd v) (hvu : v % 3 ≠ 0) (hs : 0 < s) (hi : 16 ≤ r + s) :
    P (2 ^ r * 3 ^ s * v - 1) ↔ P (9 * (2 ^ r * 3 ^ s * v - 1) + 2) := by
  have hv := hvo.pos
  have hl := adaptive_odd_shift r (3 ^ s * v) (by positivity)
  rw [← mul_assoc, ← mul_assoc, ← pow_add] at hl
  have hleft := (oddShallow_of_iterate hp hl).trans
    (oddShallow_highPhase_from_anchors hp hanchor hvo hvu hi).symm
  have hx : 9 * (2 ^ r * 3 ^ s * v - 1) + 2 = oddShallow_minusSeven r (s + 2) v := by
    have h : 2 ^ r * 3 ^ (s + 2) * v = 9 * (2 ^ r * 3 ^ s * v) := by rw [pow_add]; ring
    have hz : 0 < 2 ^ r * 3 ^ s * v := by positivity
    unfold oddShallow_minusSeven
    rw [h]; omega
  rw [hx]
  exact hleft.trans (oddShallow_minusSeven_highPhase hp hanchor hvo hvu (by omega))

/-- Two different signed cycles suffice to recover the comparison on deep lifts
of the depth-two reference minus thirteen from the fixed anchors alone. -/
theorem shortcutInvariant_gapTwo_of_minusThirteenReplay {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hanchor : ∀ z : ℕ, z % 12 = 5 → ¬ 9 ∣ z + 1 → ¬ 2 ^ 25 ∣ (3 * z + 1) / 4 →
      (P z ↔ P (9 * z + 2))) {H s v : ℕ}
    (hvo : Odd v) (hvu : v % 3 ≠ 0) (hs : 0 < s) (hH : 21 ≤ H) :
    P (2 ^ H * 3 ^ s * v - 13) ↔ P (9 * (2 ^ H * 3 ^ s * v - 13) + 2) := by
  let z := 2 ^ H * 3 ^ s * v - 13
  have hv := hvo.pos
  have hl : shortcutStep^[4] z = oddShallow_minusSeven (H - 4) (s + 2) v := by
    have h := oddShallow_signed_replay 4 2 13 7 (2 ^ (H - 4) * 3 ^ s * v)
      (by positivity) (by decide) (by decide) (by decide) (by decide)
    have hbin : (2 : ℕ) ^ 4 * (2 ^ (H - 4) * 3 ^ s * v) = 2 ^ H * 3 ^ s * v := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, show 4 + (H - 4) = H by omega]
    have hter : (3 : ℕ) ^ 2 * (2 ^ (H - 4) * 3 ^ s * v) = 2 ^ (H - 4) * 3 ^ (s + 2) * v := by
      rw [pow_add]; ring
    rw [hbin, hter] at h
    exact h
  have hr : shortcutStep^[10] (9 * z + 2) = 2 ^ (H - 10) * 3 ^ (s + 4) * v - 1 := by
    have h := oddShallow_signed_replay 10 2 115 1 (2 ^ (H - 10) * 3 ^ (s + 2) * v)
      (by positivity) (by decide) (by decide) (by decide) (by decide)
    have he : (2 : ℕ) ^ 10 * (2 ^ (H - 10) * 3 ^ (s + 2) * v) = 9 * (2 ^ H * 3 ^ s * v) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, show 10 + (H - 10) = H by omega, pow_add]; ring
    have hinput : 9 * z + 2 = 2 ^ 10 * (2 ^ (H - 10) * 3 ^ (s + 2) * v) - 115 := by
      have ht : 13 ≤ (2 : ℕ) ^ H * 3 ^ s * v := by
        have hm : 16 ≤ (2 : ℕ) ^ H :=
          pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by decide) (show 4 ≤ H by omega)
        have hb : 2 ^ H ≤ 2 ^ H * 3 ^ s * v := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_right _ (by positivity)
        omega
      dsimp only [z]
      rw [he]
      omega
    rw [hinput]
    rw [show (3 : ℕ) ^ 2 * (2 ^ (H - 10) * 3 ^ (s + 2) * v) =
        2 ^ (H - 10) * 3 ^ (s + 4) * v by
          rw [show s + 4 = (s + 2) + 2 by omega, pow_add]; ring] at h
    exact h
  have hpad := adaptive_odd_shift (H - 10) (3 ^ (s + 4) * v) (by positivity)
  rw [← mul_assoc (2 ^ (H - 10)) (3 ^ (s + 4)) v,
    show (3 : ℕ) ^ (H - 10) * (3 ^ (s + 4) * v) =
      3 ^ (H - 10 + (s + 4)) * v by rw [pow_add _ (H - 10) (s + 4), mul_assoc]] at hpad
  have hl' := (oddShallow_of_iterate hp hl).trans
    (oddShallow_minusSeven_highPhase hp hanchor hvo hvu (by omega)).symm
  have hr' := (oddShallow_of_iterate hp hr).trans (oddShallow_of_iterate hp hpad)
  have hhigh := oddShallow_highPhase_from_anchors hp hanchor hvo hvu
    (show 16 ≤ H - 10 + (s + 4) by omega)
  exact hl'.trans (hhigh.trans hr'.symm)

private theorem oddShallow_scaled_replay (l k a b p d v : ℕ) (hv : 0 < v) (hp : l ≤ p)
    (ha : a ≤ 2 ^ l) (hb : b ≤ 3 ^ k)
    (hbase : shortcutStep^[l] (2 ^ l - a) = 3 ^ k - b)
    (hslope : shortcutSlope l (2 ^ l - a) = 3 ^ k) :
    shortcutStep^[l] (2 ^ p * 3 ^ d * v - a) = 2 ^ (p - l) * 3 ^ (d + k) * v - b := by
  have h := oddShallow_signed_replay l k a b (2 ^ (p - l) * 3 ^ d * v)
    (by positivity) ha hb hbase hslope
  have hbin : (2 : ℕ) ^ l * (2 ^ (p - l) * 3 ^ d * v) = 2 ^ p * 3 ^ d * v := by
    calc
      _ = (2 ^ l * 2 ^ (p - l)) * 3 ^ d * v := by ring
      _ = _ := by rw [← pow_add, show l + (p - l) = p by omega]
  have hter : (3 : ℕ) ^ k * (2 ^ (p - l) * 3 ^ d * v) =
      2 ^ (p - l) * 3 ^ (d + k) * v := by rw [pow_add]; ring
  rwa [hbin, hter] at h

private theorem oddShallow_minus79_left {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {p d v : ℕ} (hv : 0 < v) (hp₁ : 11 ≤ p) :
    P (2 ^ p * 3 ^ d * v - 79) ↔ P (3 ^ (p - 11 + (d + 3)) * v - 1) := by
  have hl := oddShallow_scaled_replay 11 3 79 1 p d v hv hp₁
    (by decide) (by decide) (by decide) (by decide)
  have h := adaptive_odd_shift (p - 11) (3 ^ (d + 3) * v) (by positivity)
  rw [← mul_assoc (2 ^ (p - 11)) (3 ^ (d + 3)) v,
    show (3 : ℕ) ^ (p - 11) * (3 ^ (d + 3) * v) =
      3 ^ (p - 11 + (d + 3)) * v by rw [pow_add _ (p - 11) (d + 3), mul_assoc]] at h
  exact (oddShallow_of_iterate hp hl).trans (oddShallow_of_iterate hp h)

private theorem oddShallow_shifted_companion {p d a v : ℕ} (ha : 0 < a)
    (hsize : a ≤ 2 ^ p * 3 ^ d * v) :
    9 * (2 ^ p * 3 ^ d * v - a) + 2 = 2 ^ p * 3 ^ (d + 2) * v - (9 * a - 2) := by
  have he : (2 : ℕ) ^ p * 3 ^ (d + 2) * v = 9 * (2 ^ p * 3 ^ d * v) := by
    rw [pow_add]
    ring
  rw [he]
  omega

private theorem oddShallow_minus79_right {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {p d v : ℕ} (hv : 0 < v) (hp₁ : 13 ≤ p) :
    P (9 * (2 ^ p * 3 ^ d * v - 79) + 2) ↔ P (oddShallow_minusSeven (p - 13) (d + 6) v) := by
  have ha : 79 ≤ 2 ^ p * 3 ^ d * v := by
    have h : 2 ^ 13 ≤ (2 : ℕ) ^ p := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hp₁
    calc
      79 ≤ 2 ^ 13 := by decide
      _ ≤ 2 ^ p := h
      _ ≤ _ := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  rw [oddShallow_shifted_companion (by decide : 0 < 79) ha]
  have h := oddShallow_scaled_replay 13 4 709 7 p (d + 2) v hv hp₁
    (by decide) (by decide) (by decide) (by decide)
  exact oddShallow_of_iterate hp h

/-- A lift near minus seventy-nine with the displayed binary and ternary
precision can be recovered from two strictly smaller anchor comparisons. -/
theorem shortcutInvariant_gapTwo_minusSeventyNine_of_smallerAnchors {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (hz : (2 ^ 13 * 3 ^ 14) ∣ z + 79)
    (hsmall : ∀ w : ℕ, w < z → w % 12 = 5 → ¬ 9 ∣ w + 1 → ¬ 2 ^ 25 ∣ (3 * w + 1) / 4 →
      (P w ↔ P (9 * w + 2))) : P z ↔ P (9 * z + 2) := by
  obtain ⟨v, hv⟩ := hz
  have hvp : 0 < v := by
    by_contra! h
    have hv0 : v = 0 := by omega
    rw [hv0, mul_zero] at hv
    omega
  have hz : z = 2 ^ 13 * 3 ^ 14 * v - 79 := by omega
  let a := 2 ^ 14 * 3 ^ 13 * v - 79
  let b := 2 ^ 32 * 3 ^ 2 * v - 187
  have halo : a < z := by
    norm_num [a, hz]
    omega
  have hblo : b < z := by
    norm_num [b, hz]
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hvp.ne'
  have ha : a = 26121387953 + 26121388032 * t := by
    norm_num [a, ht, Nat.succ_eq_add_one, mul_add]
    omega
  have hb : b = 38654705477 + 38654705664 * t := by
    norm_num [b, ht, Nat.succ_eq_add_one, mul_add]
    omega
  have hc₁ : P a ↔ P (9 * a + 2) := by
    have h := oddShallow_anchor_progression_conditions (a := 26121387953)
      (b := 26121388032) t (by decide) (by decide) (by decide) (by decide)
    rw [← ha] at h
    exact hsmall a halo h.1 h.2.1 h.2.2
  have hc₂ : P b ↔ P (9 * b + 2) := by
    have h := oddShallow_anchor_progression_conditions (a := 38654705477)
      (b := 38654705664) t (by decide) (by decide) (by decide) (by decide)
    rw [← hb] at h
    exact hsmall b hblo h.1 h.2.1 h.2.2
  have hlz : P z ↔ P (3 ^ 19 * v - 1) := by
    rw [hz]
    exact oddShallow_minus79_left hp hvp (by decide)
  have hla : P a ↔ P (3 ^ 19 * v - 1) := oddShallow_minus79_left hp hvp (by decide)
  have hrz : P (9 * z + 2) ↔ P (oddShallow_minusSeven 0 20 v) := by
    rw [hz]
    exact oddShallow_minus79_right hp hvp (by decide)
  have hra : P (9 * a + 2) ↔ P (oddShallow_minusSeven 1 19 v) :=
    oddShallow_minus79_right hp hvp (by decide)
  have hlb : P b ↔ P (oddShallow_minusSeven 21 6 v) := by
    apply oddShallow_of_iterate hp
    exact oddShallow_scaled_replay 11 4 187 7 32 2 v hvp
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrb : P (9 * b + 2) ↔ P (oddShallow_minusSeven 13 11 v) := by
    have hsz : 187 ≤ (2 : ℕ) ^ 32 * 3 ^ 2 * v := by norm_num; omega
    unfold b
    rw [oddShallow_shifted_companion (by decide : 0 < 187) hsz]
    apply oddShallow_of_iterate hp
    exact oddShallow_scaled_replay 19 7 1681 7 32 4 v hvp
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbridge₁ := oddShallow_minusSeven_sameIndex hp hvp 1 19 13 11 (by decide)
  have hbridge₂ := oddShallow_minusSeven_sameIndex hp hvp 21 6 0 20 (by decide)
  exact hlz.trans (hla.symm.trans (hc₁.trans (hra.trans
    (hbridge₁.trans (hrb.symm.trans (hc₂.symm.trans (hlb.trans (hbridge₂.trans hrz.symm))))))))


private theorem oddShallow_scaled_companion_replay (l k a b p d v : ℕ)
    (hv : 0 < v) (hp : l ≤ p) (ha : 0 < a) (hsize : a ≤ 2 ^ p * 3 ^ d * v)
    (hfit : 9 * a - 2 ≤ 2 ^ l) (hb : b ≤ 3 ^ k)
    (hbase : shortcutStep^[l] (2 ^ l - (9 * a - 2)) = 3 ^ k - b)
    (hslope : shortcutSlope l (2 ^ l - (9 * a - 2)) = 3 ^ k) :
    shortcutStep^[l] (9 * (2 ^ p * 3 ^ d * v - a) + 2) =
      2 ^ (p - l) * 3 ^ ((d + 2) + k) * v - b := by
  rw [oddShallow_shifted_companion ha hsize]
  exact oddShallow_scaled_replay l k (9 * a - 2) b p (d + 2) v hv hp hfit hb hbase hslope

private theorem oddShallow_minusOne_pad {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (r s v : ℕ) (hv : 0 < v) :
    P (2 ^ r * 3 ^ s * v - 1) ↔ P (3 ^ (r + s) * v - 1) := by
  have h := adaptive_odd_shift r (3 ^ s * v) (by positivity)
  rw [← mul_assoc (2 ^ r) (3 ^ s) v,
    ← mul_assoc (3 ^ r) (3 ^ s) v, ← pow_add] at h
  exact oddShallow_of_iterate hp h


private theorem oddShallow_dyadic_anchor_comparisons {P : ℕ → Prop} {z D E A : ℕ}
    (hz : z = D - 79) (hzclass : z % 12 = 5) (hzternary : (z + 1) % 9 ≠ 0)
    (hDE : D = 16 * E) (hD : 115 ≤ D) (hA : 79 ≤ A) (hAE : A + 12 < D)
    (hmE : E % 32 = 0) (hmA : A % 288 = 0)
    (hsmall : ∀ w : ℕ, w < z → w % 12 = 5 → ¬ 9 ∣ w + 1 → ¬ 2 ^ 25 ∣ (3 * w + 1) / 4 →
      (P w ↔ P (9 * w + 2))) :
    (P (D - 115) ↔ P (9 * (D - 115) + 2)) ∧
    (P (A - 79) ↔ P (9 * (A - 79) + 2)) ∧
    (P (A - 67) ↔ P (9 * (A - 67) + 2)) ∧
    (P (E - 7) ↔ P (9 * (E - 7) + 2)) := by
  have hcmp (w : ℕ) (hlo : w < z) (h12 : w % 12 = 5) (h9 : (w + 1) % 9 ≠ 0)
      (h32 : (3 * w + 1) % 32 ≠ 0) : P w ↔ P (9 * w + 2) := by
    apply hsmall w hlo h12
    · simpa only [Nat.dvd_iff_mod_eq_zero] using h9
    · intro h
      have h8 : 8 ∣ (3 * w + 1) / 4 := (by decide : 8 ∣ (2 : ℕ) ^ 25).trans h
      clear h
      obtain ⟨q, hq⟩ := h8
      have h4 : (3 * w + 1) % 4 = 0 := by omega
      have hl := Nat.mod_add_div (3 * w + 1) 4
      rw [h4, zero_add, hq] at hl
      exact h32 (Nat.mod_eq_zero_of_dvd ⟨q, by rw [← hl]; ring⟩)
  have he3 : E % 3 = 0 := by omega
  have he9 : D % 9 = E % 9 := by omega
  exact ⟨hcmp _ (by omega) (by omega) (by omega) (by omega),
    hcmp _ (by omega) (by omega) (by omega) (by omega),
    hcmp _ (by omega) (by omega) (by omega) (by omega),
    hcmp _ (by omega) (by omega) (by omega) (by omega)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Every sufficiently deep dyadic lift at minus seventy-nine in the anchor
band follows from comparisons at four smaller bases in that band. -/
theorem shortcutInvariant_gapTwo_minusSeventyNine_of_dyadicPrecision {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (hz : 2 ^ 37 ∣ z + 79)
    (hzclass : z % 12 = 5) (hzternary : ¬ 9 ∣ z + 1)
    (hsmall : ∀ w : ℕ, w < z → w % 12 = 5 → ¬ 9 ∣ w + 1 → ¬ 2 ^ 25 ∣ (3 * w + 1) / 4 →
      (P w ↔ P (9 * w + 2))) : P z ↔ P (9 * z + 2) := by
  obtain ⟨v, hv⟩ := hz
  change z + 79 = 137438953472 * v at hv
  have hvp : 0 < v := by
    rcases Nat.eq_zero_or_pos v with hv0 | hpos
    · simp [hv0] at hv
    · exact hpos
  let D := 137438953472 * v
  let E := 8589934592 * v
  let A := 92876046336 * v
  let a := D - 115
  let b := A - 79
  let c := A - 67
  let d := E - 7
  have hz : z = D - 79 := by
    change z = 137438953472 * v - 79
    rw [← hv, Nat.add_sub_cancel]
  clear hv
  have hDE : D = 16 * E := by dsimp only [D, E]; ring
  have hD : 115 ≤ D := (by decide : 115 ≤ 137438953472).trans (Nat.le_mul_of_pos_right _ hvp)
  have hE : 7 ≤ E := (by decide : 7 ≤ 8589934592).trans (Nat.le_mul_of_pos_right _ hvp)
  have hA : 79 ≤ A := (by decide : 79 ≤ 92876046336).trans (Nat.le_mul_of_pos_right _ hvp)
  have hAE : A + 12 < D := by
    calc
      A + 12 ≤ A + 12 * v := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hvp) _
      _ = (92876046336 + 12) * v := by rw [add_mul]
      _ < D := Nat.mul_lt_mul_of_pos_right (by decide) hvp
  have hmE : E % 32 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨268435456 * v, ?_⟩
    dsimp only [E]
    ring
  have hmA : A % 288 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨322486272 * v, ?_⟩
    dsimp only [A]
    ring
  rw [Nat.dvd_iff_mod_eq_zero] at hzternary
  obtain ⟨ha, hb, hc, hd⟩ := oddShallow_dyadic_anchor_comparisons
    hz hzclass hzternary hDE hD hA hAE hmE hmA hsmall
  have hzL : P z ↔ P (3 ^ 29 * v - 1) := by
    rw [hz]
    exact oddShallow_minus79_left hp (p := 37) (d := 0) hvp (by decide)
  have hzR : P (9 * z + 2) ↔ P (oddShallow_minusSeven 24 6 v) := by
    rw [hz]
    exact oddShallow_minus79_right hp (p := 37) (d := 0) hvp (by decide)
  have haL : P a ↔ P (3 ^ 29 * v - 1) := by
    have h := oddShallow_scaled_replay 10 2 115 1 37 0 v hvp
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (oddShallow_of_iterate hp h).trans (oddShallow_minusOne_pad hp 27 2 v hvp)
  have haR : P (9 * a + 2) ↔ P (3 ^ 22 * v - 1) := by
    have h := oddShallow_scaled_companion_replay 29 12 115 1 37 0 v hvp
      (by decide) (by decide) hD (by decide) (by decide) (by decide) (by decide)
    exact (oddShallow_of_iterate hp h).trans (oddShallow_minusOne_pad hp 8 14 v hvp)
  have hbL : P b ↔ P (3 ^ 22 * v - 1) :=
    oddShallow_minus79_left hp (p := 19) (d := 11) hvp (by decide)
  have hbR : P (9 * b + 2) ↔ P (oddShallow_minusSeven 6 17 v) :=
    oddShallow_minus79_right hp (p := 19) (d := 11) hvp (by decide)
  have hcL : P c ↔ P (2 ^ 6 * 3 ^ 18 * v - 17) := by
    exact oddShallow_of_iterate hp (oddShallow_scaled_replay 13 7 67 17 19 11 v hvp
      (by decide) (by decide) (by decide) (by decide) (by decide))
  have hcR : P (9 * c + 2) ↔ P (oddShallow_minusSeven 0 21 v) := by
    exact oddShallow_of_iterate hp (oddShallow_scaled_companion_replay 19 8 67 7 19 11 v hvp
      (by decide) (by decide) ((by decide : 67 ≤ 79).trans hA)
      (by decide) (by decide) (by decide) (by decide))
  have hdR : P (9 * d + 2) ↔ P (2 ^ 6 * 3 ^ 18 * v - 17) := by
    have h := oddShallow_scaled_companion_replay 16 9 7 17 33 0 v hvp
      (by decide) (by decide) hE (by decide) (by decide) (by decide) (by decide)
    have hperiod := oddShallow_scaled_replay 11 7 17 17 17 11 v hvp
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (oddShallow_of_iterate hp h).trans (oddShallow_of_iterate hp hperiod)
  have hmiddle := oddShallow_minusSeven_sameIndex hp hvp 6 17 0 21 (by decide)
  have hlast := oddShallow_minusSeven_sameIndex hp hvp 33 0 24 6 (by decide)
  calc
    P z ↔ P a := hzL.trans haL.symm
    _ ↔ P (9 * a + 2) := ha
    _ ↔ P b := haR.trans hbL.symm
    _ ↔ P (9 * b + 2) := hb
    _ ↔ P (9 * c + 2) := hbR.trans (hmiddle.trans hcR.symm)
    _ ↔ P c := hc.symm
    _ ↔ P (9 * d + 2) := hcL.trans hdR.symm
    _ ↔ P d := hd.symm
    _ ↔ P (9 * z + 2) := hlast.trans hzR.symm

/-- An even number of actual upper halvings exposes a smaller odd parent
whenever the displayed size bound holds in the original starting value. -/
theorem shortcutInvariant_gapTwo_depthOne_of_smallerUpperParent {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {k e v q r a : ℕ}
    (hy : 9 * k + 4 = 2 ^ e * v) (hv : Odd v)
    (hq : q = e + 3 ∨ (q = e + 4 ∧ (3 ^ (e + 3) * v) % 4 = 3))
    (hr : Even r) (hrpos : 0 < r) (hdiv : 2 ^ r ∣ 3 ^ q * v - 1)
    (hsize : 3 ^ q * v ≤ 3 * 2 ^ (r - 1) * a)
    (hsmall : ∀ b : ℕ, 0 < b → b < a → Odd b → P b) : P (9 * (12 * k + 5) + 2) := by
  have hstart := (oddShallow_first_exit k).2
  rw [hy] at hstart
  have hshift := adaptive_odd_shift e (27 * v) (by have := hv.pos; positivity)
  rw [show (2 : ℕ) ^ e * (27 * v) = 27 * (2 ^ e * v) by ring,
    show (3 : ℕ) ^ e * (27 * v) = 3 ^ (e + 3) * v by rw [pow_add]; ring] at hshift
  have hphase : P (3 ^ (e + 3) * v - 1) ↔ P (3 ^ q * v - 1) := by
    rcases hq with hq | ⟨hq, hflip⟩
    · rw [hq]
    · have heq : (3 : ℕ) ^ (e + 4) * v = 3 * (3 ^ (e + 3) * v) := by
        rw [show e + 4 = (e + 3) + 1 by omega, pow_succ]
        ring
      rw [hq, heq]
      exact adaptive_free_phase hp hflip
  have hqpos : 0 < q := by rcases hq with h | ⟨h, _⟩ <;> omega
  obtain ⟨Y, hY⟩ := hdiv
  have hNpos : 0 < 3 ^ q * v := by have := hv.pos; positivity
  have hNmod : (3 ^ q * v) % 3 = 0 := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (dvd_pow_self 3 hqpos.ne') v)
  have hpowmod : (2 : ℕ) ^ r % 3 = 1 := by
    obtain ⟨t, ht⟩ := hr
    rw [show r = 2 * t by omega, pow_mul, Nat.pow_mod]
    norm_num
  have hYmod : Y % 3 = 2 := by
    have hres := congrArg (fun m : ℕ => m % 3) hY
    change (3 ^ q * v - 1) % 3 = (2 ^ r * Y) % 3 at hres
    rw [Nat.mul_mod, hpowmod, one_mul, Nat.mod_mod] at hres
    omega
  let l := Y / 3
  let b := 2 * l + 1
  have hl : Y = 3 * l + 2 := by dsimp only [l]; omega
  have hb : Odd b := ⟨l, by rfl⟩
  have hby : shortcutStep b = Y := by
    have hodd : ¬ Even b := by rw [Nat.even_iff]; dsimp only [b]; omega
    rw [shortcutStep, ite_eq_right hodd]
    dsimp only [b]
    omega
  have hr' : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by
    rw [← pow_succ, show r - 1 + 1 = r by omega]
  have hYsize : (2 : ℕ) ^ (r - 1) * (2 * Y) < 2 ^ (r - 1) * (3 * a) := by
    have ht : 2 ^ (r - 1) * (2 * Y) = 3 ^ q * v - 1 := by rw [hY, hr', mul_assoc]
    rw [ht, show (2 : ℕ) ^ (r - 1) * (3 * a) = 3 * 2 ^ (r - 1) * a by ring]
    omega
  have hlt : 2 * Y < 3 * a := Nat.lt_of_mul_lt_mul_left hYsize
  have hbpos : 0 < b := hb.pos
  have hblt : b < a := by dsimp only [b]; omega
  have hYlabel : P Y := by
    rw [← hby]
    exact (hp b).mp (hsmall b hbpos hblt hb)
  have hlast : P (3 ^ q * v - 1) ↔ P Y := by rw [hY]; exact oddShallow_halve hp r Y
  exact ((oddShallow_of_iterate hp hstart).trans
    ((oddShallow_of_iterate hp hshift).trans (hphase.trans hlast))).mpr hYlabel

/-- The short depth-one exit gives a smaller odd origin on either displayed
residue class when the initial first-exit run parameter is one or two. -/
theorem shortcutInvariant_physicalGapTwo_shortOddExit_of_smallRun {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {j u k : ℕ}
    (hj : j = 1 ∨ j = 2) (hfirst : 3 ^ j * u = 4 * (12 * k + 5) + 1)
    (hexit : (9 * k + 4) % 4 = 3 ∨ (9 * k + 4) % 16 = 1)
    (hsmall : ∀ b : ℕ, 0 < b → b < 2 ^ (j + 1) * u - 1 → Odd b → P b) :
    P (2 ^ (j + 1) * u - 1) := by
  let a := 2 ^ (j + 1) * u - 1
  let v := 9 * k + 4
  have hu : 0 < u := by
    by_contra! h
    have hu0 : u = 0 := by omega
    simp [hu0] at hfirst
  have hv : Odd v := by
    rw [Nat.odd_iff]
    rcases hexit with h | h <;> dsimp only [v] <;> omega
  have hrel : 3 ^ (j + 1) * u + 1 = 16 * v := by
    rw [pow_succ, show (3 : ℕ) ^ j * 3 * u = 3 * (3 ^ j * u) by ring, hfirst]
    dsimp only [v]
    ring
  have hprice : 9 * v ≤ 2 * a := by
    dsimp only [a]
    rcases hj with hj | hj
    · rw [hj] at hrel ⊢
      norm_num at hrel ⊢
      omega
    · rw [hj] at hrel hfirst ⊢
      norm_num at hrel hfirst ⊢
      have hvpos : 4 ≤ v := by dsimp only [v]; omega
      have hu' : 4 ≤ u := by omega
      omega
  have hhigh : P (9 * (12 * k + 5) + 2) := by
    rcases hexit with h3 | h16
    · change v % 4 = 3 at h3
      have hdiv : 2 ^ 2 ∣ 3 ^ 3 * v - 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        norm_num
        omega
      exact shortcutInvariant_gapTwo_depthOne_of_smallerUpperParent hp
        (k := k) (e := 0) (v := v) (q := 3) (r := 2) (a := a) (by simp [v]) hv
        (Or.inl rfl) (by decide) (by decide) hdiv (by norm_num; omega) hsmall
    · change v % 16 = 1 at h16
      have hflip : (3 ^ (0 + 3) * v) % 4 = 3 := by norm_num; omega
      have hdiv : 2 ^ 4 ∣ 3 ^ 4 * v - 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        norm_num
        omega
      exact shortcutInvariant_gapTwo_depthOne_of_smallerUpperParent hp
        (k := k) (e := 0) (v := v) (q := 4) (r := 4) (a := a) (by simp [v]) hv
        (Or.inr ⟨rfl, hflip⟩) (by decide) (by decide) hdiv (by norm_num; omega) hsmall
  have hmod : (3 ^ j * u) % 4 = 1 := by rw [hfirst]; omega
  have hEnd := (allOddExitTwo_endpoints hu hmod).1
  rw [show (3 ^ j * u) / 4 = 12 * k + 5 by rw [hfirst]; omega] at hEnd
  exact (oddShallow_of_iterate hp hEnd).mpr hhigh

/-- Two additional odd inputs at the first exit allow removal of two
inputs from the initial odd run while preserving the eventual endpoint. -/
theorem shortcut_physicalGapTwo_shortOddExit_shiftTwo {j u : ℕ} (hj : 2 ≤ j) (hu : 0 < u)
    (hexit : (3 ^ (j - 1) * u) % 4096 = 3447) :
    let a := 2 ^ (j + 1) * u - 1
    let b := 2 ^ (j - 1) * u - 1
    0 < b ∧ b < a ∧ shortcutStep^[12 + (j + 1)] a = shortcutStep^[12 + (j - 1)] b := by
  let M := 3 ^ (j - 1) * u
  let k := M / 4096
  have hM : M = 3447 + 2 ^ 12 * k := by
    dsimp only [k]
    change M % 4096 = 3447 at hexit
    norm_num
    omega
  have hpow : j + 1 = (j - 1) + 2 := by omega
  have h3 : 3 ^ (j + 1) * u = 9 * M := by
    rw [hpow, pow_add]
    dsimp only [M]
    norm_num
    ring
  have hbsize : 2 ≤ 2 ^ (j - 1) * u := by
    calc
      2 = (2 : ℕ) ^ 1 := by decide
      _ ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hu
  have h2 : 2 ^ (j + 1) * u = 4 * (2 ^ (j - 1) * u) := by
    rw [hpow, pow_add]
    norm_num
    ring
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  rw [iterate_add_apply shortcutStep 12 (j + 1), iterate_add_apply shortcutStep 12 (j - 1),
    adaptive_odd_shift (j + 1) u hu,
    adaptive_odd_shift (j - 1) u hu, h3]
  change shortcutStep^[12] (9 * M - 1) = shortcutStep^[12] (M - 1)
  rw [show 9 * M - 1 = 31022 + 2 ^ 12 * (9 * k) by rw [hM]; norm_num; omega,
    show M - 1 = 3446 + 2 ^ 12 * k by rw [hM]; norm_num,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[12] 31022 = 614 by decide,
    show shortcutStep^[12] 3446 = 614 by decide,
    show shortcutSlope 12 31022 = 81 by decide, show shortcutSlope 12 3446 = 729 by decide]
  ring

private structure UpperExitProgression where
  modulus : ℕ
  residue : ℕ
  links : List ComparisonLink
  finish : ℕ × ℕ

private def UpperExitProgression.base (r : UpperExitProgression) : AffineState :=
  ⟨12 * r.residue + 5, 12 * r.modulus⟩

private def UpperExitProgression.allowed (r : UpperExitProgression) (s : AffineState) : Bool :=
  decide (s.origin % 3 = 2 ∧ 3 ∣ s.slope ∧ s.origin < r.base.origin ∧ s.slope ≤ r.base.slope)

private def UpperExitProgression.valid (r : UpperExitProgression) : Bool :=
  decide (r.modulus ∣ 128) &&
    checkChainWith r.allowed r.base.companion r.finish r.links r.base

private def upperExitProgressions : List UpperExitProgression := [
  ⟨32, 3, [⟨⟨5, 48⟩, true, 7, 4⟩, ⟨⟨2, 24⟩, false, 4, 3⟩, ⟨⟨14, 144⟩, true, 3, 4⟩, ⟨⟨26, 243⟩, false, 4, 0⟩], (0, 7)⟩,
  ⟨32, 11, [⟨⟨29, 81⟩, true, 7, 0⟩, ⟨⟨77, 216⟩, false, 0, 3⟩], (3, 7)⟩,
  ⟨64, 19, [⟨⟨74, 243⟩, true, 8, 0⟩, ⟨⟨131, 432⟩, false, 0, 4⟩], (4, 8)⟩,
  ⟨64, 51, [⟨⟨347, 432⟩, false, 8, 4⟩], (4, 8)⟩,
  ⟨32, 27, [⟨⟨185, 216⟩, false, 7, 3⟩], (3, 7)⟩,
  ⟨16, 15, [⟨⟨26, 27⟩, true, 6, 0⟩, ⟨⟨104, 108⟩, false, 0, 2⟩], (2, 6)⟩,
  ⟨32, 7, [⟨⟨50, 216⟩, false, 7, 3⟩], (3, 7)⟩,
  ⟨64, 55, [⟨⟨374, 432⟩, false, 8, 4⟩], (4, 8)⟩,
  ⟨128, 23, [⟨⟨158, 864⟩, false, 9, 5⟩], (5, 9)⟩]

set_option maxRecDepth 4096 in
private theorem upperExitProgressions_valid : upperExitProgressions.all UpperExitProgression.valid = true := by
  decide

set_option maxRecDepth 4096 in
private theorem upperExitProgressions_cover :
    (List.range 128).all (fun k =>
      !(decide ((243 * k + 107) % 4 = 0 ∧ (243 * k + 107) % 128 ≠ 0)) ||
        upperExitProgressions.any (fun r => decide (k % r.modulus = r.residue))) = true := by
  decide

/-- At depth one, every upper exit with at least two halvings follows
from comparisons with strictly smaller admissible bases. -/
theorem shortcutInvariant_gapTwo_depthOne_of_twoUpperHalvings {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ)
    (hdiv : 4 ∣ 27 * (9 * k + 4) - 1)
    (hsmall : ∀ w : ℕ, w < 12 * k + 5 → w % 3 = 2 → (P w ↔ P (9 * w + 2))) :
    P (12 * k + 5) ↔ P (9 * (12 * k + 5) + 2) := by
  by_cases h7 : 2 ^ 7 ∣ 27 * (9 * k + 4) - 1
  · exact shortcutInvariant_gapTwo_depthOne_of_sevenUpperHalvings hp k h7 hsmall
  let v := k % 128
  have hv : v < 128 := Nat.mod_lt _ (by decide)
  have hvform : k = v + 128 * (k / 128) := (Nat.mod_add_div k 128).symm
  have hY : 27 * (9 * k + 4) - 1 = 243 * k + 107 := by omega
  rw [hY, Nat.dvd_iff_mod_eq_zero] at hdiv h7
  norm_num at h7
  have h4v : (243 * v + 107) % 4 = 0 := by omega
  have h7v : (243 * v + 107) % 128 ≠ 0 := by omega
  have hc := List.all_eq_true.mp upperExitProgressions_cover v (List.mem_range.mpr hv)
  have htest : decide ((243 * v + 107) % 4 = 0 ∧ (243 * v + 107) % 128 ≠ 0) = true := by
    simp [h4v, h7v]
  simp only [htest, Bool.not_true, Bool.false_or] at hc
  obtain ⟨r, hrmem, hrfit⟩ := List.any_eq_true.mp hc
  have hfit : v % r.modulus = r.residue := of_decide_eq_true hrfit
  have hrow := List.all_eq_true.mp upperExitProgressions_valid r hrmem
  change (_ && _) = true at hrow
  rw [Bool.and_eq_true] at hrow
  obtain ⟨hm, hchain⟩ := hrow
  have hmodulus : r.modulus ∣ 128 := of_decide_eq_true hm
  have hk : k % r.modulus = r.residue := by
    dsimp only [v] at hfit
    rwa [Nat.mod_mod_of_dvd _ hmodulus] at hfit
  let t := k / r.modulus
  have hrep : r.residue + r.modulus * t = k := by
    simpa only [hk, t] using (Nat.mod_add_div k r.modulus)
  have hbase : r.base.eval t = 12 * k + 5 := by
    calc
      _ = 12 * (r.residue + r.modulus * t) + 5 := by
        dsimp only [UpperExitProgression.base, AffineState.eval]
        ring
      _ = _ := by rw [hrep]
  have hlabels (s : AffineState) (hs : r.allowed s = true) :
      P (s.eval t) ↔ P (s.companion.eval t) := by
    obtain ⟨h3, hdiv, hlo, hsl⟩ :
        s.origin % 3 = 2 ∧ 3 ∣ s.slope ∧ s.origin < r.base.origin ∧ s.slope ≤ r.base.slope :=
      of_decide_eq_true hs
    have halt : s.eval t < r.base.eval t := by
      dsimp only [AffineState.eval]
      exact add_lt_add_of_lt_of_le hlo (Nat.mul_le_mul_right t hsl)
    have has : (s.eval t) % 3 = 2 := by
      obtain ⟨b, hb⟩ := hdiv
      rw [AffineState.eval, hb, mul_assoc]
      omega
    rw [AffineState.companion_eval]
    exact hsmall _ (hbase ▸ halt) has
  have he := chain_label_with hp hchain t hlabels
  rwa [AffineState.companion_eval, hbase] at he

/-- The one-halving residual has lower state ten modulo twenty-seven
and its upper state is twenty-seven times that state minus seven. -/
theorem shortcutInvariant_gapTwo_oneUpperHalving_iff {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ) :
    (P (17 + 48 * t) ↔ P (9 * (17 + 48 * t) + 2)) ↔
      (P (10 + 27 * t) ↔ P (27 * (10 + 27 * t) - 7)) := by
  have hl : shortcutStep^[4] (17 + 48 * t) = 10 + 27 * t := by
    rw [show 17 + 48 * t = 17 + 2 ^ 4 * (3 * t) by ring, shortcutIterate_add_pow,
      show shortcutStep^[4] 17 = 10 by decide, show shortcutSlope 4 17 = 9 by decide]
    ring
  have hr : shortcutStep^[4] (9 * (17 + 48 * t) + 2) = 27 * (10 + 27 * t) - 7 := by
    rw [show 9 * (17 + 48 * t) + 2 = 155 + 2 ^ 4 * (27 * t) by ring, shortcutIterate_add_pow,
      show shortcutStep^[4] 155 = 263 by decide, show shortcutSlope 4 155 = 27 by decide]
    omega
  exact iff_congr (oddShallow_of_iterate hp hl) (oddShallow_of_iterate hp hr)

private theorem oddShallow_lowerMinusSevenPhases {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (t j v : ℕ) (hv : 0 < v)
    (hw : 10 + 27 * t = 2 ^ (j + 4) * v)
    (hsmall : ∀ c < 17 + 48 * t, c % 3 = 2 → (P c ↔ P (9 * c + 2))) :
    (P v ↔ P (oddShallow_minusSeven j 5 v)) ∧
      (P v ↔ P (oddShallow_minusSeven (j + 2) 3 v)) := by
  let A := 2 ^ j * v
  have hs : 16 * A = 10 + 27 * t := by
    rw [hw, pow_add]
    dsimp only [A]
    ring
  let k := A / 9
  have hA : A = 9 * k + 4 := by dsimp only [k]; omega
  obtain ⟨hl, hr⟩ := oddShallow_first_exit k
  have hc := hsmall (12 * k + 5) (by omega) (by omega)
  have he : P A ↔ P (27 * A - 1) := by
    rw [hA]
    exact (oddShallow_of_iterate hp hl).symm.trans (hc.trans (oddShallow_of_iterate hp hr))
  have hphase := (oddShallow_exit_iff hp 3 j v hv).mp he
  have hpay (r s : ℕ) (hs₀ : 0 < s) (hindex : r + s = j + 3)
      (hb : 2 ^ r * 3 ^ s * v - 1 < 17 + 48 * t) :
      P v ↔ P (oddShallow_minusSeven r (s + 2) v) := by
    let b := 2 ^ r * 3 ^ s * v
    have hb₀ : 0 < b := by dsimp only [b]; positivity
    have hb₃ : 3 ∣ b := by
      dsimp only [b]
      rw [show s = s - 1 + 1 by omega, pow_succ]
      exact ⟨2 ^ r * 3 ^ (s - 1) * v, by ring⟩
    have hcmp := hsmall (b - 1) hb (by have h := Nat.mod_eq_zero_of_dvd hb₃; omega)
    have hleft : shortcutStep^[r] (b - 1) = 3 ^ (j + 3) * v - 1 := by
      have h := adaptive_odd_shift r (3 ^ s * v) (by positivity)
      rw [← mul_assoc, ← mul_assoc, ← pow_add, hindex] at h
      exact h
    have hright : 9 * (b - 1) + 2 = oddShallow_minusSeven r (s + 2) v := by
      unfold oddShallow_minusSeven
      rw [pow_add, show (2 : ℕ) ^ r * (3 ^ s * 3 ^ 2) * v = 9 * b by dsimp only [b]; ring]
      omega
    rw [hright] at hcmp
    exact hphase.trans ((oddShallow_of_iterate hp hleft).symm.trans hcmp)
  refine ⟨hpay j 3 (by decide) rfl ?_, hpay (j + 2) 1 (by decide) (by omega) ?_⟩
  · rw [show (2 : ℕ) ^ j * 3 ^ 3 * v = 27 * A by dsimp only [A]; ring]
    omega
  · rw [show (2 : ℕ) ^ (j + 2) * 3 ^ 1 * v = 12 * A by dsimp only [A]; rw [pow_add]; ring]
    omega

private theorem oddShallow_minusSeven_partial {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {s v : ℕ} (hu : 4 ≤ 3 ^ s * v) :
    (P (oddShallow_minusSeven 1 s v) ↔ P (3 ^ (s + 1) * v - 10)) ∧
      (P (oddShallow_minusSeven 2 s v) ↔ P (3 ^ (s + 1) * v - 5)) := by
  let u := 3 ^ s * v
  have h₁ : shortcutStep^[1] (2 * u - 7) = 3 * u - 10 := by
    rw [show 2 * u - 7 = 1 + 2 ^ 1 * (u - 4) by omega, shortcutIterate_add_pow,
      show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide]
    omega
  have h₂ : shortcutStep^[2] (4 * u - 7) = 3 * u - 5 := by
    rw [show 4 * u - 7 = 9 + 2 ^ 2 * (u - 4) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 9 = 7 by decide, show shortcutSlope 2 9 = 3 by decide]
    omega
  have hpow : (3 : ℕ) ^ (s + 1) * v = 3 * u := by dsimp only [u]; rw [pow_succ]; ring
  rw [hpow]
  simp only [oddShallow_minusSeven, mul_assoc]
  exact ⟨oddShallow_of_iterate hp h₁, oddShallow_of_iterate hp h₂⟩

private theorem oddShallow_minusSeven_after_four {m : ℕ} (hm : m % 16 = 13) :
    shortcutStep^[4] (3 * m - 7) = shortcutStep^[4] (m - 5) := by
  let k := m / 16
  have hk : m = 13 + 16 * k := by dsimp only [k]; omega
  rw [show 3 * m - 7 = 32 + 2 ^ 4 * (3 * k) by omega,
    show m - 5 = 8 + 2 ^ 4 * k by omega, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[4] 32 = 2 by decide, show shortcutSlope 4 32 = 1 by decide,
    show shortcutStep^[4] 8 = 2 by decide, show shortcutSlope 4 8 = 3 by decide]
  ring

private theorem oddShallow_minusFive_after_five {m : ℕ} (hm : m % 32 = 23) :
    shortcutStep^[5] (3 * m - 5) = shortcutStep^[5] (m - 7) := by
  let k := m / 32
  have hk : m = 23 + 32 * k := by dsimp only [k]; omega
  rw [show 3 * m - 5 = 64 + 2 ^ 5 * (3 * k) by omega,
    show m - 7 = 16 + 2 ^ 5 * k by omega, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[5] 64 = 2 by decide, show shortcutSlope 5 64 = 1 by decide,
    show shortcutStep^[5] 16 = 2 by decide, show shortcutSlope 5 16 = 3 by decide]
  ring

private theorem oddShallow_minusTen_after_seven {m : ℕ} (hm : m % 128 = 39) :
    shortcutStep^[7] (9 * m - 10) = shortcutStep^[7] (m - 5) := by
  let k := m / 128
  have hk : m = 39 + 128 * k := by dsimp only [k]; omega
  rw [show 9 * m - 10 = 341 + 2 ^ 7 * (9 * k) by omega,
    show m - 5 = 34 + 2 ^ 7 * k by omega, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[7] 341 = 8 by decide, show shortcutSlope 7 341 = 3 by decide,
    show shortcutStep^[7] 34 = 8 by decide, show shortcutSlope 7 34 = 27 by decide]
  ring

/-- In the one-halving residual, a long halving run after the signed replay
gives a merger with a lower phase index paid for by smaller comparisons. -/
theorem shortcutInvariant_gapTwo_oneUpperHalving_of_longReplayExit {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (t j v : ℕ)
    (hw : 10 + 27 * t = 2 ^ (j + 4) * v)
    (hexit : (∃ q, j + 4 = 3 * q ∧ (3 ^ (2 * q + 3) * v) % 16 = 7) ∨
      (∃ q, j + 4 = 3 * q + 1 ∧ (3 * (3 ^ (2 * q + 4) * v)) % 128 = 29) ∨
      (∃ q, j + 4 = 3 * q + 2 ∧ (3 ^ (2 * q + 4) * v) % 32 = 5))
    (hsmall : ∀ c < 17 + 48 * t, c % 3 = 2 → (P c ↔ P (9 * c + 2))) :
    P (17 + 48 * t) ↔ P (9 * (17 + 48 * t) + 2) := by
  have hv : 0 < v := by by_contra! h; simp [show v = 0 by omega] at hw
  obtain ⟨hpay₂, hpay₄⟩ := oddShallow_lowerMinusSevenPhases hp t j v hv hw hsmall
  have hbound (s : ℕ) (hs : 2 ≤ s) : 4 ≤ 3 ^ s * v :=
    (by decide : 4 ≤ 3 ^ 2 * 1).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs) hv)
  apply (shortcutInvariant_gapTwo_oneUpperHalving_iff hp t).mpr
  rw [hw, show 27 * (2 ^ (j + 4) * v) - 7 = oddShallow_minusSeven (j + 4) 3 v by
    unfold oddShallow_minusSeven; congr 1; ring]
  refine (oddShallow_halve hp (j + 4) v).trans ?_
  rcases hexit with ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | ⟨q, hq, he⟩
  · let m := 3 ^ (2 * q + 2) * v
    have hN : 3 ^ (2 * q + 3) * v = 3 * m := by dsimp only [m]; rw [pow_succ]; ring
    have hm : m % 16 = 13 := by rw [hN] at he; omega
    have hside := oddShallow_minusSeven_sameIndex hp hv j 5 2 (2 * q + 1) (by omega)
    have hside' := (oddShallow_minusSeven_partial hp (s := 2 * q + 1) (v := v)
      (hbound (2 * q + 1) (by omega))).2
    change P (oddShallow_minusSeven 2 (2 * q + 1) v) ↔ P (m - 5) at hside'
    have hmerge := oddShallow_minusSeven_after_four hm
    have hcontact := (oddShallow_at_iterate hp 4 (m - 5)).trans
      ((oddShallow_of_iterate hp hmerge).symm)
    have hold := oddShallow_minusSeven_sameIndex hp hv 0 (2 * q + 3) (j + 4) 3 (by omega)
    simp only [oddShallow_minusSeven, pow_zero, one_mul, hN] at hold
    exact hpay₂.trans (hside.trans (hside'.trans (hcontact.trans hold)))
  · let m := 3 ^ (2 * q + 2) * v
    have hN : 3 ^ (2 * q + 4) * v = 9 * m := by
      dsimp only [m]; rw [show 2 * q + 4 = (2 * q + 2) + 2 by omega, pow_add]; ring
    have hm : m % 128 = 39 := by rw [hN] at he; omega
    have hside := oddShallow_minusSeven_sameIndex hp hv (j + 2) 3 2 (2 * q + 1) (by omega)
    have hside' := (oddShallow_minusSeven_partial hp (s := 2 * q + 1) (v := v)
      (hbound (2 * q + 1) (by omega))).2
    change P (oddShallow_minusSeven 2 (2 * q + 1) v) ↔ P (m - 5) at hside'
    have hmerge := oddShallow_minusTen_after_seven hm
    have hcontact := (oddShallow_at_iterate hp 7 (m - 5)).trans
      ((oddShallow_of_iterate hp hmerge).symm)
    have hold := oddShallow_minusSeven_sameIndex hp hv 1 (2 * q + 3) (j + 4) 3 (by omega)
    have hold' := (oddShallow_minusSeven_partial hp (s := 2 * q + 3) (v := v)
      (hbound (2 * q + 3) (by omega))).1
    rw [show 2 * q + 3 + 1 = 2 * q + 4 by omega, hN] at hold'
    exact hpay₄.trans (hside.trans (hside'.trans (hcontact.trans (hold'.symm.trans hold))))
  · let m := 3 ^ (2 * q + 3) * v
    have hN : 3 ^ (2 * q + 4) * v = 3 * m := by dsimp only [m]; rw [pow_succ]; ring
    have hm : m % 32 = 23 := by rw [hN] at he; omega
    have hside := oddShallow_minusSeven_sameIndex hp hv (j + 2) 3 0 (2 * q + 3) (by omega)
    simp only [oddShallow_minusSeven, pow_zero, one_mul] at hside
    have hmerge := oddShallow_minusFive_after_five hm
    have hcontact := (oddShallow_at_iterate hp 5 (m - 7)).trans
      ((oddShallow_of_iterate hp hmerge).symm)
    have hold := oddShallow_minusSeven_sameIndex hp hv 2 (2 * q + 3) (j + 4) 3 (by omega)
    have hold' := (oddShallow_minusSeven_partial hp (s := 2 * q + 3) (v := v)
      (hbound (2 * q + 3) (by omega))).2
    rw [show 2 * q + 3 + 1 = 2 * q + 4 by omega, hN] at hold'
    exact hpay₄.trans (hside.trans (hcontact.trans (hold'.symm.trans hold)))

private theorem oddShallow_oneHalving_affineSource (a s r m p k : ℕ)
    (hl : (⟨a, s⟩ : AffineState).common ⟨10 + 27 * r, 27 * m⟩ p 0 = true)
    (hr : (⟨a, s⟩ : AffineState).companion.common ⟨263 + 729 * r, 729 * m⟩ p 0 = true) :
    shortcutStep^[p] (a + s * k) = 10 + 27 * (r + m * k) ∧
      shortcutStep^[p] (9 * (a + s * k) + 2) = 27 * (10 + 27 * (r + m * k)) - 7 := by
  have hleft := AffineState.common_iterate hl k
  have hright := AffineState.common_iterate hr k
  rw [AffineState.companion_eval] at hright
  simp only [iterate_zero, id_eq, AffineState.eval] at hleft hright
  constructor
  · convert hleft using 1 <;> ring
  · rw [hright, show 27 * (10 + 27 * (r + m * k)) = 263 + 729 * r + 729 * m * k + 7 by ring]
    omega

/-- The five even bases whose two arms reach the one-halving residual. -/
def gapTwoOneUpperHalvingEvenBase (t : ℕ) : ℕ :=
  if t % 3 = 0 then 189056 + 1572864 * (t / 3)
  else if t % 3 = 2 then 4832 + 6144 * (t / 3)
  else if t % 9 = 1 then 14858 + 98304 * (t / 9)
  else if t % 9 = 4 then 95258 + 196608 * (t / 9)
  else 2572712 + 3145728 * (t / 9)

/-- Every one-halving pair has an explicit even source for both arms at a common clock. -/
theorem shortcut_gapTwo_oneUpperHalving_evenSource (t : ℕ) :
    let c := gapTwoOneUpperHalvingEvenBase t
    c % 6 = 2 ∧ ∃ p, shortcutStep^[p] c = 10 + 27 * t ∧
      shortcutStep^[p] (9 * c + 2) = 27 * (10 + 27 * t) - 7 := by
  dsimp only [gapTwoOneUpperHalvingEvenBase]
  split_ifs with h0 h2 h1 h4
  · refine ⟨by omega, 19, ?_⟩
    have ht : 0 + 3 * (t / 3) = t := by omega
    simpa only [ht] using
      oddShallow_oneHalving_affineSource 189056 1572864 0 3 19 (t / 3) (by decide) (by decide)
  · refine ⟨by omega, 11, ?_⟩
    have ht : 2 + 3 * (t / 3) = t := by omega
    simpa only [ht] using
      oddShallow_oneHalving_affineSource 4832 6144 2 3 11 (t / 3) (by decide) (by decide)
  · refine ⟨by omega, 15, ?_⟩
    have ht : 1 + 9 * (t / 9) = t := by omega
    simpa only [ht] using
      oddShallow_oneHalving_affineSource 14858 98304 1 9 15 (t / 9) (by decide) (by decide)
  · refine ⟨by omega, 16, ?_⟩
    have ht : 4 + 9 * (t / 9) = t := by omega
    simpa only [ht] using
      oddShallow_oneHalving_affineSource 95258 196608 4 9 16 (t / 9) (by decide) (by decide)
  · refine ⟨by omega, 20, ?_⟩
    have ht : 7 + 9 * (t / 9) = t := by omega
    simpa only [ht] using
      oddShallow_oneHalving_affineSource 2572712 3145728 7 9 20 (t / 9) (by decide) (by decide)

/-- The five specified even progressions give precisely the labels of the one-halving pairs. -/
theorem shortcutInvariant_gapTwo_oneUpperHalving_evenSource_iff {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ) :
    (P (17 + 48 * t) ↔ P (9 * (17 + 48 * t) + 2)) ↔
      (P (gapTwoOneUpperHalvingEvenBase t) ↔ P (9 * gapTwoOneUpperHalvingEvenBase t + 2)) := by
  obtain ⟨_, p, hl, hr⟩ := shortcut_gapTwo_oneUpperHalving_evenSource t
  exact (shortcutInvariant_gapTwo_oneUpperHalving_iff hp t).trans
    (iff_congr (oddShallow_of_iterate hp hl) (oddShallow_of_iterate hp hr)).symm

/-- The lift through minus sixty-five over eighty-one uses a strictly smaller comparison. -/
theorem shortcutInvariant_gapTwo_oneUpperHalving_of_smallAffineSource {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ)
    (hsmall : ∀ c < 17 + 48 * (3 + 9 * k), c % 3 = 2 → (P c ↔ P (9 * c + 2))) :
    P (17 + 48 * (3 + 9 * k)) ↔ P (9 * (17 + 48 * (3 + 9 * k)) + 2) := by
  obtain ⟨hl, hr⟩ := oddShallow_oneHalving_affineSource 143 384 3 9 7 k (by decide) (by decide)
  have hc := hsmall (143 + 384 * k) (by omega) (by omega)
  exact (shortcutInvariant_gapTwo_oneUpperHalving_iff hp (3 + 9 * k)).mpr
    ((oddShallow_of_iterate hp hl).symm.trans (hc.trans (oddShallow_of_iterate hp hr)))

private def signedCycleLink (depth seed magnitude lag ternary : ℕ)
    (reverse : Bool) (fromClock entryClock : ℕ) : ComparisonLink :=
  let scale := 2 ^ (depth - lag) * 3 ^ ternary
  ⟨⟨scale * seed - magnitude, 3 * scale⟩, reverse, fromClock, entryClock⟩

private structure SignedCycleProgression where
  magnitude : ℕ
  depth : ℕ
  seed : ℕ
  links : List ComparisonLink
  finish : ℕ × ℕ

private def SignedCycleProgression.base (r : SignedCycleProgression) : AffineState :=
  ⟨2 ^ r.depth * r.seed - r.magnitude, 3 * 2 ^ r.depth⟩

private abbrev SignedCycleProgression.bounds (r : SignedCycleProgression) : Prop :=
  6 ≤ r.depth ∧ 0 < r.magnitude ∧ 0 < r.seed ∧ r.seed ≤ 3 ∧ r.magnitude < 2 ^ r.depth ∧
    r.base.origin % 3 = 2 ∧ r.magnitude % 64 ≠ 12 ∧ r.magnitude % 64 ≠ 28

private def SignedCycleProgression.allowed (r : SignedCycleProgression) (s : AffineState) : Bool :=
  decide (s.origin % 3 = 2 ∧ 3 ∣ s.slope ∧ s.origin < r.base.origin ∧ s.slope ≤ r.base.slope)

private def SignedCycleProgression.valid (r : SignedCycleProgression) : Bool :=
  decide r.bounds && checkChainWith r.allowed r.base.companion r.finish r.links r.base

private def signedCycleProgressions : List SignedCycleProgression := [
  ⟨5, 7, 2, [signedCycleLink 7 2 1 7 3 true 7 0], (0, 7)⟩,
  ⟨7, 6, 3, [signedCycleLink 6 3 1 6 2 true 6 0, signedCycleLink 6 3 4 4 2 false 0 2], (1, 5)⟩,
  ⟨10, 8, 3, [signedCycleLink 8 3 1 8 3 true 8 0], (0, 8)⟩,
  ⟨17, 23, 2, [signedCycleLink 23 2 4 10 5 true 11 1, signedCycleLink 23 2 16 4 1 false 2 8], (19, 23)⟩,
  ⟨25, 16, 3, [signedCycleLink 16 3 4 9 4 true 10 1, signedCycleLink 16 3 1 10 3 false 2 1], (6, 16)⟩,
  ⟨37, 9, 3, [], (9, 9)⟩,
  ⟨55, 27, 3, [signedCycleLink 27 3 31 4 2 false 8 4], (23, 27)⟩,
  ⟨82, 7, 3, [], (7, 7)⟩,
  ⟨41, 18, 1, [signedCycleLink 18 1 4 16 8 true 17 1], (2, 18)⟩,
  ⟨61, 17, 3, [signedCycleLink 17 3 4 15 7 true 16 1], (2, 17)⟩,
  ⟨91, 35, 3, [signedCycleLink 35 3 4 14 6 true 15 1, signedCycleLink 35 3 58 3 0 false 2 13], (32, 35)⟩,
  ⟨136, 60, 3, [signedCycleLink 60 3 22 12 6 true 25 13, signedCycleLink 60 3 4 15 6 false 6 3], (45, 60)⟩,
  ⟨68, 59, 2, [signedCycleLink 59 2 22 11 6 true 24 13, signedCycleLink 59 2 4 14 6 false 6 3], (45, 59)⟩,
  ⟨34, 12, 3, [signedCycleLink 12 3 7 7 3 true 12 5], (0, 7)⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem signedCycleProgressions_valid : signedCycleProgressions.all SignedCycleProgression.valid = true := by
  norm_num [signedCycleProgressions, signedCycleLink, SignedCycleProgression.valid,
    SignedCycleProgression.bounds, SignedCycleProgression.base, SignedCycleProgression.allowed,
    checkChainWith, AffineState.common, AffineState.companion, ComparisonLink.entry, ComparisonLink.exit,
    shortcutStep, shortcutSlope, iterate_succ_apply', Nat.even_iff, Nat.dvd_iff_mod_eq_zero]

/-- Bases agreeing to the displayed dyadic precision with a phase of either
nontrivial negative shortcut cycle. -/
def SignedCycleGapTwoCovered (m : ℕ) : Prop :=
  ∃ r ∈ signedCycleProgressions, 2 ^ r.depth ∣ m + r.magnitude

/-- A single dyadic precision suffices for every phase in the two cycles. -/
theorem signedCycleGapTwoCovered_of_phase {m a : ℕ}
    (ha : a ∈ ([5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34] : List ℕ))
    (hd : 2 ^ 60 ∣ m + a) : SignedCycleGapTwoCovered m := by
  have hall : ([5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34] : List ℕ).all
      (fun j => signedCycleProgressions.any (fun r => decide (r.magnitude = j ∧ r.depth ≤ 60))) = true := by
    decide
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall a ha)
  obtain ⟨he, hH⟩ : r.magnitude = a ∧ r.depth ≤ 60 := of_decide_eq_true h
  exact ⟨r, hr, (pow_dvd_pow 2 hH).trans (by rwa [he])⟩

/-- The earlier light comparison sources avoid every charged cycle class. -/
theorem not_signedCycleGapTwoCovered_of_reserved {m : ℕ}
    (h : m % 128 = 100 ∨ m % 128 = 52) : ¬ SignedCycleGapTwoCovered m := by
  rintro ⟨r, hr, hd⟩
  have hv := List.all_eq_true.mp signedCycleProgressions_valid r hr
  change (_ && _) = true at hv
  rw [Bool.and_eq_true] at hv
  have hb : r.bounds := of_decide_eq_true hv.1
  obtain ⟨hH, _, _, _, _, _, h12, h28⟩ := hb
  have hdiv : 64 ∣ m + r.magnitude := (pow_dvd_pow 2 hH).trans hd
  have hz := Nat.mod_eq_zero_of_dvd hdiv
  have hm := Nat.mod_mod_of_dvd m (by decide : 64 ∣ (128 : ℕ))
  rcases h with h | h <;> omega

/-- Every phase of the two nontrivial negative shortcut cycles has a
numerical comparison descent on its deep dyadic progression. -/
theorem shortcutInvariant_gapTwo_of_signedCycleProgression {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {m : ℕ} (hm : m % 3 = 2)
    (hcov : SignedCycleGapTwoCovered m)
    (hsmall : ∀ w < m, w % 3 = 2 → (P w ↔ P (9 * w + 2))) : P m ↔ P (9 * m + 2) := by
  obtain ⟨r, hr, ⟨t, ht⟩⟩ := hcov
  have hv := List.all_eq_true.mp signedCycleProgressions_valid r hr
  change (_ && _) = true at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨hdata, hchain⟩ := hv
  have hb : r.bounds := of_decide_eq_true hdata
  obtain ⟨_, hmag, hseed, hseed3, hprec, hmod, _, _⟩ := hb
  let A := 2 ^ r.depth
  have htpos : 0 < t := by
    by_contra! h
    have ht0 : t = 0 := by omega
    simp only [ht0, mul_zero] at ht
    omega
  have hmul : r.magnitude ≤ A * r.seed := by
    exact (Nat.le_of_lt hprec).trans (Nat.le_mul_of_pos_right A hseed)
  have hOrigin : r.base.origin + r.magnitude = A * r.seed := by
    exact Nat.sub_add_cancel hmul
  have he : (A * t) % 3 = (A * r.seed) % 3 := by
    change m + r.magnitude = A * t at ht
    rw [← ht, ← hOrigin]
    omega
  have hA : A % 3 ≠ 0 := by
    intro hz
    exact (by decide : ¬ 3 ∣ (2 : ℕ))
      (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz))
  rw [Nat.mul_mod A t, Nat.mul_mod A r.seed] at he
  have htmod : t % 3 = r.seed % 3 := by
    have hres : A % 3 = 1 ∨ A % 3 = 2 := by omega
    rcases hres with h | h <;> rw [h] at he <;> omega
  let k := (t - r.seed) / 3
  have htform : t = r.seed + 3 * k := by dsimp only [k]; omega
  have hbase : r.base.eval k = m := by
    have hassoc : r.base.eval k + r.magnitude =
        (r.base.origin + r.magnitude) + (3 * A) * k := by
      dsimp only [AffineState.eval, SignedCycleProgression.base, A]
      ring
    have hsum : r.base.eval k + r.magnitude = A * t := by
      rw [hassoc, hOrigin, htform]
      ring
    change m + r.magnitude = A * t at ht
    omega
  have hlabel (s : AffineState) (hs : r.allowed s = true) :
      P (s.eval k) ↔ P (s.companion.eval k) := by
    obtain ⟨h3, hdiv, hlo, hsl⟩ :
        s.origin % 3 = 2 ∧ 3 ∣ s.slope ∧ s.origin < r.base.origin ∧ s.slope ≤ r.base.slope :=
      of_decide_eq_true hs
    have hslt : s.eval k < r.base.eval k :=
      add_lt_add_of_lt_of_le hlo (Nat.mul_le_mul_right k hsl)
    have hs3 : (s.eval k) % 3 = 2 := by
      obtain ⟨d, hd⟩ := hdiv
      rw [AffineState.eval, hd, mul_assoc]
      omega
    rw [AffineState.companion_eval]
    exact hsmall _ (hbase ▸ hslt) hs3
  have h := chain_label_with hp hchain k hlabel
  rwa [AffineState.companion_eval, hbase] at h

#print axioms shortcutInvariant_triplingBase_of_oddShallowGapTwo
#print axioms collatz_of_oddShallowGapTwo
#print axioms noDivergentOrbit_of_oddShallowGapTwo
#print axioms shortcutInvariant_oddShallowGapTwo_of_shortExits
#print axioms collatz_of_shortOddShallowExits
#print axioms shortcutInvariant_gapTwo_of_highMixedValuation
#print axioms signedCycleGapTwoCovered_of_phase
#print axioms not_signedCycleGapTwoCovered_of_reserved
#print axioms shortcutInvariant_gapTwo_of_signedCycleProgression
#print axioms shortcutInvariant_gapTwo_of_minusThirteenReplay
#print axioms shortcutInvariant_gapTwo_minusSeventyNine_of_smallerAnchors
#print axioms shortcutInvariant_gapTwo_minusSeventyNine_of_dyadicPrecision
#print axioms shortcutInvariant_gapTwo_depthOne_of_smallerUpperParent
#print axioms shortcutInvariant_physicalGapTwo_shortOddExit_of_smallRun
#print axioms shortcut_physicalGapTwo_shortOddExit_shiftTwo
#print axioms shortcutInvariant_gapTwo_depthOne_of_twoUpperHalvings
#print axioms shortcutInvariant_gapTwo_oneUpperHalving_iff
#print axioms shortcutInvariant_gapTwo_oneUpperHalving_of_longReplayExit
#print axioms shortcut_gapTwo_oneUpperHalving_evenSource
#print axioms shortcutInvariant_gapTwo_oneUpperHalving_evenSource_iff
#print axioms shortcutInvariant_gapTwo_oneUpperHalving_of_smallAffineSource

end CollatzConjecture
