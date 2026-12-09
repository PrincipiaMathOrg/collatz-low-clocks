import Collatz.Ledger.TriplingPositiveOffsetSignedDepthFold

namespace CollatzConjecture

open Function

namespace TriplingPositiveOffsetSignedFold

/-- A second affine replay supplies the upper arm when the exit uses more
than one retiming. Its output is the cofactor itself. -/
def Certificate.SourceValidAt (cert : Certificate) (offset L j : ℕ) : Prop :=
  0 < cert.seed ∧ cert.seed < 2 ^ L ∧ 3 ^ j * cert.seed + offset = 2 ^ L * cert.cofactor ∧
    shortcutStep^[L] (cert.seed - 1) = cert.cofactor ∧ shortcutSlope L (cert.seed - 1) = 3 ^ j

instance (cert : Certificate) (offset L j : ℕ) : Decidable (cert.SourceValidAt offset L j) := by
  unfold Certificate.SourceValidAt
  infer_instance

theorem sourceFoldAt {cert : Certificate} {offset L j X z : ℕ}
    (hcert : cert.SourceValidAt offset L j) (hshape : 3 ^ j * X + offset = 2 ^ L * z) :
    shortcutStep^[L] (X - 1) = z := by
  obtain ⟨hpos, hsmall, hseed, hstep, hslope⟩ := hcert
  have hm : 3 ^ j * X + offset ≡ 3 ^ j * cert.seed + offset [MOD 2 ^ L] := by
    rw [hshape, hseed]
    change (2 ^ L * z) % (2 ^ L) = (2 ^ L * cert.cofactor) % (2 ^ L)
    simp
  have hcop : Nat.Coprime (2 ^ L) (3 ^ j) := ((by decide : Nat.Coprime 2 3).pow_left L).pow_right j
  have hr := (Nat.ModEq.add_right_cancel' offset hm).cancel_left_of_coprime hcop
  change X % (2 ^ L) = cert.seed % (2 ^ L) at hr
  rw [Nat.mod_eq_of_lt hsmall] at hr
  let n := X / (2 ^ L)
  have hX : X = cert.seed + 2 ^ L * n := by dsimp [n]; rw [← hr, Nat.mod_add_div]
  have hz : z = cert.cofactor + 3 ^ j * n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ L by positivity)
    calc
      _ = 3 ^ j * X + offset := hshape.symm
      _ = (3 ^ j * cert.seed + offset) + 3 ^ j * (2 ^ L * n) := by rw [hX]; ring
      _ = _ := by rw [hseed]; ring
  rw [show X - 1 = (cert.seed - 1) + 2 ^ L * n by omega, shortcutIterate_add_pow, hstep, hslope, hz]

private theorem pairedRetimed_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Two exact replays to the same exit use the net exponent saving `p-j`.
Neither the offset nor the number of initial odd steps needs to be fixed. -/
theorem pairedRetimedOddRunLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {source donor : Certificate} {offset L j p a v w z : ℕ}
    (hs : source.SourceValidAt offset L j) (hd : donor.ValidAt offset L p) (hj : j ≤ p)
    (hw : 0 < w) (hz : Odd z) (hrun : v + 1 = 2 ^ (a + (p - j)) * w)
    (hshape : 3 ^ (a + p) * w + offset = 2 ^ L * z) : P v ↔ P (2 ^ a * w - 1) := by
  have hX : 3 ^ j * (3 ^ (a + (p - j)) * w) + offset = 2 ^ L * z := by
    rw [← hshape, show a + p = j + (a + (p - j)) by omega, pow_add]
    ring
  have hsource := (pairedRetimed_label hp (adaptive_odd_shift (a + (p - j)) w hw)).trans
    (pairedRetimed_label hp (sourceFoldAt hs hX))
  have hv : v = 2 ^ (a + (p - j)) * w - 1 := by omega
  rw [← hv] at hsource
  have hA : 3 ^ p * (3 ^ a * w) + offset = 2 ^ L * z := by rw [← hshape, pow_add]; ring
  have hdonor := (pairedRetimed_label hp (adaptive_odd_shift a w hw)).trans
    (pairedRetimed_label hp (ordinaryFoldAt hd hA))
  have hstep : 3 * z + 1 = 2 * shortcutStep z := by
    have hne : ¬ Even z := Nat.not_even_iff_odd.mpr hz
    have hz1 := Nat.odd_iff.mp hz
    rw [shortcutStep, ite_eq_right hne]
    omega
  have hlast : P (3 * z + 1) ↔ P z := by
    rw [hstep]
    exact (pairedRetimed_label hp (shortcutFork_halvings 1 (shortcutStep z))).trans (hp z).symm
  exact hsource.trans (hdonor.trans hlast).symm

structure PairedRow where
  firstDepth : ℕ
  secondDepth : ℕ
  L : ℕ
  p : ℕ
  source : Certificate
  donor : Certificate

def PairedRow.offset (row : PairedRow) : ℕ := 3 * (2 ^ row.firstDepth - 3) + 2 ^ row.secondDepth

def pairedRow (i : Fin 30) : PairedRow := ![
  ⟨2,3,20,11,⟨582541,5⟩,⟨1042639,176144⟩⟩,
  ⟨2,4,32,12,⟨3340530117,7⟩,⟨3282325437,406141⟩⟩,
  ⟨2,5,29,11,⟨417566261,7⟩,⟨111606791,36826⟩⟩,
  ⟨2,6,28,11,⟨208783125,7⟩,⟨236656039,156175⟩⟩,
  ⟨2,7,37,14,⟨106896963797,7⟩,⟨40114331429,1396006⟩⟩,
  ⟨2,8,42,16,⟨3420702841941,7⟩,⟨1101562647741,10781755⟩⟩,
  ⟨2,9,33,12,⟨6681060181,7⟩,⟨8268119757,511531⟩⟩,
  ⟨2,10,32,12,⟨3340530005,7⟩,⟨1776770253,219850⟩⟩,
  ⟨3,4,24,11,⟨7456537,4⟩,⟨12089555,127651⟩⟩,
  ⟨3,5,25,11,⟨3728265,1⟩,⟨24282531,128197⟩⟩,
  ⟨3,6,26,11,⟨29826153,4⟩,⟨48668483,128470⟩⟩,
  ⟨3,7,35,12,⟨26724240937,7⟩,⟨7749999489,119869⟩⟩,
  ⟨3,8,26,11,⟨52195753,7⟩,⟨60766467,160405⟩⟩,
  ⟨3,9,37,14,⟨106896963753,7⟩,⟨84787855417,2950675⟩⟩,
  ⟨3,10,28,11,⟨208783017,7⟩,⟨176267267,116323⟩⟩,
  ⟨4,5,23,11,⟨6524465,7⟩,⟨628955,13282⟩⟩,
  ⟨4,6,33,12,⟨4772185873,5⟩,⟨8525571625,527459⟩⟩,
  ⟨4,7,27,11,⟨59652305,4⟩,⟨57009595,75244⟩⟩,
  ⟨4,8,48,14,⟨218924981886033,7⟩,⟨105213297616481,1787839⟩⟩,
  ⟨4,9,35,14,⟨15270994769,4⟩,⟨29187906913,4063036⟩⟩,
  ⟨4,10,31,12,⟨1193046353,5⟩,⟨649258601,160673⟩⟩,
  ⟨5,6,38,14,⟨122167958625,4⟩,⟨268658947953,4674757⟩⟩,
  ⟨5,7,26,11,⟨14913057,2⟩,⟨43256875,114185⟩⟩,
  ⟨5,8,32,11,⟨3340530081,7⟩,⟨3026481835,124828⟩⟩,
  ⟨5,9,27,11,⟨59652257,4⟩,⟨343979,454⟩⟩,
  ⟨5,10,28,12,⟨208783009,7⟩,⟨40694585,80566⟩⟩,
  ⟨6,7,31,12,⟨1670265025,7⟩,⟨1056622681,261484⟩⟩,
  ⟨6,8,26,12,⟨29826113,4⟩,⟨37765081,299065⟩⟩,
  ⟨6,9,45,20,⟨27365622735681,7⟩,⟨3755304499769,372152077⟩⟩,
  ⟨6,10,26,11,⟨52195649,7⟩,⟨27469451,72511⟩⟩] i

set_option maxHeartbeats 1600000 in
theorem pairedRow_valid (i : Fin 30) :
    let row := pairedRow i
    2 ≤ row.p ∧ row.source.SourceValidAt row.offset row.L 2 ∧ row.donor.ValidAt row.offset row.L row.p := by
  fin_cases i <;> decide +kernel

#print axioms sourceFoldAt
#print axioms pairedRetimedOddRunLabel
#print axioms pairedRow_valid

end TriplingPositiveOffsetSignedFold

def TriplingPairedRetimedOddRunCovered (b : ℕ) : Prop :=
  ∃ (i : Fin 30) (d D g u v a w z m x : ℕ),
    let row := TriplingPositiveOffsetSignedFold.pairedRow i
    b = 2 ^ d * u ∧ 2 ≤ g ∧ (D = d + 2 ∨ D = d + 3) ∧ 0 < u ∧ 0 < w ∧ Odd z ∧
    3 ^ D * u = 1 + 2 ^ g * v ∧ v + 1 = 2 ^ (a + (row.p - 2)) * w ∧
    3 ^ (a + row.p) * w + row.offset = 2 ^ row.L * z ∧ shortcutStep^[m] u = x ∧
    0 < x ∧ 0 < 2 ^ a * w - 1 ∧ 38 * x < b ∧ 38 * (2 ^ a * w - 1) < b

theorem triplingAgreement_of_pairedRetimedOddRunCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPairedRetimedOddRunCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨i, d, D, g, u, v, a, w, z, m, x, hb, hg, hphase, hu, hw, hz, hphysical,
    hrun, hshape, hvisit, hx, hdonor, hlower, hupper⟩ := h
  obtain ⟨hjp, hs, hd⟩ := TriplingPositiveOffsetSignedFold.pairedRow_valid i
  have hmin := (extendedTriplingWeight_ge b).trans (hW.1 b)
  exact triplingAgreement_of_signedOddRunVisits hp hW hb hg hphase hu hphysical
    (TriplingPositiveOffsetSignedFold.pairedRetimedOddRunLabel hp hs hd hjp hw hz hrun hshape)
    hvisit hx hdonor (hlower.trans_le hmin) (hupper.trans_le hmin) hbelow

#print axioms triplingAgreement_of_pairedRetimedOddRunCovered

end CollatzConjecture
