import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Community.Ledger.TriplingOriginalBudgetBridge

/-!
# Funded signed sites for upper clock 13
The upper arm meets the orbit of an explicit site B/F−1. A checked residue tree leads
from the site ends at a positive value whose product by 38 is strictly below
the original parent rank. The lower arm is funded after stripping its twos.
The finite physical parametrization uses the clock-21 progression argument.
-/
namespace CollatzConjecture.TriplingClockThirteenSplitSites
open TriplingAffineRoute TriplingDescentWords

private def digits (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def word (s : String) : Tree := .leaf (digits s)

private def check (factor a s _ : ℕ) (w : List ℕ) := checkIntervalRoute a s factor 38 w

private structure Row where
  depth : ℕ
  phase : ℕ
  seed : ℕ
  factor : ℕ
  site : EarlySignedAffine
  clocks : ℕ × ℕ
  route : Tree

private def row (i : Fin 2) : Row := match i.val with
  | 0 => ⟨23, 26, 141401, 4, ⟨296539389951, 309237645312⟩, (37, 35), (.two (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHOOOOHHIDIIIIDIDIDDIDIDDDDIIDDIIIRHHHOOOOOOOHOHOOHHOHHHHHHOO") (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHOOOOHODDIIIIIDDIIDDDIDIIIIIIIIIIIIIIII")) (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHO") (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHO") (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHO") (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHHO") (.two (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHHHHO") (.two (word "OOOOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHHHHOHHHHIIIIIIII") (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHHHHHO"))) (word "ODGOHHOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHHHO")))))))⟩
  | _ => ⟨26, 28, 22993, 4, ⟨385758527487, 2473901162496⟩, (40, 38), (.two (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHOOOOHHIDIIIIDIDIDDIDIDDDDIIDDIIIRHHHOOOOOOOHOHOOHHOHHHHHHOO") (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHOOOOHODDIIIIIDDIIDDDIDIIIIIIIIIIIIIIIII")) (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHO") (.two (.two (.two (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHHHO") (.two (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHHHHO") (.two (word "OOOOOOOOOOOOOOOOOOOOOOOOHHHHOOHOHHOOHHHHHOHHHHIIIIIIIII") (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHHHHHO")))) (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHHO")) (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHHO")) (word "ODGOHHOHOOHOOHOOHOOHOOHOOHOHOHOOOHHHHORHHHHHO"))))⟩

/-- Physical depth and exponent pairs admitted by this certificate. -/
def clockThirteenSplitSiteProfiles : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin 2 => ((row i).depth,(row i).phase)

private def base (i : Fin 2) : EarlySignedAffine :=
  ⟨2^(row i).depth*(row i).seed, 2^(row i).depth*147456⟩
private def upper (i : Fin 2) : EarlySignedAffine :=
  ⟨9*(base i).seed-1, 9*(base i).stride⟩
private def good (i : Fin 2) : Prop :=
  let r := row i
  6≤r.depth ∧ 0<r.seed ∧ r.seed<147456 ∧ (3^r.phase*r.seed)%16384=8193 ∧
  Nat.gcd 16384 (3^r.phase)=1 ∧ (2^r.depth*r.seed)%9=1 ∧ Nat.gcd 9 (2^r.depth)=1 ∧
  r.factor*r.site.seed≤(base i).seed ∧ r.factor*r.site.stride≤(base i).stride ∧
  earlySignedCheck (base i) r.site 0 r.clocks (upper i) []=true ∧
  accepts (check r.factor) 0 r.route r.site.seed r.site.stride=true
private instance (i : Fin 2) : Decidable (good i) := by unfold good; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem allRows : ∀ i : Fin 2, good i := by decide +kernel

private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- The table's full physical progressions at upper clock 13, for every compatible rank. -/
theorem triplingClockThirteenFundedSplitSiteProfiles {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (profile : (d,D) ∈ clockThirteenSplitSiteProfiles)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp profile
  have hid : (row i).depth=d := congrArg Prod.fst hi
  have hiD : (row i).phase=D := congrArg Prod.snd hi
  obtain ⟨depth,positive,small,r₂,g₂,r₉,g₉,seedBudget,strideBudget,joinPath,pass⟩ := allRows i
  rw [hiD] at r₂ g₂
  rw [hid] at r₉ g₉
  have h₂ : 3^D*u ≡ 3^D*(row i).seed [MOD 16384] := by
    change (3^D*u)%16384 = (3^D*(row i).seed)%16384
    rw [physical, r₂]
    obtain ⟨v',hv'⟩ := hv
    change (1+8192*v)%16384=8193
    omega
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) h₂
  rw [g₂, Nat.div_one] at hu₂
  have h₉ : 2^d*u ≡ 2^d*(row i).seed [MOD 9] := adm.trans r₉.symm
  have hu₉ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₉
  rw [g₉, Nat.div_one] at hu₉
  have congruence := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 16384)).mp ⟨hu₉,hu₂⟩
  change u%147456 = (row i).seed%147456 at congruence
  rw [Nat.mod_eq_of_lt small] at congruence
  have raw : (row i).seed + 147456*(u/147456) = u := by
    rw [← congruence, Nat.mod_add_div]
  have start : (base i).value (u/147456) = 2^d*u := by
    simp only [base, EarlySignedAffine.value, hid, Nat.mul_assoc, ← Nat.mul_add, raw]
  have basePositive : 0 < (base i).seed :=
    Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have finish : (upper i).value (u/147456) = 9*(2^d*u)-1 := by
    rw [← start]
    simp only [upper, EarlySignedAffine.value, Nat.mul_add, Nat.mul_assoc]
    omega

  let k := u/147456
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have cap : (row i).factor*((row i).site.seed+(row i).site.stride*k) ≤ (base i).value k := by
    simp only [EarlySignedAffine.value,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add seedBudget (Nat.mul_le_mul_right k strideBudget)
  have budget := cap.trans (start.le.trans rank)
  obtain ⟨a,s,j,w,repr,valid⟩ := covers_tree (row i).route _ _ k pass
  change checkIntervalRoute a s (row i).factor 38 w=true at valid
  rw [repr] at budget
  obtain ⟨y, yPos, fee, labels⟩ := TriplingOriginalBudgetBridge.interval_route_sound_of_budget hp hw valid j budget below
  rw [←repr] at labels
  have left := earlySignedCheck_sound hp hw joinPath k start.le below
  rw [finish] at left
  have pay := TriplingInitialInterval38.initial_interval hp hw below yPos (fee.trans_le budget)
  have hu : 0<u := by clear * - raw positive; omega
  rw [hid] at depth
  have lowPrice := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 38<2^6)
    (Nat.pow_le_pow_right (by decide) depth)) hu
  have low := (strip hp d u).trans (TriplingInitialInterval38.initial_interval hp hw below hu (lowPrice.trans_le rank))
  exact low.trans (left.trans (labels.trans pay)).symm

#print axioms triplingClockThirteenFundedSplitSiteProfiles
end CollatzConjecture.TriplingClockThirteenSplitSites
