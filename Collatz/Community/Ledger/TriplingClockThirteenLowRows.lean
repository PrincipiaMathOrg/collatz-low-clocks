import Collatz.Community.Ledger.TriplingClockThirteenPhaseThreeBand
import Collatz.Community.Ledger.TriplingOriginalBudgetBridge
import Collatz.Community.Ledger.TriplingInitialInterval38

/-!
# Six low-depth profiles of upper clock 13, every cofactor

Profiles (d,D) = (2,4), (4,7), (5,7), (5,8), (6,8), (7,9) with B = 2^d u and
3^D u = 1 + 2^13 v, v odd, B ≡ 1 mod 9. These six rows had no clock-13
certificate in the build tree (table n-d78d0a5285).

Upper arm: 9B−1 reaches v, and so does the signed site 2^h u − 1 with h = D−4
(`triplingClockThirteenFourDonorLabel`). One checked word leads from the site
to a positive value inside the initial interval of the original parent.
Lower arm: B halves to u, and a second checked word (empty from depth six)
leads from u into the same interval. No residue guard on u remains.
-/
namespace CollatzConjecture.TriplingClockThirteenLowRows
open TriplingAffineRoute

private def digits (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private structure Row where
  depth : ℕ
  phase : ℕ
  seed : ℕ
  site : String
  low : String

private def row (i : Fin 6) : Row := match i.val with
  | 0 => ⟨2, 4, 59569, "HHHH", "OHOHHHOHOOHOH"⟩
  | 1 => ⟨4, 7, 147235, "OOOHHHHOR", "OOHHH"⟩
  | 2 => ⟨5, 7, 65315, "OOOHHHHOOHOHH", "I"⟩
  | 3 => ⟨5, 8, 76385, "OOOOHHHHORH", "I"⟩
  | 4 => ⟨6, 8, 109153, "OOOOHHHHOOHOHHI", ""⟩
  | _ => ⟨7, 9, 129227, "OOOOOHHHHOR", ""⟩

/-- Physical depth and exponent pairs covered by this certificate. -/
def clockThirteenLowRowProfiles : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin 6 => ((row i).depth,(row i).phase)

private def good (i : Fin 6) : Prop :=
  let r := row i
  let h := r.phase-4
  0<r.seed ∧ r.seed<147456 ∧ (3^r.phase*r.seed)%16384=8193 ∧
  Nat.gcd 16384 (3^r.phase)=1 ∧ (2^r.depth*r.seed)%9=1 ∧ Nat.gcd 9 (2^r.depth)=1 ∧
  (r.phase=r.depth+2 ∨ r.phase=r.depth+3) ∧ h+4=r.phase ∧ h≤r.depth ∧
  checkIntervalRoute (2^h*r.seed-1) (2^h*147456) (2^(r.depth-h)) 38 (digits r.site)=true ∧
  checkIntervalRoute r.seed 147456 (2^r.depth) 38 (digits r.low)=true
private instance (i : Fin 6) : Decidable (good i) := by unfold good; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem allRows : ∀ i : Fin 6, good i := by decide +kernel

private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

private theorem sub_one_add (A X : ℕ) (h : 1≤A) : A-1+X=A+X-1 := by omega

private theorem core {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D h seed u v : ℕ} {site low : List ℕ}
    (positive : 0<seed) (small : seed<147456) (r₂ : (3^D*seed)%16384=8193)
    (g₂ : Nat.gcd 16384 (3^D)=1) (r₉ : (2^d*seed)%9=1) (g₉ : Nat.gcd 9 (2^d)=1)
    (actual : D=d+2 ∨ D=d+3) (hh : h+4=D) (hle : h≤d)
    (sitePass : checkIntervalRoute (2^h*seed-1) (2^h*147456) (2^(d-h)) 38 site=true)
    (lowPass : checkIntervalRoute seed 147456 (2^d) 38 low=true)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have h₂ : 3^D*u ≡ 3^D*seed [MOD 16384] := by
    change (3^D*u)%16384 = (3^D*seed)%16384
    rw [physical, r₂]
    obtain ⟨v',hv'⟩ := hv
    change (1+8192*v)%16384=8193
    omega
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) h₂
  rw [g₂, Nat.div_one] at hu₂
  have h₉ : 2^d*u ≡ 2^d*seed [MOD 9] := adm.trans r₉.symm
  have hu₉ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₉
  rw [g₉, Nat.div_one] at hu₉
  have congruence := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 16384)).mp ⟨hu₉,hu₂⟩
  change u%147456 = seed%147456 at congruence
  rw [Nat.mod_eq_of_lt small] at congruence
  have raw : seed + 147456*(u/147456) = u := by
    rw [← congruence, Nat.mod_add_div]
  have hu : 0<u := by clear * - raw positive; omega
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  -- lower arm
  have lowBudget : 2^d*(seed+147456*(u/147456)) ≤ W (2^d*u) := by rw [raw]; exact rank
  obtain ⟨y,yPos,yFee,yLab⟩ :=
    TriplingOriginalBudgetBridge.interval_route_sound_of_budget hp hw lowPass (u/147456) lowBudget below
  have yPay := TriplingInitialInterval38.initial_interval hp hw below yPos (yFee.trans_le lowBudget)
  rw [raw] at yLab
  have lowArm : P (2^d*u) ↔ P 1 := (strip hp d u).trans (yLab.trans yPay)
  -- signed site
  have expand : 2^h*u = 2^h*seed + 2^h*147456*(u/147456) := by
    calc 2^h*u = 2^h*(seed+147456*(u/147456)) := by rw [raw]
      _ = _ := by ring
  have one : 1 ≤ 2^h*seed := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have siteVal : 2^h*seed-1 + 2^h*147456*(u/147456) = 2^h*u-1 := by
    rw [sub_one_add _ _ one, ← expand]
  have pw : 2^(d-h)*(2^h*u) = 2^d*u := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  have siteBudget : 2^(d-h)*(2^h*seed-1+2^h*147456*(u/147456)) ≤ W (2^d*u) := by
    rw [siteVal]
    exact ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans pw.le).trans rank
  obtain ⟨z,zPos,zFee,zLab⟩ :=
    TriplingOriginalBudgetBridge.interval_route_sound_of_budget hp hw sitePass (u/147456) siteBudget below
  have zPay := TriplingInitialInterval38.initial_interval hp hw below zPos (zFee.trans_le siteBudget)
  rw [siteVal] at zLab
  have donor := TriplingClockThirteenPhaseThreeBand.triplingClockThirteenFourDonorLabel hp hu hv
    (show 3^(h+4)*u=1+2^13*v by rw [hh]; exact physical)
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) actual physical
  exact lowArm.trans (upper.trans (donor.symm.trans (zLab.trans zPay))).symm

/-- The six low-depth physical progressions at upper clock 13, for every compatible rank
and every odd cofactor. -/
theorem triplingClockThirteenLowRowAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (profile : (d,D) ∈ clockThirteenLowRowProfiles)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp profile
  have hid : (row i).depth=d := congrArg Prod.fst hi
  have hiD : (row i).phase=D := congrArg Prod.snd hi
  subst hid hiD
  obtain ⟨positive,small,r₂,g₂,r₉,g₉,actual,hh,hle,sitePass,lowPass⟩ := allRows i
  exact core hp hw positive small r₂ g₂ r₉ g₉ actual hh hle sitePass lowPass adm hv physical below

theorem clockThirteenLowRowProfiles_eq :
    clockThirteenLowRowProfiles = [(2,4),(4,7),(5,7),(5,8),(6,8),(7,9)] := by decide +kernel

#print axioms triplingClockThirteenLowRowAgreement
end CollatzConjecture.TriplingClockThirteenLowRows
