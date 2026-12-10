import Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval

/-! A secondary ordinary 214 transfer. Its sole comparison is at the smaller
physical helper and is paid under the original sparse rank at B. -/
namespace CollatzConjecture.TriplingOneFamilySecondary214
open Function TriplingOneFamilyMixed214Interval TriplingOneFamilySourceExcision
open TriplingOneFamilyWitnessRecord TriplingBinarySurvivalRays
open private ordinary halvings support_floor failure_smaller from Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval
open private iter_label double_label from Collatz.Community.Ledger.TriplingTowerForkRoute

abbrev parent (k : ℕ) : ℕ := 10+144*k
abbrev coordinate (k : ℕ) : ℕ := 17+243*k

private theorem two_mod_three (t : ℕ) : 2^t%3=1 ∨ 2^t%3=2 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ,Nat.mul_mod]; rcases ih with a|b <;> simp [*]

/-- The equations force a nonempty second binary crest even if j was only specified as a natural. -/
theorem secondary_positive {h j w u t l : ℕ}
    (crest : 3^(h+2)*w+1=2^j*u) (landing : 3^(j-1)*u=1+2^t*(9*parent l-1)) : 0<j := by
  by_contra! zero
  have jzero : j=0 := by omega
  subst j
  simp only [pow_zero,one_mul,Nat.zero_sub] at crest landing
  have equal : 3^(h+2)*w=2^t*(9*parent l-1) := by omega
  have mult : 3^(h+2)*w=3*(3^(h+1)*w) := by rw [pow_succ (3:ℕ) (h+1)]; ring
  have rem := congrArg (fun v : ℕ => v%3) equal
  change (3^(h+2)*w)%3=(2^t*(9*parent l-1))%3 at rem
  rw [mult,Nat.mul_mod_right,Nat.mul_mod,show (9*parent l-1)%3=2 by dsimp only [parent]; omega] at rem
  rcases two_mod_three t with m|m <;> rw [m] at rem <;> norm_num at rem

private theorem upper_succ {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k l h j w u t : ℕ} (shape : coordinate k=2^h*w)
    (crest : 3^(h+2)*w+1=2^(j+1)*u) (landing : 3^j*u=1+2^t*(9*parent l-1)) :
    P (9*parent k-1) ↔ P (9*parent l-1) := by
  have wp : 0<w := Nat.pos_of_ne_zero (by rintro rfl; simp [coordinate] at shape)
  have up : 0<u := Nat.pos_of_ne_zero (by rintro rfl; simp at crest)
  have high : P (89+1296*k) ↔ P (67+972*k) :=
    ordinary hp k (89,1296) (67,972) "OH" (by decide +kernel)
  have run := iter_label hp (adaptive_odd_shift (h+2) w wp)
  rw [show 2^(h+2)*w=4*(2^h*w) by rw [pow_add]; ring,←shape] at run
  rw [show 4*coordinate k-1=67+972*k by dsimp only [coordinate]; omega] at run
  have eqn : 3^(h+2)*w+1=2*(2^j*u) := by rw [crest,pow_succ]; ring
  have midpoint : 3^(h+2)*w-1=2*(2^j*u-1) := by
    have pos : 0<2^j*u := Nat.mul_pos (by positivity) up
    clear * - eqn pos
    omega
  have second := iter_label hp (adaptive_odd_shift j u up)
  rw [landing,show 1+2^t*(9*parent l-1)-1=2^t*(9*parent l-1) by omega] at second
  rw [show 9*parent k-1=89+1296*k by dsimp only [parent]; omega]
  rw [midpoint] at run
  exact high.trans (run.trans ((double_label hp _).trans (second.trans (halvings hp t _))))

/-- The upper physical arms meet by OH, h+2 odd steps, one halving, j-1 odd steps and t halvings. -/
theorem upper_transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k l h j w u t : ℕ} (shape : coordinate k=2^h*w)
    (crest : 3^(h+2)*w+1=2^j*u) (landing : 3^(j-1)*u=1+2^t*(9*parent l-1)) :
    P (9*parent k-1) ↔ P (9*parent l-1) := by
  have jpos := secondary_positive crest landing
  cases j with
  | zero => omega
  | succ e => exact upper_succ hp shape crest (by simpa only [Nat.add_sub_cancel] using landing)

private theorem small_at_parent {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {B x : ℕ} (pos : 0<x) (fits : 196609*x<B)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P B) : P x ↔ P 1 :=
  initial_interval step (failure_smaller hp) budget (fun _ cert => cert) below
    ((Nat.le_of_lt fits).trans (support_floor _ B)) x pos le_rfl

/-- Both lower physical labels reach the source-aware interval paid at B. -/
theorem original_lower_labels {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {k l : ℕ} (lowerB : 2^83∣coordinate k) (lowerC : 2^83∣coordinate l) (smaller : parent l<parent k)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (parent k)) :
    P (parent k) ↔ P (parent l) := by
  obtain ⟨b,hb⟩:=lowerB
  obtain ⟨c,hc⟩:=lowerC
  have a:=lower_forty hp hb
  have d:=lower_forty hp hc
  have ya:=small_at_parent hp step budget (Nat.le_add_right 1 _) a.2 below
  have yd:=small_at_parent hp step budget (Nat.le_add_right 1 _) (d.2.trans smaller) below
  exact a.1.trans (ya.trans (yd.symm.trans d.1.symm))

/-- Comparison transport in both directions under the single original Below at the parent B. -/
theorem original_transfer_iff {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {k l h j w u t : ℕ} (shape : coordinate k=2^h*w)
    (crest : 3^(h+2)*w+1=2^j*u) (landing : 3^(j-1)*u=1+2^t*(9*parent l-1))
    (lowerB : 2^83∣coordinate k) (lowerC : 2^83∣coordinate l) (smaller : parent l<parent k)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (parent k)) :
    Comparison P (parent k) ↔ Comparison P (parent l) :=
  iff_congr (original_lower_labels hp step budget lowerB lowerC smaller below) (upper_transfer hp shape crest landing)

/-- A physical Q(C) supplied anywhere is enough for this original-B local callback.
The two lower endpoints use the forty positive laps at B and C. -/
theorem original_from_helper {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {k l h j w u t : ℕ} (shape : coordinate k=2^h*w)
    (crest : 3^(h+2)*w+1=2^j*u) (landing : 3^(j-1)*u=1+2^t*(9*parent l-1))
    (lowerB : 2^83∣coordinate k) (lowerC : 2^83∣coordinate l) (smaller : parent l<parent k)
    (helper : Comparison P (parent l))
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (parent k)) :
    Comparison P (parent k) :=
  (original_transfer_iff hp step budget shape crest landing lowerB lowerC smaller below).mpr helper

/-- Only the actual helper must belong to the original sparse support to pay its physical value. -/
theorem original_supported {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {k l h j w u t : ℕ} (shape : coordinate k=2^h*w)
    (crest : 3^(h+2)*w+1=2^j*u) (landing : 3^(j-1)*u=1+2^t*(9*parent l-1))
    (lowerB : 2^83∣coordinate k) (lowerC : 2^83∣coordinate l) (smaller : parent l<parent k)
    (retained : OriginalSupport useAt Survives (parent l))
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (parent k)) :
    Comparison P (parent k) := by
  classical
  have price : supportRank (OriginalSupport useAt Survives) (parent l)=parent l := by
    simp only [supportRank,ite_eq_left retained]
  have legal : supportRank (OriginalSupport useAt Survives) (parent l)<supportRank (OriginalSupport useAt Survives) (parent k) := by
    rw [price]; exact smaller.trans_le (support_floor _ _)
  have donor := below (parent l) (by dsimp only [parent]; omega) (by dsimp only [parent]; omega) legal
  exact original_from_helper hp step budget shape crest landing lowerB lowerC smaller donor below

/-- External table identity for one-based row 13. It is precisely the half-line of pairs
obtained from `9 144 OOR` at the table's positive source parameter. -/
def Row13Included (useAt : ℕ → ℕ → Prop) : Prop :=
  ∀ a : ℕ, useAt (615+576*a) (154+144*a)

/-- This is the ordinary prefix of row 13; the terminal R uses the indicated physical C. -/
theorem row13_entry {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (a : ℕ) :
    P (615+576*a) ↔ P (9*(154+144*a)-1) := by
  have lab : P (615+576*a) ↔ P (1385+1296*a) :=
    ordinary hp a (615,576) (1385,1296) "OO" (by decide +kernel)
  rw [show 9*(154+144*a)-1=1385+1296*a by omega]; exact lab

/-- A real surviving witness for row 13 proves the original membership of C. -/
theorem row13_membership {useAt : ℕ → ℕ → Prop} (record : Row13Included useAt)
    {l : ℕ} (positive : 0<l) (live : Survives (4*parent l-1)) :
    OriginalSupport useAt Survives (parent l) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have n : 4*parent (a+1)-1=615+576*a := by dsimp only [parent]; omega
  have c : parent (a+1)=154+144*a := by dsimp only [parent]; ring
  have occurrence : useAt (4*parent (a+1)-1) (parent (a+1)) := by rw [n,c]; exact record a
  exact ⟨_,by rw [n]; omega,occurrence,fun failed => failed live⟩

private theorem positive_index {l : ℕ} (height : 2^83∣coordinate l) : 0<l := by
  obtain ⟨a,ha⟩:=height
  have ap : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp [coordinate] at ha)
  have lb := Nat.le_mul_of_pos_right (2^83) ap
  by_contra! zero
  have zl : l=0 := by omega
  rw [zl] at ha
  change 17=2^83*a at ha
  have : 17<2^83 := by decide
  omega

/-- The original row-13 survival evidence pays the only comparison at its actual smaller price. -/
theorem original_row13 {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n) (record : Row13Included useAt)
    {k l h j w u t : ℕ} (shape : coordinate k=2^h*w)
    (crest : 3^(h+2)*w+1=2^j*u) (landing : 3^(j-1)*u=1+2^t*(9*parent l-1))
    (lowerB : 2^83∣coordinate k) (lowerC : 2^83∣coordinate l) (smaller : parent l<parent k)
    (live : Survives (4*parent l-1))
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (parent k)) :
    Comparison P (parent k) :=
  original_supported hp step budget shape crest landing lowerB lowerC smaller
    (row13_membership record (positive_index lowerC) live) below

/-- Physical power-coordinate form of the row-13 statement. The CRT and actual survival
proving occupancy of this specialization can be supplied independently. -/
theorem original_power_helper {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n) (record : Row13Included useAt)
    {k l h j w u t p : ℕ} (hb : 83≤h) (hc : 83≤p) (shape : coordinate k=2^h*w)
    (crest : 3^(h+2)*w+1=2^j*u) (landing : 3^(j-1)*u=1+2^t*(9*parent l-1))
    (power : coordinate l=2^p) (smaller : parent l<parent k) (live : Survives (4*parent l-1))
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (parent k)) :
    Comparison P (parent k) := by
  have lowerB : 2^83∣coordinate k := shape ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hb) _
  have lowerC : 2^83∣coordinate l := power ▸ Nat.pow_dvd_pow 2 hc
  exact original_row13 hp step budget record shape crest landing lowerB lowerC smaller live below

/-- For an original supported parent and unsupported C with 2B<3C, the outside tariff exceeds B. -/
theorem outside_price {useAt : ℕ → ℕ → Prop} {B C : ℕ}
    (kept : OriginalSupport useAt Survives B) (outside : ¬OriginalSupport useAt Survives C)
    (large : 2*B<3*C) : supportRank (OriginalSupport useAt Survives) B < supportRank (OriginalSupport useAt Survives) C := by
  classical
  simp only [supportRank,ite_eq_left kept,ite_eq_right outside]
  omega

#print axioms secondary_positive
#print axioms upper_transfer
#print axioms original_lower_labels
#print axioms original_transfer_iff
#print axioms original_from_helper
#print axioms original_supported
#print axioms row13_entry
#print axioms row13_membership
#print axioms original_row13
#print axioms original_power_helper
#print axioms outside_price
end CollatzConjecture.TriplingOneFamilySecondary214
