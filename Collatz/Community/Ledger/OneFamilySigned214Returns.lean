import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingSelectiveScaledRank

namespace CollatzConjecture.OneFamilySigned214Returns
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : Form} {w : String} (ok : follow (fun _ => false) x (digits w)=some y)
    (k : ℕ) : P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (k:=k) (by intros; contradiction) (digits w) x y ok

private theorem joined {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s : ℕ} (pos : 0<a) {out : Form} {left right : String}
    (lo : follow (fun _ => false) (a,s) (digits left)=some out)
    (hi : follow (fun _ => false) (9*a-1,9*s) (digits right)=some out)
    (t : ℕ) : P (a+s*t) ↔ P (9*(a+s*t)-1) := by
  have ll := plain hp lo t
  have rr := plain hp hi t
  change P (a+s*t) ↔ P _ at ll
  change P (9*a-1+(9*s)*t) ↔ P _ at rr
  rw [show 9*(a+s*t)-1=9*a-1+(9*s)*t by rw [Nat.mul_add, ← Nat.mul_assoc]; omega]
  exact ll.trans rr.symm

def profileV (c : ℕ) : ℕ := if c%144=10 then c else 1769481*c

theorem original_303_gate_unpaid (j : ℕ) :
    profileV (730+1152*j)<profileV (91+144*j) := by
  have p : (730+1152*j)%144=10 := by omega
  have q : (91+144*j)%144≠10 := by omega
  simp only [profileV,p,q,ite_true,ite_false]
  omega

theorem original_minus22_gate_unpaid (j : ℕ) :
    profileV (8388586+18874368*j)<profileV (16777144+37748736*j) := by
  have p : (8388586+18874368*j)%144=10 := by omega
  have q : (16777144+37748736*j)%144≠10 := by omega
  simp only [profileV,p,q,ite_true,ite_false]
  omega

theorem physical_minus22 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (404750314+4831838208*t) ↔ P (9*(404750314+4831838208*t)-1) :=
  joined hp (out:=(32453192,387420489)) (left:="HOHHHHOOOOOOOOOOOOOOOHHHHHHHH") (right:="OHOOHOHOOHHHOHHOOHHOHHHOOHOHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_minus22

theorem physical_physical {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (12418138+18874368*t) ↔ P (9*(12418138+18874368*t)-1) :=
  joined hp (out:=(116552,177147)) (left:="HOHHOHOHHOOOOHHHHOOHH") (right:="OHOOOOOHHHHHHHHHHHHHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_physical

theorem physical_h11_worked {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (52923878362+10133099161583616*t) ↔ P (9*(52923878362+10133099161583616*t)-1) :=
  joined hp (out:=(39827519,7625597484987)) (left:="HOHHOHOOHOHOHOHOHHOOOHHHOHOOHHOHOOHOOOOOHHOOHOHHHH") (right:="OHOOOOOOOOOOOOOOOHHOHHOHHHHHHOHHHHHHHHOOHHHHOHHHHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_h11_worked

theorem physical_high_tail {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (2985839578+81064793292668928*t) ↔ P (9*(2985839578+81064793292668928*t)-1) :=
  joined hp (out:=(22750613,617673396283947)) (left:="HOHHOHOOHOHOHOHOHOHOOOHHOOHOOOOOOOOHHOHHOHOOOOOHHHHHH") (right:="OHOOOOOOOOOOOOOOOOOOHOHHHHHHHHOHHOOOHHHHHHHHHHHOHOHHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_high_tail

theorem physical_normalized_crest_h1 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (6010584691546+10133099161583616*t) ↔ P (9*(6010584691546+10133099161583616*t)-1) :=
  joined hp (out:=(13569678569,22876792454961)) (left:="HOHHOHOHOOHOHOHOHOHOHOHOHOHOOOOOOOOHHHHHOOHOHHOOHH") (right:="OHOOOOOHOOOHHHOOOOHOOOHHHOOOHHHOHHHHHHOHOHHHHHHOHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_normalized_crest_h1

theorem physical_normalized_crest_h8 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (348170636048961560024681434+348170636049013202315378688*t) ↔ P (9*(348170636048961560024681434+348170636049013202315378688*t)-1) :=
  joined hp (out:=(2153693963075238320389130,2153693963075557766310747)) (left:="HOHHOHOOHOHOHOOHOHHOOOOHHHOHOHOHOHOOHOOOOOHHOHHOOHOOOOOHOOOOOOHOOOOOOOHHHHOHHHOHHOOHH") (right:="OHOOOOOOOOOOOOHOOOHHHOOOOHOOOHHHOOOHHHOHOHHOHOOHHHHHHHHOHHHOOOHOOOOHHHHHHHOOOOOOHHOHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_normalized_crest_h8

theorem physical_normalized_crest_h11 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (800952107289562+87042659012253300578844672*t) ↔ P (9*(800952107289562+87042659012253300578844672*t)-1) :=
  joined hp (out:=(244665858476,26588814358957503287787)) (left:="HOHHOHOOHOHOHOHOHHHHOOHHOOOOHOOHHHOHOHOHHOOHOOOOOOHOOOOHOHOOHOHOOOOHHHOOHOOOHHHHOHH") (right:="OHOOOOOOOOOOOOOOOHOOOHHHOOOOHOOOHHHOOOOHHOOHHHOOHHOHOHHHHHHHHHHHHOHHHHOHHOHHOHOHOHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_normalized_crest_h11

theorem physical_band_h8 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (9819687898+9895604649984*t) ↔ P (9*(9819687898+9895604649984*t)-1) :=
  joined hp (out:=(93420935,94143178827)) (left:="HOHHOHOOHOHOHOOHHOOOHOOOOOHHOOHOHOHOHHHH") (right:="OHOOOOOOOOOOOOHOHHOHHOHOHHHHHHOHHHHHHHHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_band_h8

theorem physical_band_h9 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (40532380753972186+40532396646334464*t) ↔ P (9*(40532380753972186+40532396646334464*t)-1) :=
  joined hp (out:=(205891051366721,205891132094649)) (left:="HOHHOHOOHOHOHOHHOHHOHOOOHOOHHOOOOOOOOHOOHOOHOHHHHOHH") (right:="OHOOOOOOOOOOOOOHOHHHHOHHOOHOHHHHOHHHOHOHHHHHOHHHOOHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_band_h9

theorem physical_band_h10 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (46076611546+39582418599936*t) ↔ P (9*(46076611546+39582418599936*t)-1) :=
  joined hp (out:=(328767077,282429536481)) (left:="HOHHOHOOHOHOHOHOOOHOOOOHHHOOOHHOOOHHOHHOHH") (right:="OHOOOOOOOOOOOOOOHOHHHHHHHOHHHHHHHHOOHHHHHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_band_h10

theorem physical_band_h11 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (384715738+162129586585337856*t) ↔ P (9*(384715738+162129586585337856*t)-1) :=
  joined hp (out:=(488558,205891132094649)) (left:="HOHHOHOOHOHOHOHOHHHOHOOOOOHOOOOOOOHHHHHHOOOOHHHHHOOOHH") (right:="OHOOOOOOOOOOOOOOOHOHHOHHOHHHOHHOHHOHHHHOHHHHHHOHHHHOHO")
    (by decide) (by decide +kernel) (by decide +kernel) t

#print axioms physical_band_h11

private def survives (n x : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (n ≤ shortcutStep x) && survives n (shortcutStep x) i

theorem source_survives_163643391 : survives 163643391 163643391 (Nat.log2 163643391+1)=true := by decide +kernel
#print axioms source_survives_163643391

theorem source_survives_382627375 : survives 382627375 382627375 (Nat.log2 382627375+1)=true := by decide +kernel
#print axioms source_survives_382627375


def comparison (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)

private theorem reverseReturn {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s c d : ℕ} (pa : 0<a) (pc : 0<c) {left right : String}
    (lo : follow (fun _ => false) (a,s) (digits left)=some (9*c-1,9*d))
    (hi : follow (fun _ => false) (9*a-1,9*s) (digits right)=some (c,d))
    (t : ℕ) : comparison P (a+s*t) ↔ comparison P (c+d*t) := by
  have ll := plain hp lo t
  have rr := plain hp hi t
  change P (a+s*t) ↔ P (9*c-1+(9*d)*t) at ll
  change P (9*a-1+(9*s)*t) ↔ P (c+d*t) at rr
  rw [← show 9*(a+s*t)-1=9*a-1+(9*s)*t by rw [Nat.mul_add, ← Nat.mul_assoc]; omega] at rr
  rw [← show 9*(c+d*t)-1=9*c-1+(9*d)*t by rw [Nat.mul_add, ← Nat.mul_assoc]; omega] at ll
  exact ⟨fun h => rr.symm.trans (h.symm.trans ll), fun h => ll.trans (h.symm.trans rr.symm)⟩

private theorem buySmaller214 {P : ℕ → Prop} {b c : ℕ}
    (rb : b%144=10) (rc : c%144=10) (pc : 0<c) (lt : c<b)
    (below : TriplingAgreementBelowWith profileV P b) : comparison P c := by
  apply below c pc (by omega)
  simp only [profileV,rb,rc,ite_true]
  exact lt

/-- Every choice of the exceptional set has these two rank bounds. -/
theorem payByBounds {P : ℕ → Prop} {V : ℕ → ℕ} {b c : ℕ}
    (upper : V c ≤ 1769481*c) (lower : b ≤ V b)
    (pc : 0<c) (rc : c%9=1) (cost : 1769481*c<b)
    (below : TriplingAgreementBelowWith V P b) : comparison P c :=
  below c pc rc (upper.trans_lt (cost.trans_le lower))

theorem self_cofactor_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    comparison P (281818+4947802324992*t) ↔ comparison P (3178+55788550416*t) :=
  reverseReturn hp (left:="HOHHOHOOOOHHOOOOHOOOHHOHOOHOOOHHHHO") (right:="OHOOOOOOHOHOHHHHHHHOHHHHOOOOOHHOHHH")
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t

theorem self_cofactor_full {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith profileV P (281818+4947802324992*t)) : comparison P (281818+4947802324992*t) :=
  (self_cofactor_iff hp t).mpr (buySmaller214 (by omega) (by omega) (by omega) (by omega) below)

#print axioms self_cofactor_full
theorem self_minus22_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    comparison P (544892518378+618475290624*t) ↔ comparison P (16383712330+18596183472*t) :=
  reverseReturn hp (left:="HOHHHHOOOOOOOOOOOOOOOHHHHOOHHHHO") (right:="OHOOHOHOOHHHOHHOOHHOHHHOOOHHOHOH")
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t

theorem self_minus22_full {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith profileV P (544892518378+618475290624*t)) : comparison P (544892518378+618475290624*t) :=
  (self_minus22_iff hp t).mpr (buySmaller214 (by omega) (by omega) (by omega) (by omega) below)

#print axioms self_minus22_full
theorem self_worked_h11_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    comparison P (95353457626+45635421608216258453881315393536*t) ↔ comparison P (648010+310131930682880318348747568*t) :=
  reverseReturn hp (left:="HOHHOHOOHOHOHOHOHHOOOHHHHHOHHOHHOOOHHOOOHOHOOOOHOOHHHHOOHOOOHHOHHHHOOOOOOOOHHOHOOHHOHOOOOOHOOHOHHO") (right:="OHOOOOOOOOOOOOOOOHHOHHOHOHOHHOHHHHOOHHHHHHHHHHHHOOHHOOOHHOOOOOHOHOHHHHOOHOOHHOHHHHOHOOHHOOHOOOOHHH")
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t

theorem self_worked_h11_full {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith profileV P (95353457626+45635421608216258453881315393536*t)) : comparison P (95353457626+45635421608216258453881315393536*t) :=
  (self_worked_h11_iff hp t).mpr (buySmaller214 (by omega) (by omega) (by omega) (by omega) below)

#print axioms self_worked_h11_full
theorem strong_both_ranks_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    comparison P (174237679594+11408855402054064613470328848384*t) ↔ comparison P (58474+3828789267689880473441328*t) :=
  reverseReturn hp (left:="HOHHHHOOOOOOOOOOOOOOOHOHHHOOOHOOOOOOHHOHHHOOOHOOHOHHHOOHOHOHOOOHHHHHHHOHOHOHHHOOOHHHHHHHHOOHHHHO") (right:="OHOOHOHOOHHHOHHOOHHOHHOOHOHOOOOHOHOOHHOHOHOHHOOOOOOHHHHHOHOHHHOOHHHOOHHHHOHOHHOOHOOHHHOHOOHHOHHH")
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t

theorem strong_both_ranks_full {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith profileV P (174237679594+11408855402054064613470328848384*t)) : comparison P (174237679594+11408855402054064613470328848384*t) :=
  (strong_both_ranks_iff hp t).mpr (buySmaller214 (by omega) (by omega) (by omega) (by omega) below)

#print axioms strong_both_ranks_full
/-- The complete outside tariff is below the physical source on every cofactor. -/
theorem signed_any_exceptional_set {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (lower : ∀ x, x ≤ V x) (upper : ∀ x, V x ≤ 1769481*x) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (174237679594+11408855402054064613470328848384*t)) : comparison P (174237679594+11408855402054064613470328848384*t) :=
  (strong_both_ranks_iff hp t).mpr (payByBounds (upper _) (lower _) (by omega) (by omega) (by omega) below)

#print axioms signed_any_exceptional_set
end CollatzConjecture.OneFamilySigned214Returns
