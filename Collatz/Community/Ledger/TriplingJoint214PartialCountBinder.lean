import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock00
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock01
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock02
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock03
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock04
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock05
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock06
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock07
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock08
import Collatz.Community.Ledger.TriplingJoint214PartialCountBlock09

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem root_tally : Tally root 0 1 3645 :=
  (tally_two (a:=0) (s:=1) (tally_two (a:=0) (s:=2) (tally_two (a:=0) (s:=4) (tally_two (a:=0) (s:=8) (tally_three (a:=0) (s:=16) (tally_two (a:=0) (s:=48) tally_s0 tally_s1) (tally_three (a:=16) (s:=48) tally_s2 tally_s3 tally_s4) (tally_two (a:=32) (s:=48) tally_s5 tally_s6)) (tally_three (a:=8) (s:=16) (tally_two (a:=8) (s:=48) tally_s7 tally_s8) (tally_two (a:=24) (s:=48) tally_s9 tally_s10) (tally_three (a:=40) (s:=48) tally_s11 tally_s12 tally_s13))) (tally_two (a:=4) (s:=8) (tally_three (a:=4) (s:=16) (tally_three (a:=4) (s:=48) tally_s14 tally_s15 tally_s16) (tally_two (a:=20) (s:=48) tally_s17 tally_s18) (tally_two (a:=36) (s:=48) tally_s19 tally_s20)) (tally_three (a:=12) (s:=16) (tally_two (a:=12) (s:=48) tally_s21 tally_s22) (tally_three (a:=28) (s:=48) tally_s23 tally_s24 tally_s25) (tally_two (a:=44) (s:=48) tally_s26 tally_s27)))) (tally_two (a:=2) (s:=4) (tally_two (a:=2) (s:=8) (tally_two (a:=2) (s:=16) (tally_three (a:=2) (s:=32) tally_s28 tally_s29 tally_s30) (tally_three (a:=18) (s:=32) tally_s31 tally_s32 tally_s33)) (tally_two (a:=10) (s:=16) (tally_three (a:=10) (s:=32) tally_s34 tally_s35 tally_s36) (tally_three (a:=26) (s:=32) tally_s37 tally_s38 tally_s39))) (tally_two (a:=6) (s:=8) (tally_two (a:=6) (s:=16) (tally_three (a:=6) (s:=32) tally_s40 tally_s41 tally_s42) (tally_three (a:=22) (s:=32) tally_s43 tally_s44 tally_s45)) (tally_two (a:=14) (s:=16) (tally_three (a:=14) (s:=32) tally_s46 tally_s47 tally_s48) (tally_three (a:=30) (s:=32) tally_s49 tally_s50 tally_s51))))) (tally_two (a:=1) (s:=2) (tally_two (a:=1) (s:=4) (tally_two (a:=1) (s:=8) (tally_three (a:=1) (s:=16) (tally_three (a:=1) (s:=48) tally_s52 tally_s53 tally_s54) (tally_two (a:=17) (s:=48) tally_s55 tally_s56) (tally_two (a:=33) (s:=48) tally_s57 tally_s58)) (tally_two (a:=9) (s:=16) (tally_three (a:=9) (s:=32) tally_s59 tally_s60 tally_s61) (tally_three (a:=25) (s:=32) tally_s62 tally_s63 tally_s64))) (tally_two (a:=5) (s:=8) (tally_three (a:=5) (s:=16) (tally_two (a:=5) (s:=48) tally_s65 tally_s66) (tally_two (a:=21) (s:=48) tally_s67 tally_s68) (tally_three (a:=37) (s:=48) tally_s69 tally_s70 tally_s71)) (tally_three (a:=13) (s:=16) (tally_three (a:=13) (s:=48) tally_s72 tally_s73 tally_s74) (tally_two (a:=29) (s:=48) tally_s75 tally_s76) (tally_two (a:=45) (s:=48) tally_s77 tally_s78)))) (tally_two (a:=3) (s:=4) (tally_two (a:=3) (s:=8) (tally_two (a:=3) (s:=16) (tally_three (a:=3) (s:=32) tally_s79 tally_s80 tally_s81) (tally_three (a:=19) (s:=32) tally_s82 tally_s83 tally_s84)) (tally_two (a:=11) (s:=16) (tally_three (a:=11) (s:=32) tally_s85 tally_s86 tally_s87) (tally_three (a:=27) (s:=32) tally_s88 tally_s89 tally_s90))) (tally_two (a:=7) (s:=8) (tally_three (a:=7) (s:=16) (tally_three (a:=7) (s:=48) tally_s91 tally_s92 tally_s93) (tally_two (a:=23) (s:=48) tally_s94 tally_s95) (tally_two (a:=39) (s:=48) tally_s96 tally_s97)) (tally_three (a:=15) (s:=16) (tally_two (a:=15) (s:=48) tally_s98 tally_s99) (tally_three (a:=31) (s:=48) tally_s100 tally_s101 tally_s102) (tally_two (a:=47) (s:=48) tally_s103 tally_s104))))))

theorem all_base_orbits : allBases root 0 1=true := root_tally.1

theorem base_verified (k : ℕ) : baseOK (row k)=true := at_base root 0 1 k all_base_orbits

theorem outstanding_iff {k : ℕ} : outstanding k ↔ (row k).a<k ∧ eligible (row k)=false := by
  simp [outstanding,base_verified]

def PositiveRemaining (P : ℕ → Prop) : Prop :=
  (∀ b, 0<b → b%9=1 → six b=true → TriplingAgreementBelowWith rank P b → Q P b) ∧
  (∀ k, (row k).a<k → eligible (row k)=false → TriplingAgreementBelowWith rank P (10+144*k) → Q P (10+144*k))

theorem positive_agreement {P : ℕ → Prop} (cert : TriplingJoint224225Seven.Certified)
    (hp : ∀ n, P n↔P (shortcutStep n)) (h : PositiveRemaining P) {b : ℕ} (pos : 0<b) (adm : b%9=1) : Q P b :=
  agreement cert hp ⟨h.1,fun k hk => h.2 k (outstanding_iff.mp hk).1 (outstanding_iff.mp hk).2⟩ pos adm

theorem positive_collatz (cert : TriplingJoint224225Seven.Certified)
    (h : PositiveRemaining ReachesOne) {n : ℕ} (pos : 0<n) : ReachesOne n :=
  collatz cert ⟨h.1,fun k hk => h.2 k (outstanding_iff.mp hk).1 (outstanding_iff.mp hk).2⟩ pos

theorem eligible_count : eligibleCount root 0 1=3645 := root_tally.2

theorem residual_count : leafCount root - eligibleCount root 0 1=2397 := by
  rw [root_leaves,eligible_count]

#print axioms root_tally
#print axioms positive_collatz
#print axioms eligible_count
#print axioms residual_count

end CollatzConjecture.TriplingJoint214PartialCountBinder
