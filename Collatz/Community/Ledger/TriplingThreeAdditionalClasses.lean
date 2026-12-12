import Collatz.Community.Ledger.TriplingClockThreeJointFourthReduction
import Collatz.Community.Ledger.TriplingClockTwoRayReceivers

import Collatz.Community.Ledger.TriplingThreeAdditionalChecksA
import Collatz.Community.Ledger.TriplingThreeAdditionalChecksB
import Collatz.Community.Ledger.TriplingThreeAdditionalChecksC
import Collatz.Community.Ledger.TriplingThreeAdditionalChecksD

namespace CollatzConjecture.TriplingThreeAdditionalClasses
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem h13 : Checked TriplingClockThreeTree.p13 315 864 := triple h14 h15 h16
theorem h11 : Checked TriplingClockThreeTree.p11 27 288 := triple h12 h13 h17
theorem h10 : Checked TriplingClockThreeTree.p10 27 144 := pair h11 h18
theorem h19 : Checked TriplingClockThreeTree.p19 75 144 := triple h20 h21 h22
theorem h27 : Checked TriplingClockThreeTree.p27 699 864 := triple h28 h29 h30
theorem h25 : Checked TriplingClockThreeTree.p25 267 432 := pair h26 h27
theorem h23 : Checked TriplingClockThreeTree.p23 123 144 := triple h24 h25 h31
theorem h9 : Checked TriplingClockThreeTree.p9 27 48 := triple h10 h19 h23
theorem h33 : Checked TriplingClockThreeTree.p33 43 144 := triple h34 h35 h36
theorem h32 : Checked TriplingClockThreeTree.p32 43 48 := triple h33 h37 h38
theorem h7 : Checked TriplingClockThreeTree.p7 11 16 := triple h8 h9 h32
theorem h5 : Checked TriplingClockThreeTree.p5 3 8 := pair h6 h7
theorem h42 : Checked TriplingClockThreeTree.p42 7 144 := triple h43 h44 h45
theorem h41 : Checked TriplingClockThreeTree.p41 7 48 := triple h42 h46 h47
theorem h40 : Checked TriplingClockThreeTree.p40 7 16 := triple h41 h48 h49
theorem h54 : Checked TriplingClockThreeTree.p54 15 864 := triple h55 h56 h57
theorem h53 : Checked TriplingClockThreeTree.p53 15 288 := triple h54 h58 h59
theorem h61 : Checked TriplingClockThreeTree.p61 159 864 := pair h62 h63
theorem h64 : Checked TriplingClockThreeTree.p64 447 864 := triple h65 h66 h67
theorem h68 : Checked TriplingClockThreeTree.p68 735 864 := triple h69 h70 h71
theorem h60 : Checked TriplingClockThreeTree.p60 159 288 := triple h61 h64 h68
theorem h52 : Checked TriplingClockThreeTree.p52 15 144 := pair h53 h60
theorem h73 : Checked TriplingClockThreeTree.p73 63 432 := triple h74 h75 h76
theorem h79 : Checked TriplingClockThreeTree.p79 639 864 := pair h80 h81
theorem h77 : Checked TriplingClockThreeTree.p77 207 432 := pair h78 h79
theorem h85 : Checked TriplingClockThreeTree.p85 1215 2592 := pair h86 h87
theorem h83 : Checked TriplingClockThreeTree.p83 351 864 := triple h84 h85 h88
theorem h82 : Checked TriplingClockThreeTree.p82 351 432 := pair h83 h89
theorem h72 : Checked TriplingClockThreeTree.p72 63 144 := triple h73 h77 h82
theorem h92 : Checked TriplingClockThreeTree.p92 255 288 := triple h93 h94 h95
theorem h90 : Checked TriplingClockThreeTree.p90 111 144 := pair h91 h92
theorem h51 : Checked TriplingClockThreeTree.p51 15 48 := triple h52 h72 h90
theorem h102 : Checked TriplingClockThreeTree.p102 1375 2592 := pair h103 h104
theorem h100 : Checked TriplingClockThreeTree.p100 79 1296 := pair h101 h102
theorem h99 : Checked TriplingClockThreeTree.p99 79 432 := triple h100 h105 h106
theorem h111 : Checked TriplingClockThreeTree.p111 1087 2592 := pair h112 h113
theorem h110 : Checked TriplingClockThreeTree.p110 1087 1296 := pair h111 h114
theorem h107 : Checked TriplingClockThreeTree.p107 223 432 := triple h108 h109 h110
theorem h118 : Checked TriplingClockThreeTree.p118 799 2592 := pair h119 h120
theorem h117 : Checked TriplingClockThreeTree.p117 799 1296 := pair h118 h121
theorem h133 : Checked TriplingClockThreeTree.p133 41407 82944 := pair h134 h135
theorem h132 : Checked TriplingClockThreeTree.p132 41407 41472 := pair h133 h136
theorem h130 : Checked TriplingClockThreeTree.p130 20671 20736 := pair h131 h132
theorem h128 : Checked TriplingClockThreeTree.p128 10303 10368 := pair h129 h130
theorem h126 : Checked TriplingClockThreeTree.p126 5119 5184 := pair h127 h128
theorem h124 : Checked TriplingClockThreeTree.p124 2527 2592 := pair h125 h126
theorem h122 : Checked TriplingClockThreeTree.p122 1231 1296 := pair h123 h124
theorem h115 : Checked TriplingClockThreeTree.p115 367 432 := triple h116 h117 h122
theorem h98 : Checked TriplingClockThreeTree.p98 79 144 := triple h99 h107 h115
theorem h146 : Checked TriplingClockThreeTree.p146 31231 41472 := triple h147 h148 h149
theorem h144 : Checked TriplingClockThreeTree.p144 10495 20736 := pair h145 h146
theorem h142 : Checked TriplingClockThreeTree.p142 127 10368 := pair h143 h144
theorem h141 : Checked TriplingClockThreeTree.p141 127 5184 := pair h142 h150
theorem h140 : Checked TriplingClockThreeTree.p140 127 2592 := pair h141 h151
theorem h139 : Checked TriplingClockThreeTree.p139 127 864 := triple h140 h152 h153
theorem h138 : Checked TriplingClockThreeTree.p138 127 432 := pair h139 h154
theorem h137 : Checked TriplingClockThreeTree.p137 127 144 := triple h138 h155 h156
theorem h96 : Checked TriplingClockThreeTree.p96 31 48 := triple h97 h98 h137
theorem h50 : Checked TriplingClockThreeTree.p50 15 16 := triple h51 h96 h157
theorem h39 : Checked TriplingClockThreeTree.p39 7 8 := pair h40 h50
theorem h4 : Checked TriplingClockThreeTree.p4 3 4 := pair h5 h39
theorem h3 : Checked TriplingClockThreeTree.p3 3 2 := pair h4 h158
theorem h1 : Checked TriplingClockThreeTree.p1 2 1 := pair h2 h3

def cover : NCover :=
  TriplingCombinedGateClasses.amend lookup TriplingClockThreeJointFourthTree.cover 2 1

theorem certificate : gSafe mask 38 38 cover 2 1 = true := by
  have sub : ∀ c ∈ mask, c ∈ extra ++ TriplingClockThreeJointFourthTree.banned := by
    intro c hc
    exact List.mem_append.mpr (List.mem_append.mp hc).symm
  exact TriplingCombinedGateClasses.safe_of_subset sub _ (TriplingCombinedGateClasses.amend_sound TriplingClockThreeJointFourthTree.cover
      TriplingClockThreeJointFourthTree.certificate h1)

theorem global_interval : ∃ tree : NCover, gSafe mask 38 38 tree 2 1 = true :=
  ⟨cover,certificate⟩
#print axioms global_interval
end CollatzConjecture.TriplingThreeAdditionalClasses

namespace CollatzConjecture.TriplingThreeAdditionalClasses
open private parameters coordinates from Collatz.Community.Ledger.TriplingClockThreeJointFourthReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement
open TriplingChargedClassRank (permit)
open TriplingClockThreeJointFourthTree (banned)
/-- The fourteen joint-fourths `(g,d,D)` indices. -/
def profiles : List (ℕ × ℕ × ℕ) :=
  [(2,1,3),(2,1,4),(2,2,4),(2,2,5),(2,3,5),(2,3,6),(2,4,6),(2,4,7),
   (3,0,3),(3,1,3),(3,1,4),(3,2,4),(3,2,5),(3,3,5)]

/-- Only the fourteen joint-fourths indices have a callback, each below its own original parent. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D) ∈ profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

/-- The three additional charges preserve every physical exclusion at M36. -/
theorem preserves_old_free {B : ℕ} (free : Free B) : TriplingClockThreeJointFourthTree.Free B :=
  fun c hc => free c (List.mem_append_left _ hc)

/-- The whole progression of each new residue avoids every old charge. -/
theorem new_cylinders_free_at_M36 :
    extra.all (fun c => permit banned (c.2,c.1)) = true := by decide +kernel

/-- All new charges lie in the admitted clock-two target progression. -/
theorem target_residue {c : ℕ × ℕ} (hc : c∈extra) {B : ℕ} (hB : B%c.1=c.2) :
    B%144=10 := by
  have ch : extra.all (fun z => decide (144∣z.1 ∧ z.2%144=10)) = true := by decide +kernel
  obtain ⟨dvd,mod⟩ := of_decide_eq_true (List.all_eq_true.mp ch _ hc)
  rw [← Nat.mod_mod_of_dvd B dvd,hB,mod]

/-- Every new charge is a physical parent on the (g,d,D)=(2,1,4) ray. -/
theorem physical_target {c : ℕ × ℕ} (hc : c∈extra) {B : ℕ} (hB : B%c.1=c.2) :
    ∃ u v : ℕ, B=2*u ∧ 0<u ∧ u%2=1 ∧ v%2=1 ∧ B%9=1 ∧ 3^4*u=1+2^2*v := by
  have ht := target_residue hc hB
  let k := B/144
  have base : B=144*k+10 := by dsimp [k]; omega
  refine ⟨72*k+5,1458*k+101,?_,by omega,by omega,by omega,?_,?_⟩
  · omega
  · omega
  · omega

/-- The first two classes contribute 96 residues each per joint period.
The last contributes one residue and has a different projection from either. -/
theorem classes_disjoint : 1990656 = 96*20736 ∧ 1990656=13824*144 ∧
    442<20736 ∧ 9514<20736 ∧ 1551322<1990656 ∧ 442≠9514 ∧
    1551322%20736≠442 ∧ 1551322%20736≠9514 := by decide +kernel

/-- Exact cutoff at the singular positive mixed germ of profile (2,1,4). -/
theorem positive_germ_charge (t : ℕ) :
    (10+144*t)%1990656=1551322 ↔ 27∣t ∧ 1024∣(101+1458*t)+1 := by
  omega

/-- A marked parent class pulled back along B = 10+144t. -/
private theorem hit_iff (t modulus a q r : ℕ) (hm : 0 < modulus)
    (hq : modulus / modulus.gcd 144 = q) (dv : modulus ∣ 144 * q)
    (ha : (10 + 144 * r) % modulus = a) (hr : r % q = r) :
    (10 + 144 * t) % modulus = a ↔ t % q = r := by
  constructor
  · intro h
    have h₁ : 10 + 144 * t ≡ 10 + 144 * r [MOD modulus] := h.trans ha.symm
    have h₂ := (Nat.ModEq.add_left_cancel' 10 h₁).cancel_left_div_gcd hm
    rw [hq] at h₂
    exact (show t % q = r % q from h₂).trans hr
  · intro h
    have h₁ : t ≡ r [MOD q] := h.trans hr.symm
    have h₂ : 144 * t ≡ 144 * r [MOD modulus] := (h₁.mul_left' 144).of_dvd dv
    exact (show (10 + 144 * t) % modulus = (10 + 144 * r) % modulus from h₂.add_left 10).trans ha

/-- Exactly two inherited charges and three new charges meet this parent progression. -/
theorem free_fiber_iff (t : ℕ) : Free (10+144*t) ↔
    t%531441 ≠ 33215 ∧ t%531441 ≠ 99645 ∧
    t%144 ≠ 3 ∧ t%144 ≠ 66 ∧ t%13824 ≠ 10773 := by
  let marks : List (ℕ × ℕ) :=
    [(4782969,1),(4782969,4782952),(20736,442),(20736,9514),(1990656,1551322)]
  have cover : ∀ c ∈ mask, c ∈ marks ∨
      TriplingIntervalChargedExcept.avoids (10,144) c.1 c.2 = true := by decide +kernel
  have h₁ := hit_iff t 4782969 1 531441 33215 (by decide) rfl (by decide) rfl rfl
  have h₂ := hit_iff t 4782969 4782952 531441 99645 (by decide) rfl (by decide) rfl rfl
  have h₃ := hit_iff t 20736 442 144 3 (by decide) rfl (by decide) rfl rfl
  have h₄ := hit_iff t 20736 9514 144 66 (by decide) rfl (by decide) rfl rfl
  have h₅ := hit_iff t 1990656 1551322 13824 10773 (by decide) rfl (by decide) rfl rfl
  constructor
  · intro free
    exact ⟨fun h => free (4782969,1) (by decide +kernel) (h₁.mpr h),
      fun h => free (4782969,4782952) (by decide +kernel) (h₂.mpr h),
      fun h => free (20736,442) (by decide +kernel) (h₃.mpr h),
      fun h => free (20736,9514) (by decide +kernel) (h₄.mpr h),
      fun h => free (1990656,1551322) (by decide +kernel) (h₅.mpr h)⟩
  · rintro ⟨a,b,c,d,e⟩ z hz
    rcases cover z hz with hz | avoids
    · simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact fun h => a (h₁.mp h)
      · exact fun h => b (h₂.mp h)
      · exact fun h => c (h₃.mp h)
      · exact fun h => d (h₄.mp h)
      · exact fun h => e (h₅.mp h)
    · exact TriplingIntervalChargedExcept.avoids_sound avoids t

/-- The single certified M39 interval at the original parent's wallet. -/
theorem interval {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith rank P B) (pos : 0<n) (fee : 38*n<rank B) :
    P n ↔ P 1 :=
  TriplingChargedClassRank.interval_of certificate hp (TriplingChargedClassRank.prices mask) below pos fee

/-- Every one of the added cylinders pays the comparison at its own parent. -/
theorem charged_parent {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {c : ℕ×ℕ} (hc : c∈extra) {B : ℕ} (hit : B%c.1=c.2)
    (below : TriplingAgreementBelowWith rank P B) : P B ↔ P (9*B-1) := by
  have positive : 0<B := by have := target_residue hc hit; omega
  have charged : ¬Free B := fun free => free c (List.mem_append_right _ hc) hit
  exact TriplingLowClockRank.charged hp positive (TriplingChargedClassRank.rank_charged charged).symm.le
    (fun _ pn fee => interval hp below pn fee)

/-- The physical parameters for every natural member of the target row. -/
theorem fiber_parameters (t : ℕ) :
    TriplingFiniteUpperParameters (10+144*t) 1 (5+72*t) 2 (101+1458*t) := by
  have phase : triplingFiniteUpperPhase 1 (5+72*t)=4 := by
    unfold triplingFiniteUpperPhase
    split <;> omega
  refine ⟨by decide,by omega,⟨2+36*t,by omega⟩,by decide,⟨50+729*t,by omega⟩,?_⟩
  rw [phase]
  omega

/-- A whole mixed neighborhood of the obstructed (2,1,4) positive point, with
the actual free-comparison endpoints u and v and original parent B=10+144t. -/
theorem positive_fiber {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (ternary : 27∣t) (binary : 1024∣(101+1458*t)+1)
    (below : TriplingAgreementBelowWith rank P (10+144*t)) : P (5+72*t) ↔ P (101+1458*t) := by
  have hit := (positive_germ_charge t).mpr ⟨ternary,binary⟩
  have agreement := charged_parent hp (c:=(1990656,1551322)) (by decide) hit below
  exact (triplingFiniteUpper_comparison hp (fiber_parameters t)).mp agreement


private theorem listed {g d D : ℕ} (h : TriplingClockThreeJointFourthReduction.Profile g d D) :
    (g,d,D) ∈ profiles := by
  rcases h with ⟨core,bound,htwo,hthree⟩
  unfold TriplingLowClockFreeProfiles.Profile at core
  have hg : g=2 ∨ g=3 := by omega
  have hd : d≤4 := by omega
  rcases hg with rfl | rfl <;> interval_cases d <;> simp_all [profiles]

/-- The native M39 interval and the inherited fourteen profiles at the new original-parent rank. -/
theorem collatz (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingChargedClassRank.collatz_of certificate _ n pos
  intro b pb adm free below
  obtain ⟨d,u,g,v,pr⟩ := parameters pb (preserves_old_free free)
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  exact low d _ g u v (listed (coordinates (preserves_old_free free) adm pr.odd_u pr.odd_v
    pr.halving_ge (finiteUpper_phase_cases d u) pr.upper)) free adm pr.odd_u pr.odd_v pr.upper below

#print axioms charged_parent
#print axioms positive_fiber
#print axioms collatz
end CollatzConjecture.TriplingThreeAdditionalClasses

namespace CollatzConjecture.TriplingClockTwoM39
open TriplingThreeAdditionalClasses (rank Free profiles)
open TriplingClockTwoRayReceiver.Data (Uncovered ReceiverAt)

/-- The M39 callback asks for (2;1,4) only off the checked whole rays. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D) ∈ profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v → Uncovered g d D (2^d*u) →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

open TriplingClockTwoRayReceiver (Row parent)
open TriplingClockTwoRayReceiver.Data (catalogue checked)
/-- The five charged t-residues and the progression used to exhibit a remaining family. -/
private def testedResidues : List (ℕ × ℕ) :=
  [(531441,33215),(531441,99645),(144,3),(144,66),(13824,10773),(24,10)]

private def freeRay (r : Row) : Bool :=
  decide (r.A < r.S) && TriplingChargedClassRank.permit testedResidues (r.A/144,r.S/144)

open TriplingClockTwoRayReceiver.Data in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem freeRows : catalogue.all freeRay = true := by
  have hM0 : rowsM0.all freeRay = true := by decide +kernel
  have hI0 : rowsI0.all freeRay = true := by decide +kernel
  have hI1 : rowsI1.all freeRay = true := by decide +kernel
  have hI2 : rowsI2.all freeRay = true := by decide +kernel
  have hI3 : rowsI3.all freeRay = true := by decide +kernel
  have hI4 : rowsI4.all freeRay = true := by decide +kernel
  have hI5 : rowsI5.all freeRay = true := by decide +kernel
  have hI6 : rowsI6.all freeRay = true := by decide +kernel
  have hI7 : rowsI7.all freeRay = true := by decide +kernel
  have hI8 : rowsI8.all freeRay = true := by decide +kernel
  have hI9 : rowsI9.all freeRay = true := by decide +kernel
  simp only [catalogue,mergeRows,intervalRows,List.all_append,hM0,hI0,hI1,hI2,hI3,hI4,hI5,hI6,hI7,hI8,hI9,Bool.and_self]

private theorem avoids_at {r : Row} (mem : r ∈ catalogue) (k : ℕ) :
    TriplingChargedClassRank.Free testedResidues (r.A/144+(r.S/144)*k) :=
  TriplingChargedClassRank.permit_free (x:=(r.A/144,r.S/144))
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp freeRows r mem)).2 k

/-- Every recorded cofactor progression consists entirely of M39-free parents. -/
theorem catalogued_free {r : Row} (mem : r ∈ catalogue) (k : ℕ) : Free (parent r k) := by
  have sh : r.A%144=10 ∧ r.S%144=0 := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked mem)).1
  have a : r.A=10+144*(r.A/144) := by omega
  have s : r.S=144*(r.S/144) := by omega
  have eq : parent r k=10+144*(r.A/144+(r.S/144)*k) := by
    unfold parent
    conv_lhs => rw [a,s]
    ring
  rw [eq,TriplingThreeAdditionalClasses.free_fiber_iff]
  have h := avoids_at mem k
  exact ⟨h (531441,33215) (by decide),h (531441,99645) (by decide),
    h (144,3) (by decide),h (144,66) (by decide),h (13824,10773) (by decide)⟩

/-- Every recorded progression starts at its least t residue. -/
theorem receiverAt_iff_mod (t : ℕ) : ReceiverAt t ↔
    ∃ r ∈ catalogue, t % (r.S/144) = r.A/144 := by
  constructor
  · rintro ⟨r,mem,k,eq⟩
    have lt : r.A < r.S := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp freeRows r mem)).1
    have sh : r.A%144=10 ∧ r.S%144=0 := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked mem)).1
    have small : r.A/144 < r.S/144 := by omega
    exact ⟨r,mem,by rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]⟩
  · rintro ⟨r,mem,hit⟩
    exact ⟨r,mem,t/(r.S/144),by nth_rw 1 [←Nat.mod_add_div t (r.S/144)]; rw [hit]⟩

/-- A whole progression still belongs to this callback after both kinds of payment. -/
theorem residual_progression (k : ℕ) : Free (10+144*(10+24*k)) ∧
    Uncovered 2 1 4 (10+144*(10+24*k)) := by
  constructor
  · have eq : 10+144*(10+24*k) = 1450+3456*k := by ring
    rw [eq]
    exact TriplingChargedClassRank.permit_free (bl:=TriplingThreeAdditionalClasses.mask)
      (x:=(1450,3456)) (by decide +kernel) k
  · rw [TriplingClockTwoRayReceiver.Data.uncovered_fiber]
    rintro ⟨r,mem,j,eq⟩
    have miss := avoids_at mem j (24,10) (by decide)
    change (r.A/144+(r.S/144)*j)%24 ≠ 10 at miss
    rw [←eq] at miss
    exact miss (by omega)

/-- Every physical (2;1,4) input has the indicated t, as follows from its two residues. -/
theorem parameterize {u v : ℕ} (adm : (2*u)%9=1) (ov : Odd v) (shape : 81*u=1+4*v) :
    ∃ t : ℕ, 2*u=10+144*t ∧ u=5+72*t ∧ v=101+1458*t := by
  obtain ⟨k,hk⟩ := ov
  have right : 81*u=5+8*k := by rw [shape,hk]; ring
  have h₈ : u ≡ 5 [MOD 8] := by
    calc u % 8 = (81*u)%8 := by rw [Nat.mul_mod]; norm_num
         _ = (5+8*k)%8 := congrArg (fun n : ℕ => n%8) right
         _ = 5%8 := Nat.add_mul_mod_self_left _ _ _
  have h₉ : u ≡ 5 [MOD 9] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 9 2=1) (show 2*u ≡ 2*5 [MOD 9] from adm)
  have h : u%72=5 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 9)).mp ⟨h₈,h₉⟩
  have eq := Nat.mod_add_div u 72
  rw [h] at eq
  clear adm hk h₈ h₉ h
  exact ⟨u/72,by omega,eq.symm,by omega⟩

/-- Simultaneously pay every charged or catalogued t under Below at B = 10+144t. -/
theorem paid_fiber {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : ¬(Free (10+144*t) ∧ Uncovered 2 1 4 (10+144*t)))
    (below : TriplingAgreementBelowWith rank P (10+144*t)) : P (5+72*t) ↔ P (101+1458*t) := by
  have pr := TriplingThreeAdditionalClasses.fiber_parameters t
  by_cases free : Free (10+144*t)
  · apply TriplingClockTwoRayReceiver.Data.fill (d:=1) (D:=4) (g:=2) hp
      TriplingThreeAdditionalClasses.certificate
    · change 81*(5+72*t)=1+4*(101+1458*t)
      omega
    · rw [←pr.base]
      exact below
    · rw [←pr.base]
      exact fun off => (paid ⟨free,off⟩).elim
  · apply (triplingFiniteUpper_comparison hp pr).mp
    exact TriplingLowClockRank.charged hp (by omega)
      (TriplingChargedClassRank.rank_charged free).symm.le
      (fun _ pos fee => TriplingThreeAdditionalClasses.interval hp below pos fee)

/-- These are exactly the physical t for which the restricted row still requests a comparison. -/
theorem residual_iff (t : ℕ) :
    (Free (10+144*t) ∧ Uncovered 2 1 4 (10+144*t)) ↔
      (t%531441 ≠ 33215 ∧ t%531441 ≠ 99645 ∧ t%144 ≠ 3 ∧ t%144 ≠ 66 ∧ t%13824 ≠ 10773) ∧
      (∀ r ∈ TriplingClockTwoRayReceiver.Data.catalogue, t % (r.S/144) ≠ r.A/144) := by
  rw [TriplingThreeAdditionalClasses.free_fiber_iff,TriplingClockTwoRayReceiver.Data.uncovered_fiber,receiverAt_iff_mod]
  simp

theorem collatz (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingThreeAdditionalClasses.collatz _ n pos
  intro d D g u v prof free adm ou ov shape below
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact TriplingClockTwoRayReceiver.Data.fill hp TriplingThreeAdditionalClasses.certificate shape below
    (fun off => low d D g u v prof free adm ou ov shape off below)

#print axioms residual_iff
#print axioms collatz
end CollatzConjecture.TriplingClockTwoM39
