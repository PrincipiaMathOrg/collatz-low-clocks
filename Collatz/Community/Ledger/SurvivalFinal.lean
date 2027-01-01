import Mathlib
import Collatz.Community.Ledger.SurvivalAssembly
import Collatz.Community.Ledger.SurvivalCompleteFast
import Collatz.Community.Ledger.SurvivalCompleteG0FastRa1to2
import Collatz.Community.Ledger.SurvivalCompleteG0FastRa3to4
import Collatz.Community.Ledger.SurvivalCompleteG0FastRa5to6
import Collatz.Community.Ledger.SurvivalCompleteG0FastRa7to8
import Collatz.Community.Ledger.SurvivalCompleteG0FastRa9to10
import Collatz.Community.Ledger.SurvivalCompleteG0FastRa11to12
import Collatz.Community.Ledger.SurvivalCompleteG0FastRa13to14
import Collatz.Community.Ledger.SurvivalCompleteG0FastRa15
import Collatz.Community.Ledger.SurvivalCompleteGm1Fast
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa1to2
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa3to4
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa5
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa6
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa7to8
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa9to10
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa11to12
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa13to14
import Collatz.Community.Ledger.SurvivalCompleteGm1FastRa15
import Collatz.Community.Ledger.SurvivalCompleteGm2Fast
import Collatz.Community.Ledger.SurvivalCompleteGm2FastRa1to2
import Collatz.Community.Ledger.SurvivalCompleteGm2FastRa3to4
import Collatz.Community.Ledger.SurvivalCompleteGm2FastRa5to6
import Collatz.Community.Ledger.SurvivalCompleteGm2FastRa7to8
import Collatz.Community.Ledger.SurvivalCompleteGm2FastRa9to10
import Collatz.Community.Ledger.SurvivalCompleteGm2FastRa11to12
import Collatz.Community.Ledger.SurvivalCompleteGm2FastRa13to14
import Collatz.Community.Ledger.SurvivalCompleteGm2FastRa15
import Collatz.Community.Ledger.SurvivalShardGm2AB
import Collatz.Community.Ledger.SurvivalShardGm2CD
import Collatz.Community.Ledger.SurvivalShardGm2EF
import Collatz.Community.Ledger.SurvivalShardGm2GH
import Collatz.Community.Ledger.SurvivalShardGm1AB
import Collatz.Community.Ledger.SurvivalShardGm1CD
import Collatz.Community.Ledger.SurvivalShardGm1EF
import Collatz.Community.Ledger.SurvivalShardGm1GH
import Collatz.Community.Ledger.SurvivalShardG0AB
import Collatz.Community.Ledger.SurvivalShardG0CD
import Collatz.Community.Ledger.SurvivalShardG0EF
import Collatz.Community.Ledger.SurvivalShardG0G
import Collatz.Community.Ledger.SurvivalShardG1
import Collatz.Community.Ledger.SurvivalCompleteG1Ra0
import Collatz.Community.Ledger.SurvivalCompleteG1Ra4
import Collatz.Community.Ledger.SurvivalCompleteG1Ra8
import Collatz.Community.Ledger.SurvivalCompleteG1Ra12A
import Collatz.Community.Ledger.SurvivalCompleteG1Ra12B

/-! Survival final consumer (lean-c, lean-5c527b294b14): per-g sg floor for every valid key, from tuple batches + completeness shards + SurvivalAssembly. sg numerators g=-2:629913 g=-1:565169 g=0:496473 g=1:615557 unchanged. Connection: tau_g <= 1 - gamma_g*sg feeds uniform cond_g >= c_g(1-tau_g), uniform F' floor, iterable rho<1 toward StepOnS/open_steps_iff for noDivergentOrbit/noNontrivialCycle; supports only, Collatz not proved. -/

namespace SurvivalFinal

open SurvivalKeys SurvivalFloor SurvivalAssembly



theorem dataGm2_all : SurvivalCompleteGm2Fast.dataGm2.all
    (SurvivalEndpoint.survCheckTuple 629913) = true := by
  simp [SurvivalCompleteGm2Fast.dataGm2, List.all_append, SurvivalShardGm2AB.data_check, SurvivalShardGm2CD.data_check, SurvivalShardGm2EF.data_check, SurvivalShardGm2GH.data_check]

set_option maxHeartbeats 1600000 in
theorem completenessGm2 {ra : ℕ} (hra : ra < 16) :
    completenessCheck (-2) SurvivalCompleteGm2Fast.dataGm2 ra = true := by
  interval_cases ra
  · exact SurvivalCompleteGm2Fast.check_ra0
  · exact SurvivalCompleteGm2FastRa1to2.check_ra1
  · exact SurvivalCompleteGm2FastRa1to2.check_ra2
  · exact SurvivalCompleteGm2FastRa3to4.check_ra3
  · exact SurvivalCompleteGm2FastRa3to4.check_ra4
  · exact SurvivalCompleteGm2FastRa5to6.check_ra5
  · exact SurvivalCompleteGm2FastRa5to6.check_ra6
  · exact SurvivalCompleteGm2FastRa7to8.check_ra7
  · exact SurvivalCompleteGm2FastRa7to8.check_ra8
  · exact SurvivalCompleteGm2FastRa9to10.check_ra9
  · exact SurvivalCompleteGm2FastRa9to10.check_ra10
  · exact SurvivalCompleteGm2FastRa11to12.check_ra11
  · exact SurvivalCompleteGm2FastRa11to12.check_ra12
  · exact SurvivalCompleteGm2FastRa13to14.check_ra13
  · exact SurvivalCompleteGm2FastRa13to14.check_ra14
  · exact SurvivalCompleteGm2FastRa15.check_ra15

theorem sg_floor_Gm2 {ra rh dai dhi ta th : ℕ} {p m : ℝ}
    (hra : ra < 16) (hrh : rh < 16) (hdai : dai < 8) (hdhi : dhi < 8)
    (hta : ta = 0 ∨ ta = 1) (hth : th = 0 ∨ th = 1)
    (hvalid : ¬ ((-2 : ℤ) = 1 ∧ ¬ vLe2 ra rh))
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm : 2 + p ≤ m) :
    sg (-2) ≤ survSum (cntKey (-2) ra rh (2 * dai + 1)
      (2 * dhi + 1) ta th) p m := by
  by_cases hmc : m ≤ 3 + p
  · exact sg_le_of_completenessCheck_compact
      (sg_eq_num (Or.inl ⟨rfl, rfl⟩)) hrh hdai hdhi hta hth hvalid
      (completenessGm2 hra) hp0 hlo hhi hm hmc dataGm2_all
  · exact sg_le_of_completenessCheck_ray
      (sg_eq_num (Or.inl ⟨rfl, rfl⟩)) hrh hdai hdhi hta hth hvalid
      (completenessGm2 hra) hp0 hlo hhi (le_of_not_ge hmc)
      dataGm2_all



theorem dataGm1_all : SurvivalCompleteGm1Fast.dataGm1.all
    (SurvivalEndpoint.survCheckTuple 565169) = true := by
  simp [SurvivalCompleteGm1Fast.dataGm1, List.all_append, SurvivalShardGm1AB.data_check, SurvivalShardGm1CD.data_check, SurvivalShardGm1EF.data_check, SurvivalShardGm1GH.data_check]

set_option maxHeartbeats 1600000 in
theorem completenessGm1 {ra : ℕ} (hra : ra < 16) :
    completenessCheck (-1) SurvivalCompleteGm1Fast.dataGm1 ra = true := by
  interval_cases ra
  · exact SurvivalCompleteGm1Fast.check_ra0
  · exact SurvivalCompleteGm1FastRa1to2.check_ra1
  · exact SurvivalCompleteGm1FastRa1to2.check_ra2
  · exact SurvivalCompleteGm1FastRa3to4.check_ra3
  · exact SurvivalCompleteGm1FastRa3to4.check_ra4
  · exact SurvivalCompleteGm1FastRa5.check_ra5
  · exact SurvivalCompleteGm1FastRa6.check_ra6
  · exact SurvivalCompleteGm1FastRa7to8.check_ra7
  · exact SurvivalCompleteGm1FastRa7to8.check_ra8
  · exact SurvivalCompleteGm1FastRa9to10.check_ra9
  · exact SurvivalCompleteGm1FastRa9to10.check_ra10
  · exact SurvivalCompleteGm1FastRa11to12.check_ra11
  · exact SurvivalCompleteGm1FastRa11to12.check_ra12
  · exact SurvivalCompleteGm1FastRa13to14.check_ra13
  · exact SurvivalCompleteGm1FastRa13to14.check_ra14
  · exact SurvivalCompleteGm1FastRa15.check_ra15

theorem sg_floor_Gm1 {ra rh dai dhi ta th : ℕ} {p m : ℝ}
    (hra : ra < 16) (hrh : rh < 16) (hdai : dai < 8) (hdhi : dhi < 8)
    (hta : ta = 0 ∨ ta = 1) (hth : th = 0 ∨ th = 1)
    (hvalid : ¬ ((-1 : ℤ) = 1 ∧ ¬ vLe2 ra rh))
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm : 2 + p ≤ m) :
    sg (-1) ≤ survSum (cntKey (-1) ra rh (2 * dai + 1)
      (2 * dhi + 1) ta th) p m := by
  by_cases hmc : m ≤ 3 + p
  · exact sg_le_of_completenessCheck_compact
      (sg_eq_num (Or.inr (Or.inl ⟨rfl, rfl⟩))) hrh hdai hdhi hta hth hvalid
      (completenessGm1 hra) hp0 hlo hhi hm hmc dataGm1_all
  · exact sg_le_of_completenessCheck_ray
      (sg_eq_num (Or.inr (Or.inl ⟨rfl, rfl⟩))) hrh hdai hdhi hta hth hvalid
      (completenessGm1 hra) hp0 hlo hhi (le_of_not_ge hmc)
      dataGm1_all



theorem dataG0_all : SurvivalCompleteFast.dataG0.all
    (SurvivalEndpoint.survCheckTuple 496473) = true := by
  simp [SurvivalCompleteFast.dataG0, List.all_append, SurvivalShardG0AB.data_check, SurvivalShardG0CD.data_check, SurvivalShardG0EF.data_check, SurvivalShardG0G.data_check]

set_option maxHeartbeats 1600000 in
theorem completenessG0 {ra : ℕ} (hra : ra < 16) :
    completenessCheck (0) SurvivalCompleteFast.dataG0 ra = true := by
  interval_cases ra
  · exact SurvivalCompleteFast.check_ra0
  · exact SurvivalCompleteG0FastRa1to2.check_ra1
  · exact SurvivalCompleteG0FastRa1to2.check_ra2
  · exact SurvivalCompleteG0FastRa3to4.check_ra3
  · exact SurvivalCompleteG0FastRa3to4.check_ra4
  · exact SurvivalCompleteG0FastRa5to6.check_ra5
  · exact SurvivalCompleteG0FastRa5to6.check_ra6
  · exact SurvivalCompleteG0FastRa7to8.check_ra7
  · exact SurvivalCompleteG0FastRa7to8.check_ra8
  · exact SurvivalCompleteG0FastRa9to10.check_ra9
  · exact SurvivalCompleteG0FastRa9to10.check_ra10
  · exact SurvivalCompleteG0FastRa11to12.check_ra11
  · exact SurvivalCompleteG0FastRa11to12.check_ra12
  · exact SurvivalCompleteG0FastRa13to14.check_ra13
  · exact SurvivalCompleteG0FastRa13to14.check_ra14
  · exact SurvivalCompleteG0FastRa15.check_ra15

theorem sg_floor_G0 {ra rh dai dhi ta th : ℕ} {p m : ℝ}
    (hra : ra < 16) (hrh : rh < 16) (hdai : dai < 8) (hdhi : dhi < 8)
    (hta : ta = 0 ∨ ta = 1) (hth : th = 0 ∨ th = 1)
    (hvalid : ¬ ((0 : ℤ) = 1 ∧ ¬ vLe2 ra rh))
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm : 2 + p ≤ m) :
    sg (0) ≤ survSum (cntKey (0) ra rh (2 * dai + 1)
      (2 * dhi + 1) ta th) p m := by
  by_cases hmc : m ≤ 3 + p
  · exact sg_le_of_completenessCheck_compact
      (sg_eq_num (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hrh hdai hdhi hta hth hvalid
      (completenessG0 hra) hp0 hlo hhi hm hmc dataG0_all
  · exact sg_le_of_completenessCheck_ray
      (sg_eq_num (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hrh hdai hdhi hta hth hvalid
      (completenessG0 hra) hp0 hlo hhi (le_of_not_ge hmc)
      dataG0_all



theorem dataG1_all : SurvivalShardG1.data.all
    (SurvivalEndpoint.survCheckTuple 615557) = true := by
  simp [List.all_append, SurvivalShardG1.data_check]

set_option maxHeartbeats 1600000 in
theorem completenessG1 {ra : ℕ} (hra : ra < 16) :
    completenessCheck (1) SurvivalShardG1.data ra = true := by
  interval_cases ra
  · exact SurvivalCompleteG1Ra0.check_ra0
  · exact SurvivalCompleteG1Ra0.check_ra1
  · exact SurvivalCompleteG1Ra0.check_ra2
  · exact SurvivalCompleteG1Ra0.check_ra3
  · exact SurvivalCompleteG1Ra4.check_ra4
  · exact SurvivalCompleteG1Ra4.check_ra5
  · exact SurvivalCompleteG1Ra4.check_ra6
  · exact SurvivalCompleteG1Ra4.check_ra7
  · exact SurvivalCompleteG1Ra8.check_ra8
  · exact SurvivalCompleteG1Ra8.check_ra9
  · exact SurvivalCompleteG1Ra8.check_ra10
  · exact SurvivalCompleteG1Ra8.check_ra11
  · exact SurvivalCompleteG1Ra12A.check_ra12
  · exact SurvivalCompleteG1Ra12A.check_ra13
  · exact SurvivalCompleteG1Ra12B.check_ra14
  · exact SurvivalCompleteG1Ra12B.check_ra15

theorem sg_floor_G1 {ra rh dai dhi ta th : ℕ} {p m : ℝ}
    (hra : ra < 16) (hrh : rh < 16) (hdai : dai < 8) (hdhi : dhi < 8)
    (hta : ta = 0 ∨ ta = 1) (hth : th = 0 ∨ th = 1)
    (hvalid : ¬ ((1 : ℤ) = 1 ∧ ¬ vLe2 ra rh))
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm : 2 + p ≤ m) :
    sg (1) ≤ survSum (cntKey (1) ra rh (2 * dai + 1)
      (2 * dhi + 1) ta th) p m := by
  by_cases hmc : m ≤ 3 + p
  · exact sg_le_of_completenessCheck_compact
      (sg_eq_num (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hrh hdai hdhi hta hth hvalid
      (completenessG1 hra) hp0 hlo hhi hm hmc dataG1_all
  · exact sg_le_of_completenessCheck_ray
      (sg_eq_num (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hrh hdai hdhi hta hth hvalid
      (completenessG1 hra) hp0 hlo hhi (le_of_not_ge hmc)
      dataG1_all


end SurvivalFinal
