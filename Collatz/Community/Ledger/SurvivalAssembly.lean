import Mathlib
import Collatz.Community.Ledger.SurvivalKeys

/-! Survival assembly extraction (lean-c, lean-5c527b294b14 stage 5): a passed completenessCheck plus a passed
tuple-data Bernstein check give the sg floor for every valid key,
in both m regimes. sg values unchanged, not weakened.

Connection: tau_g <= 1 - gamma_g * sg feeds uniform
cond_g >= c_g (1 - tau_g), uniform F' floor, iterable rho < 1
toward StepOnS/open_steps_iff for noDivergentOrbit/noNontrivialCycle;
supports only, Collatz not proved. -/

namespace SurvivalAssembly

open SurvivalKeys SurvivalFloor

theorem mem_of_completenessCheck {g : ℤ}
    {data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ra rh dai dhi ta th : ℕ}
    (hrh : rh < 16) (hdai : dai < 8) (hdhi : dhi < 8)
    (hta : ta = 0 ∨ ta = 1) (hth : th = 0 ∨ th = 1)
    (hvalid : ¬ (g = 1 ∧ ¬ vLe2 ra rh))
    (h : completenessCheck g data ra = true) :
    (canonCounts g ra rh (2 * dai + 1) (2 * dhi + 1) ta th,
      [some 2, some 3, none]) ∈ data := by
  unfold completenessCheck at h
  rw [List.all_eq_true] at h
  have h1 := h rh (List.mem_range.mpr hrh)
  rw [List.all_eq_true] at h1
  have h2 := h1 dai (List.mem_range.mpr hdai)
  rw [List.all_eq_true] at h2
  have h3 := h2 dhi (List.mem_range.mpr hdhi)
  rw [List.all_eq_true] at h3
  have h4 := h3 ta (by rcases hta with rfl | rfl <;> simp)
  rw [List.all_eq_true] at h4
  have h5 := h4 th (by rcases hth with rfl | rfl <;> simp)
  rw [if_neg hvalid] at h5
  exact of_decide_eq_true h5

theorem sg_le_of_completenessCheck_compact {g : ℤ} {sgnum : ℤ}
    (hsg : sg g = (sgnum : ℝ) / 1000000)
    {ra rh dai dhi ta th : ℕ}
    {data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {p m : ℝ}
    (hrh : rh < 16) (hdai : dai < 8) (hdhi : dhi < 8)
    (hta : ta = 0 ∨ ta = 1) (hth : th = 0 ∨ th = 1)
    (hvalid : ¬ (g = 1 ∧ ¬ vLe2 ra rh))
    (hcheck : completenessCheck g data ra = true)
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p)
    (hdata : data.all (SurvivalEndpoint.survCheckTuple sgnum)
      = true) :
    sg g ≤ survSum (cntKey g ra rh (2 * dai + 1) (2 * dhi + 1)
      ta th) p m :=
  sg_le_survSum_cntKey_compact hsg hp0 hlo hhi hm1 hm2 hdata
    (mem_of_completenessCheck hrh hdai hdhi hta hth hvalid hcheck)
    (by simp) (by simp)

theorem sg_le_of_completenessCheck_ray {g : ℤ} {sgnum : ℤ}
    (hsg : sg g = (sgnum : ℝ) / 1000000)
    {ra rh dai dhi ta th : ℕ}
    {data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {p m : ℝ}
    (hrh : rh < 16) (hdai : dai < 8) (hdhi : dhi < 8)
    (hta : ta = 0 ∨ ta = 1) (hth : th = 0 ∨ th = 1)
    (hvalid : ¬ (g = 1 ∧ ¬ vLe2 ra rh))
    (hcheck : completenessCheck g data ra = true)
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm1 : 3 + p ≤ m)
    (hdata : data.all (SurvivalEndpoint.survCheckTuple sgnum)
      = true) :
    sg g ≤ survSum (cntKey g ra rh (2 * dai + 1) (2 * dhi + 1)
      ta th) p m :=
  sg_le_survSum_cntKey_ray hsg hp0 hlo hhi hm1 hdata
    (mem_of_completenessCheck hrh hdai hdhi hta hth hvalid hcheck)
    (by simp) (by simp)

theorem sg_eq_num {g : ℤ} {sgnum : ℤ}
    (hg : (g = -2 ∧ sgnum = 629913) ∨ (g = -1 ∧ sgnum = 565169)
      ∨ (g = 0 ∧ sgnum = 496473) ∨ (g = 1 ∧ sgnum = 615557)) :
    sg g = (sgnum : ℝ) / 1000000 := by
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [sg] <;> norm_num

end SurvivalAssembly
