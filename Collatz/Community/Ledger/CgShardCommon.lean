import Mathlib
import Collatz.Community.Ledger.CgBernsteinBridge

/-!
# Common shard infrastructure for the `c_g` concrete enumeration
(lean-b lane; `lean-5307cbdbf72e`, stage 2 draft, not yet submitted)

Concrete distinct count tuples are stored as sparse lists
`(k, oa, count)`.  `checkTuple cgnum (tot, good, ends)` is the Bool
form of the six integer Bernstein inequalities per endpoint
(`some 2`, `some 3`, `none` = limit) at the script constants
`L = 787975308`, `D = 1248911316`; a shard file proves
`data.all (checkTuple cgnum) = true` by `decide` and the extraction
lemmas here turn that into `cg g <= cond` via
`CgBernsteinBridge.cg_le_cond_of_bernInt_compact` / `_ray`.

Connection: as in `CgBernsteinBridge.lean`; supports kernel
persistence toward `StepOnS`/`open_steps_iff`, proves neither.
-/

namespace CgShardCommon

open CgBernsteinBridge CgEnumeration CgMobius CgCertificateBridge

/-- Count function from a sparse `(k, oa, count)` list. -/
def cntOf (l : List (ℕ × ℕ × ℕ)) (k oa : ℕ) : ℕ :=
  (l.filter fun x => x.1 == k && x.2.1 == oa).foldl (fun s x => s + x.2.2) 0

/-- Bool Bernstein check for one distinct tuple at script constants. -/
def checkTuple (cgnum : ℤ)
    (tup : List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)) : Bool :=
  tup.2.2.all fun e => (List.range 6).all fun i =>
    match e with
    | some t =>
        decide (0 ≤ bernInt
          (endpointCoeffInt cgnum (cntOf tup.2.1) (cntOf tup.1) t)
          787975308 1248911316 i)
    | none =>
        decide (0 ≤ bernInt
          (infCoeffInt cgnum (cntOf tup.2.1) (cntOf tup.1))
          787975308 1248911316 i)

theorem bernInt_nonneg_of_checkTuple {cgnum : ℤ}
    {tot good : List (ℕ × ℕ × ℕ)} {ends : List (Option ℤ)}
    {e : Option ℤ} {i : ℕ}
    (h : checkTuple cgnum (tot, good, ends) = true) (he : e ∈ ends)
    (hi : i ≤ 5) :
    0 ≤ bernInt
      (match e with
       | some t => endpointCoeffInt cgnum (cntOf good) (cntOf tot) t
       | none => infCoeffInt cgnum (cntOf good) (cntOf tot))
      787975308 1248911316 i := by
  simp only [checkTuple, List.all_eq_true, List.mem_range] at h
  have h1 := h e he i (by omega)
  cases e with
  | some t => simpa using of_decide_eq_true h1
  | none => simpa using of_decide_eq_true h1

theorem cg_le_cond_of_checkTuple_compact {g : ℤ} {cgnum : ℤ}
    (hcg : cg g = (cgnum : ℝ) / 1000000)
    {tot good : List (ℕ × ℕ × ℕ)} {ends : List (Option ℤ)} {p m : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4, 0 < cntOf tot k oa)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p)
    (hcheck : checkTuple cgnum (tot, good, ends) = true)
    (he2 : some 2 ∈ ends) (he3 : some 3 ∈ ends) :
    cg g ≤ CgMobius.cond (mass (cntOf good) p) (moment (cntOf good) p)
      (mass (cntOf tot) p) (moment (cntOf tot) p) m := by
  apply cg_le_cond_of_bernInt_compact (L := 787975308) (D := 1248911316)
    (good := cntOf good) (tot := cntOf tot) hcg hp0 hp1 hp23 (by norm_num) hlo hhi
    hcnt hm1 hm2
  · intro i hi
    simpa using bernInt_nonneg_of_checkTuple hcheck he2 hi
  · intro i hi
    simpa using bernInt_nonneg_of_checkTuple hcheck he3 hi

theorem cg_le_cond_of_checkTuple_ray {g : ℤ} {cgnum : ℤ}
    (hcg : cg g = (cgnum : ℝ) / 1000000)
    {tot good : List (ℕ × ℕ × ℕ)} {ends : List (Option ℤ)} {p m : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp23 : p < 2 / 3)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hcnt : ∃ k ≤ 4, ∃ oa ≤ 4, 0 < cntOf tot k oa)
    (hm1 : 3 + p ≤ m)
    (hcheck : checkTuple cgnum (tot, good, ends) = true)
    (he3 : some 3 ∈ ends) (heinf : none ∈ ends) :
    cg g ≤ CgMobius.cond (mass (cntOf good) p) (moment (cntOf good) p)
      (mass (cntOf tot) p) (moment (cntOf tot) p) m := by
  apply cg_le_cond_of_bernInt_ray (L := 787975308) (D := 1248911316)
    (good := cntOf good) (tot := cntOf tot) hcg hp0 hp1 hp23 (by norm_num) hlo hhi
    hcnt hm1
  · intro i hi
    simpa using bernInt_nonneg_of_checkTuple hcheck he3 hi
  · intro i hi
    simpa using bernInt_nonneg_of_checkTuple hcheck heinf hi

end CgShardCommon
