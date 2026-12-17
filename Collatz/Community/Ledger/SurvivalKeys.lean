import Mathlib
import Collatz.Community.Ledger.SurvivalEndpoint

/-!
# Survival key enumeration + completeness extraction (lean-c,
`lean-5c527b294b14` stage 4 draft, not yet submitted)

Mirrors `audit/verify_lean_c_sg_exact.py` / `verify_lean_c_sg_keys.py`
exactly: keys `ra, rh < 16`, `da, dh` odd, alive thresholds
`ta, th ∈ {0, 1}` (covers every `sa, sh ≥ 2`, `d4a, d4h ∈ {2, 3}`:
`ta = 1` iff `sa = 2, d4a = 3`, else `ta = 0`), `v ≤ 2` if `g = 1`.
Leaves are the 16 paths of the 4-step block tree; alive leaf
`(oa, oh, g4)` contributes basis index `k = oa + min g4 0 - min g 0`.
`canonCounts` is the sparse `(k, oa, count)` list in `(k, oa)` order,
matching the distinct tuples of `lean-c-5c52-sg-tuples.json`
(484/476/404/124 for `g = -2, -1, 0, 1`; exact script: every key's
canon is a distinct tuple and every distinct tuple is hit).
Completeness shards (by `ra`, `decide`) plus the landed tuple shards
then give `sg g ≤ survSum (cntKey ...) p m` via the extraction
lemmas here.  `sg` is not weakened; nothing is asserted without the
tuple-shard Bernstein checks.

Connection: `tau_g ≤ 1 - gamma_g * sg` feeds uniform
`cond_g ≥ c_g (1 - tau_g)`, uniform `F'` floor, iterable `rho < 1`
toward `StepOnS`/`open_steps_iff` for
`noDivergentOrbit`/`noNontrivialCycle`; supports only, Collatz not
proved.
-/

namespace SurvivalKeys

open SurvivalEndpoint SurvivalFloor

/-- `v ≤ 2`: `ra, rh` differ in one of bits 0, 1, 2. -/
def vLe2 (ra rh : ℕ) : Bool :=
  (ra % 2 != rh % 2) || ((ra / 2) % 2 != (rh / 2) % 2)
    || ((ra / 4) % 2 != (rh / 4) % 2)

/-- Block-tree leaves `(oa, oh, g4)`, fuel = steps remaining.
Mirrors the Python `leaves` recursion (modulus `2 ^ fuel`). -/
def leavesGo : ℕ → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    List (ℕ × ℕ × ℤ)
  | 0, gg, _, _, _, _, oa, oh => [(oa, oh, gg)]
  | fuel + 1, gg, r1, r2, d1, d2, oa, oh =>
      [0, 1].flatMap fun c =>
        let xac := (r1 + c * d1) % 2 ^ (fuel + 1)
        let xhc := (r2 + c * d2) % 2 ^ (fuel + 1)
        let ba := xac % 2
        let bh := xhc % 2
        leavesGo fuel (gg + bh - ba)
          ((if ba = 1 then (3 * xac + 1) / 2 else xac / 2) % 2 ^ fuel)
          ((if bh = 1 then (3 * xhc + 1) / 2 else xhc / 2) % 2 ^ fuel)
          ((d1 * (if ba = 1 then 3 else 1)) % 2 ^ fuel)
          ((d2 * (if bh = 1 then 3 else 1)) % 2 ^ fuel)
          (oa + ba) (oh + bh)

def leaves (g : ℤ) (ra rh da dh : ℕ) : List (ℕ × ℕ × ℤ) :=
  leavesGo 4 g ra rh da dh 0 0

/-- Basis index of an alive leaf. -/
def kOf (g : ℤ) (leaf : ℕ × ℕ × ℤ) : ℕ :=
  ((leaf.1 : ℤ) + min leaf.2.2 0 - min g 0).toNat

/-- Alive-leaf counts by `(k, oa)` for one key. -/
def cntKey (g : ℤ) (ra rh da dh ta th : ℕ) (k oa : ℕ) : ℕ :=
  ((leaves g ra rh da dh).filter fun leaf =>
    decide (ta ≤ leaf.1) && decide (th ≤ leaf.2.1)
      && decide (kOf g leaf = k) && decide (leaf.1 = oa)).length

/-- Sparse canonical count list, `(k, oa)` order, positive counts. -/
def canonCounts (g : ℤ) (ra rh da dh ta th : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  ((List.range 5).product (List.range 5)).filterMap fun q =>
    let c := cntKey g ra rh da dh ta th q.1 q.2
    if 0 < c then some (q.1, q.2, c) else none

theorem foldl_add_init (l : List (ℕ × ℕ × ℕ)) (init : ℕ) :
    l.foldl (fun s x => s + x.2.2) init
      = init + l.foldl (fun s x => s + x.2.2) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (init := init + x.2.2), ih (init := 0 + x.2.2)]
      omega

theorem survCntOf_cons (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ))
    (k oa : ℕ) :
    survCntOf (x :: l) k oa
      = (if x.1 = k ∧ x.2.1 = oa then x.2.2 else 0)
        + survCntOf l k oa := by
  unfold survCntOf
  rw [List.filter_cons]
  by_cases h : (x.1 == k && x.2.1 == oa) = true
  · rw [if_pos h]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [if_pos h, List.foldl_cons, foldl_add_init]
    simp
  · rw [if_neg h]
    have h' : ¬ (x.1 = k ∧ x.2.1 = oa) := by
      intro hh
      apply h
      simp [hh.1, hh.2]
    rw [if_neg h']
    simp

theorem survCntOf_filterMap_grid (cnt : ℕ → ℕ → ℕ)
    (xs : List (ℕ × ℕ)) (hxs : xs.Nodup) (k oa : ℕ) :
    survCntOf (xs.filterMap fun q =>
        if 0 < cnt q.1 q.2 then some (q.1, q.2, cnt q.1 q.2)
        else none) k oa
      = if (k, oa) ∈ xs then cnt k oa else 0 := by
  induction xs with
  | nil => simp [survCntOf]
  | cons q xs ih =>
      rw [List.nodup_cons] at hxs
      rw [List.filterMap_cons]
      by_cases hc : 0 < cnt q.1 q.2
      · rw [if_pos hc, survCntOf_cons, ih hxs.2]
        by_cases hq : (k, oa) = q
        · subst hq
          rw [if_pos List.mem_cons_self,
            if_neg hxs.1]
          simp
        · have hne : ¬ (q.1 = k ∧ q.2 = oa) := by
            intro hh
            apply hq
            exact Prod.ext hh.1.symm hh.2.symm
          rw [if_neg hne]
          simp only [List.mem_cons]
          by_cases hm : (k, oa) ∈ xs
          · simp [hm]
          · simp [hq, hm]
      · rw [if_neg hc, ih hxs.2]
        have hcnt : cnt q.1 q.2 = 0 := by omega
        by_cases hq : (k, oa) = q
        · subst hq
          rw [if_pos List.mem_cons_self,
            if_neg hxs.1, hcnt]
        · simp only [List.mem_cons]
          by_cases hm : (k, oa) ∈ xs
          · simp [hm]
          · simp [hq, hm]

theorem survCntOf_canonCounts {g : ℤ} {ra rh da dh ta th k oa : ℕ}
    (hk : k < 5) (hoa : oa < 5) :
    survCntOf (canonCounts g ra rh da dh ta th) k oa
      = cntKey g ra rh da dh ta th k oa := by
  unfold canonCounts
  rw [survCntOf_filterMap_grid _ _ ?_ k oa]
  · rw [if_pos]
    exact List.mem_product.mpr
      ⟨List.mem_range.mpr hk, List.mem_range.mpr hoa⟩
  · exact List.Nodup.product List.nodup_range List.nodup_range

theorem survSum_canonCounts {g : ℤ} {ra rh da dh ta th : ℕ}
    (p m : ℝ) :
    survSum (survCntOf (canonCounts g ra rh da dh ta th)) p m
      = survSum (cntKey g ra rh da dh ta th) p m := by
  unfold survSum
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_product, Finset.mem_range] at hx
  rw [survCntOf_canonCounts hx.1 hx.2]

/-- Extraction, compact regime: canon tuple in a checked data list
gives the survival floor for the key. -/
theorem sg_le_survSum_cntKey_compact {g : ℤ} {sgnum : ℤ}
    (hsg : sg g = (sgnum : ℝ) / 1000000)
    {ra rh da dh ta th : ℕ}
    {data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ends : List (Option ℤ)} {p m : ℝ}
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p)
    (hdata : data.all (survCheckTuple sgnum) = true)
    (hmem : (canonCounts g ra rh da dh ta th, ends) ∈ data)
    (he2 : some 2 ∈ ends) (he3 : some 3 ∈ ends) :
    sg g ≤ survSum (cntKey g ra rh da dh ta th) p m := by
  rw [← survSum_canonCounts p m]
  exact sg_le_survSum_of_survCheckTuple_compact hsg hp0 hlo hhi hm1 hm2
    (List.all_eq_true.mp hdata _ hmem) he2 he3

/-- Extraction, ray regime. -/
theorem sg_le_survSum_cntKey_ray {g : ℤ} {sgnum : ℤ}
    (hsg : sg g = (sgnum : ℝ) / 1000000)
    {ra rh da dh ta th : ℕ}
    {data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ))}
    {ends : List (Option ℤ)} {p m : ℝ}
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm1 : 3 + p ≤ m)
    (hdata : data.all (survCheckTuple sgnum) = true)
    (hmem : (canonCounts g ra rh da dh ta th, ends) ∈ data)
    (he3 : some 3 ∈ ends) (heinf : none ∈ ends) :
    sg g ≤ survSum (cntKey g ra rh da dh ta th) p m := by
  rw [← survSum_canonCounts p m]
  exact sg_le_survSum_of_survCheckTuple_ray hsg hp0 hlo hhi hm1
    (List.all_eq_true.mp hdata _ hmem) he3 heinf

/-- Bool completeness check for one `ra` shard: every valid key's
canon tuple (with all three ends) is in `data`.  Shard files prove
this by `decide` for each `ra < 16` (probe decide cost first). -/
def completenessCheck (g : ℤ)
    (data : List (List (ℕ × ℕ × ℕ) × List (Option ℤ)))
    (ra : ℕ) : Bool :=
  (List.range 16).all fun rh =>
    (List.range 8).all fun dai =>
      (List.range 8).all fun dhi =>
        [0, 1].all fun ta =>
          [0, 1].all fun th =>
            if g = 1 ∧ ¬ vLe2 ra rh then true
            else decide ((canonCounts g ra rh (2 * dai + 1)
              (2 * dhi + 1) ta th, [some 2, some 3, none]) ∈ data)

end SurvivalKeys
