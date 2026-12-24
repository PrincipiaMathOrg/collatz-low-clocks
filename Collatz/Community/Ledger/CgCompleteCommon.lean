import Mathlib
import Collatz.Community.Ledger.CgShardCommon

/-!
# Completeness definitions for the `c_g` concrete enumeration
(lean-b lane; `lean-5307cbdbf72e`, stage 3; all 2138 shard tuples landed)

Mirror of `audit/verify_lean_c_cg_enumeration.py` `paths()` / key loop,
verified set-equal to the shard data by
`audit/verify_lean_b_cg_completeness_data.py` (ALL PASS 2026-12-16:
g in -2,-1,0: 65536 key-regimes each, distinct 564/558/552; g=1: 57344
key-regimes, distinct 464; k in 0..4 on every path).

Plan: per-g completeness files import that g's `CgShard*` data lists,
form `distinctData g` as their concatenation, and prove by `decide`
(sharded by `ra`, probe cost first) that every valid key-regime tuple
`(canon tot, canon good, ends)` lies in `distinctData g`, together
with `k <= 4` on all paths (so `canon` over `k, oa < 5` drops nothing).
Consumer: membership + shard `data_check` + `cntOf_canon` +
`CgShardCommon.cg_le_cond_of_checkTuple_compact/ray`.
No `native_decide` (would add an axiom); kernel `decide` only.
-/

namespace CgCompleteCommon

open CgShardCommon

/-- One path state: `(gg, Ra, Rh, Da, Dh, oa, oh)`. -/
abbrev PathState := ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Step `t` (0..3) of `paths()`: bit `c` of `cbits`, `r = 4 - t`. -/
def pathStep (cbits t : ℕ) (s : PathState) : PathState :=
  let (gg, Ra, Rh, Da, Dh, oa, oh) := s
  let c := (cbits / 2 ^ t) % 2
  let r := 4 - t
  let xac := (Ra + c * Da) % 2 ^ r
  let xhc := (Rh + c * Dh) % 2 ^ r
  let ba := xac % 2
  let bh := xhc % 2
  let gg' := gg + (bh : ℤ) - (ba : ℤ)
  if t < 3 then
    let mod2 := 2 ^ (r - 1)
    (gg',
     (if ba = 1 then (3 * xac + 1) / 2 else xac / 2) % mod2,
     (if bh = 1 then (3 * xhc + 1) / 2 else xhc / 2) % mod2,
     (Da * (if ba = 1 then 3 else 1)) % mod2,
     (Dh * (if bh = 1 then 3 else 1)) % mod2,
     oa + ba, oh + bh)
  else
    (gg', Ra, Rh, Da, Dh, oa + ba, oh + bh)

/-- `(oa, oh, k)` for one `cbits`, `k = oa + min gg 0 - min g 0`
(as `ℤ`, so the `0 <= k <= 4` side condition stays visible). -/
def pathResult (g : ℤ) (ra rh da dh cbits : ℕ) : ℕ × ℕ × ℤ :=
  let s := pathStep cbits 3 (pathStep cbits 2
    (pathStep cbits 1 (pathStep cbits 0 (g, ra, rh, da, dh, 0, 0))))
  (s.2.2.2.2.2.1, s.2.2.2.2.2.2,
   (s.2.2.2.2.2.1 : ℤ) + min s.1 0 - min g 0)

/-- 2-adic valuation cap of `ra - rh mod 16` (`v_of` in the script). -/
def vOf (ra rh : ℕ) : ℕ :=
  let diff := (ra + 16 - rh) % 16
  if diff = 0 then 4
  else if diff % 2 = 1 then 0
  else if (diff / 2) % 2 = 1 then 1
  else if (diff / 4) % 2 = 1 then 2
  else 3

/-- All 16 path results of a key, computed once (decide cost). -/
def keyPaths (g : ℤ) (ra rh da dh : ℕ) : List (ℕ × ℕ × ℤ) :=
  (List.range 16).map (pathResult g ra rh da dh)

/-- Count of paths landing in `(k, oa)` and passing the `tot` filter
(`oa + sa >= d4a`, `oh + sh >= d4h`; ℕ form of the script's
`oa >= d4a - sa`), resp. also the `good` filter `g + oh - oa <= 0`
when `goodOnly`. -/
def keyCntOf (g : ℤ) (paths : List (ℕ × ℕ × ℤ))
    (sa sh d4a d4h : ℕ) (goodOnly : Bool) (k oa : ℕ) : ℕ :=
  (paths.filter fun r =>
    decide (r.1 = oa ∧ r.2.2 = (k : ℤ) ∧ d4a ≤ r.1 + sa
      ∧ d4h ≤ r.2.1 + sh
      ∧ (goodOnly = false ∨ g + (r.2.1 : ℤ) - (r.1 : ℤ) ≤ 0))).length

/-- Canonical sparse list of a count function, `(k, oa)` lexicographic,
positive entries only: exactly the shard-data format. -/
def canon (cnt : ℕ → ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  (((List.range 5).product (List.range 5)).filter
    fun p => cnt p.1 p.2 != 0).map fun p => (p.1, p.2, cnt p.1 p.2)

/-- The tuple a key-regime produces, in shard-data format. -/
def keyTupleOf (g : ℤ) (paths : List (ℕ × ℕ × ℤ))
    (sa sh d4a d4h : ℕ) (ends : List (Option ℤ)) :
    List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ) :=
  (canon (keyCntOf g paths sa sh d4a d4h false),
   canon (keyCntOf g paths sa sh d4a d4h true), ends)

/-- Bool completeness check for one `ra` slice against a distinct-data
list: every valid key-regime is either tot-empty or in the list, and
every path has `0 <= k <= 4`. Regimes `(sa, sh, ends)` and
`da, dh in {1,3,5,7}`, `d4a, d4h in {2,3}` as in the script;
`g = 1` requires `vOf ra rh <= 2`. -/
def completeCheckRa (g : ℤ)
    (distinctData :
      List (List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (Option ℤ)))
    (ra : ℕ) : Bool :=
  (List.range 16).all fun rh =>
  [1, 3, 5, 7].all fun da =>
  [1, 3, 5, 7].all fun dh =>
    let paths := keyPaths g ra rh da dh
    (paths.all fun r => decide (0 ≤ r.2.2 ∧ r.2.2 ≤ 4)) &&
    [(2, 2, [some 2, some 3]), (2, 3, [some 2, some 3]),
     (3, 2, [some 3, none]), (3, 3, [some 3, none])].all
      fun regime =>
    [2, 3].all fun d4a =>
    [2, 3].all fun d4h =>
      if g = 1 ∧ 2 < vOf ra rh then true
      else
        let tup := keyTupleOf g paths regime.1 regime.2.1 d4a d4h
          regime.2.2
        tup.1.isEmpty || distinctData.contains tup

/-- Bool-predicate `filter_filter` (Mathlib's is for `DecidablePred`). -/
theorem filter_filter_bool {α : Type*} (p q : α → Bool) (l : List α) :
    (l.filter q).filter p = l.filter (fun a => q a && p a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : q a = true <;> by_cases hp : p a = true <;>
      simp [List.filter_cons, hq, hp, ih]


/-- Fold over the canon filter of a list not containing `(k, oa)`. -/
theorem foldl_filter_canon_zero {cnt : ℕ → ℕ → ℕ} {k oa : ℕ} :
    ∀ (l : List (ℕ × ℕ)) (acc : ℕ), (k, oa) ∉ l →
      (l.filter fun p => (cnt p.1 p.2 != 0) && (p.1 == k && p.2 == oa)).foldl
        (fun s p => s + cnt p.1 p.2) acc = acc
  | [], acc, _ => rfl
  | a :: l, acc, h => by
    have ha : a ≠ (k, oa) := fun he => h (he ▸ List.mem_cons_self)
    have hl : (k, oa) ∉ l := fun hm => h (List.mem_cons_of_mem a hm)
    by_cases hcond :
        ((cnt a.1 a.2 != 0) && (a.1 == k && a.2 == oa)) = true
    · exfalso
      apply ha
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact Prod.ext hcond.2.1 hcond.2.2
    · simp [List.filter_cons, hcond, foldl_filter_canon_zero l acc hl]

/-- Fold over the canon filter of a duplicate-free list containing
`(k, oa)` recovers `cnt k oa`. -/
theorem foldl_filter_canon_eq {cnt : ℕ → ℕ → ℕ} {k oa : ℕ} :
    ∀ (l : List (ℕ × ℕ)) (acc : ℕ), (k, oa) ∈ l → l.Nodup →
      (l.filter fun p => (cnt p.1 p.2 != 0) && (p.1 == k && p.2 == oa)).foldl
        (fun s p => s + cnt p.1 p.2) acc = acc + cnt k oa
  | [], acc, hmem, _ => by simp at hmem
  | a :: l, acc, hmem, hnd => by
    by_cases ha : a = (k, oa)
    · subst ha
      have hl : (k, oa) ∉ l := (List.nodup_cons.mp hnd).1
      by_cases hc : cnt k oa = 0
      · simp [List.filter_cons, hc, foldl_filter_canon_zero l acc hl]
      · simp [List.filter_cons, hc,
          foldl_filter_canon_zero l (acc + cnt k oa) hl]
    · have hmem' : (k, oa) ∈ l := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm ha
        · exact h
      by_cases hcond :
          ((cnt a.1 a.2 != 0) && (a.1 == k && a.2 == oa)) = true
      · exfalso
        apply ha
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact Prod.ext hcond.2.1 hcond.2.2
      · simp [List.filter_cons, hcond,
          foldl_filter_canon_eq l acc hmem' (List.nodup_cons.mp hnd).2]

/-- `cntOf` recovers a count function from its canonical sparse list
on the `k, oa < 5` grid (all `mass`/`moment` sums range over).
Proof: filter_map/filter_filter_bool/foldl_map + induction helpers. -/
theorem cntOf_canon (cnt : ℕ → ℕ → ℕ) {k oa : ℕ}
    (hk : k < 5) (hoa : oa < 5) :
    cntOf (canon cnt) k oa = cnt k oa := by
  simp only [canon, cntOf, List.filter_map, filter_filter_bool,
    List.foldl_map, Function.comp_apply]
  have h := foldl_filter_canon_eq (cnt := cnt) ((List.range 5).product (List.range 5)) 0
    (List.mem_product.mpr ⟨List.mem_range.mpr hk, List.mem_range.mpr hoa⟩)
    (by decide)
  simpa using h

end CgCompleteCommon
