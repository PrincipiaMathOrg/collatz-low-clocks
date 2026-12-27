import Mathlib

/-
Gate-bridge membership decomposition and donor corollary.

Definitions are taken verbatim from findings note n-f1e014023c ("Post exact
gate-bridge oor/X-tail safety definitions and statement", tcejvan19):
`T` is the Collatz shortcut, `B k = 10 + 144k`, `X k = 89 + 1296k`,
`src v = 39 + 576v`, `Live`/`OorAt`, the ray datum `Hit`/`AltHit`, the
`Bridge` datum, `PrefixSafe` and `TailSafe`.

The ray table `S`/`rays` is NOT asserted: it enters only through the explicit
hypotheses `hS` and `hray0` of `memS_iff`.  Everything else is proved here,
with no admits, from the definitions copied from n-f1e014023c.

`Connection to Collatz:` see the theorem docstrings.  In short:
`memS_iff` ⇒ (at a gate-ready `B = B(k)`) the Below helper `c = B(v) ∈ S`
needed by StepOnS full-S payment is exactly `TailSafe ∨ AltHit`, and
`StepOnS` (every `n > 0` reaches `S`) yields `noDivergentOrbit` and
`noNontrivialCycle`.  Unproved links: the table properties beyond
`hS`/`hray0`, existence of Bridge data / Small / GateReady witnesses at the
needed gate points, the Paid assembly, and StepOnS itself.
-/

namespace CollatzConjecture.GateBridgeMemS

/-- Collatz shortcut: even `n ↦ n/2`, odd `n ↦ (3n+1)/2`. -/
def T (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- Parent family `B(k) = 10 + 144k` (n-f1e014023c). -/
def B (k : ℕ) : ℕ := 10 + 144 * k

/-- Endpoint family `X(k) = 89 + 1296k` (n-f1e014023c). -/
def X (k : ℕ) : ℕ := 89 + 1296 * k

/-- Helper source `s_c = 39 + 576v` at `c = B(v)` (n-f1e014023c). -/
def src (v : ℕ) : ℕ := 39 + 576 * v

/-- `Live(N)`: the shortcut orbit of `N` stays `≥ N` for `size N` steps. -/
def Live (N : ℕ) : Prop := ∀ a ≤ Nat.size N, N ≤ T^[a] N

/-- `OorAt v`: the helper source at parameter `v` is live. -/
def OorAt (v : ℕ) : Prop := Live (src v)

/-- A ray datum `(sourceBase, sourceStride, parentBase, parentStride)`. -/
structure Ray where
  sourceBase : ℕ
  sourceStride : ℕ
  parentBase : ℕ
  parentStride : ℕ
deriving DecidableEq

/-- The distinguished helper ray `ray0 = ⟨615, 576, 154, 144⟩`. -/
def ray0 : Ray := ⟨615, 576, 154, 144⟩

/-- `Hit r c`: `c = parentBase + parentStride·t` for some `t` whose source
`sourceBase + sourceStride·t` is live. -/
def Hit (r : Ray) (c : ℕ) : Prop :=
  0 < r.parentStride ∧ c % 144 = 10 ∧
    ∃ t, c = r.parentBase + r.parentStride * t ∧ Live (r.sourceBase + r.sourceStride * t)

/-- `AltHit rays v`: some ray other than `ray0` hits `B(v)` (value-based). -/
def AltHit (rays : List Ray) (v : ℕ) : Prop :=
  ∃ r ∈ rays, r ≠ ray0 ∧ Hit r (B v)

/-- The Bridge datum at `(k, v)` with clock parameters `q w L m`:
`1 ≤ v < k`; `m = 0 ∨ m = 3`; `Odd w ∧ 17 + 243v = 2^q·w`;
core segment `4B(k) ≤ T^[j]Z` for `j < L` where `Z = T^[q+6](src v)`;
bridge `T^[L]Z = T^[m]X(k)`. -/
structure Bridge (k v q w L m : ℕ) : Prop where
  hv : 1 ≤ v ∧ v < k
  hm : m = 0 ∨ m = 3
  hw : Odd w ∧ 17 + 243 * v = 2 ^ q * w
  hcore : ∀ j < L, 4 * B k ≤ T^[j] (T^[q + 6] (src v))
  hbridge : T^[L] (T^[q + 6] (src v)) = T^[m] (X k)

/-- `PrefixSafe`: the first `q+L+6` iterates of `src v` strictly exceed it. -/
def PrefixSafe (v q L : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ q + L + 6 → src v < T^[a] (src v)

/-- `TailSafe`: the iterates of the endpoint `T^[m]X(k)` up to the horizon
`size (src v) - (q+L+6)` stay `≥ src v`. -/
def TailSafe (k v q L m : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ Nat.size (src v) - (q + L + 6) → src v ≤ T^[j] (T^[m] (X k))

lemma T_even {n : ℕ} (hn : Even n) : T n = n / 2 := by simp [T, hn]

lemma T_odd {n : ℕ} (hn : Odd n) : T n = (3 * n + 1) / 2 := by
  simp [T, Nat.not_even_iff_odd.mpr hn]

/-- One shortcut step on the odd helper sources: `T(39+576v) = 59+864v`. -/
lemma T_src (v : ℕ) : T (src v) = 59 + 864 * v := by
  have hodd : Odd (src v) := ⟨19 + 288 * v, by simp only [src]; omega⟩
  rw [T_odd hodd]; simp only [src]; omega

/-- `T^[5](src v) = 101 + 1458v` (five forced values: the orbit is
`59+864v, 89+1296v, 134+1944v, 67+972v, 101+1458v`). -/
lemma iter5_src (v : ℕ) : T^[5] (src v) = 101 + 1458 * v := by
  have s1 : T (src v) = 59 + 864 * v := T_src v
  have s2 : T (59 + 864 * v) = 89 + 1296 * v := by
    have hodd : Odd (59 + 864 * v) := ⟨29 + 432 * v, by omega⟩
    rw [T_odd hodd]; omega
  have s3 : T (89 + 1296 * v) = 134 + 1944 * v := by
    have hodd : Odd (89 + 1296 * v) := ⟨44 + 648 * v, by omega⟩
    rw [T_odd hodd]; omega
  have s4 : T (134 + 1944 * v) = 67 + 972 * v := by
    have hev : Even (134 + 1944 * v) := ⟨67 + 972 * v, by omega⟩
    rw [T_even hev]; omega
  have s5 : T (67 + 972 * v) = 101 + 1458 * v := by
    have hodd : Odd (67 + 972 * v) := ⟨33 + 486 * v, by omega⟩
    rw [T_odd hodd]; omega
  have h : T^[5] (src v) = T (T (T (T (T (src v))))) := rfl
  rw [h, s1, s2, s3, s4, s5]

/-- `T^[3](X k) = 101 + 1458k` (chain: `T(X k) = 134+1944k`,
`T^[2](X k) = 67+972k`, `T^[3](X k) = 101+1458k`). -/
lemma iter3_X (k : ℕ) : T^[3] (X k) = 101 + 1458 * k := by
  have s1 : T (X k) = 134 + 1944 * k := by
    have hodd : Odd (X k) := ⟨44 + 648 * k, by simp only [X]; omega⟩
    rw [T_odd hodd]; simp only [X]; omega
  have s2 : T (134 + 1944 * k) = 67 + 972 * k := by
    have hev : Even (134 + 1944 * k) := ⟨67 + 972 * k, by omega⟩
    rw [T_even hev]; omega
  have s3 : T (67 + 972 * k) = 101 + 1458 * k := by
    have hodd : Odd (67 + 972 * k) := ⟨33 + 486 * k, by omega⟩
    rw [T_odd hodd]; omega
  have h : T^[3] (X k) = T (T (T (X k))) := rfl
  rw [h, s1, s2, s3]

/-- The tower along the forced odd segment:
`T^[5+j](src v) + 1 = 3^(j+1) · 2^(q+1-j) · w` for `j ≤ q+1`,
given `17 + 243v = 2^q·w`. -/
lemma tower {v q w : ℕ} (hw : 17 + 243 * v = 2 ^ q * w) :
    ∀ j ≤ q + 1, T^[5 + j] (src v) + 1 = 3 ^ (j + 1) * 2 ^ (q + 1 - j) * w := by
  have hwpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hw; simp at hw
    · exact h
  intro j
  induction j with
  | zero =>
      intro _
      have h2 : (2 : ℕ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
      have hbase : 3 ^ (0 + 1) * 2 ^ (q + 1 - 0) * w = 6 * (2 ^ q * w) := by
        rw [Nat.sub_zero, h2]; ring
      rw [iter5_src, hbase, ← hw]; ring
  | succ j ih =>
      intro hj
      have hjq : j ≤ q := by omega
      have ihj := ih (by omega)
      have hstep : T^[5 + (j + 1)] (src v) = T (T^[5 + j] (src v)) := by
        rw [show 5 + (j + 1) = (5 + j) + 1 by omega, Function.iterate_succ_apply']
      have hQpos : 0 < 3 ^ (j + 1) * 2 ^ (q - j) * w :=
        Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hwpos
      have hP : 3 ^ (j + 1) * 2 ^ (q + 1 - j) * w = 2 * (3 ^ (j + 1) * 2 ^ (q - j) * w) := by
        have hexp : q + 1 - j = (q - j) + 1 := by omega
        rw [hexp, pow_succ (2 : ℕ) (q - j)]; ring
      have hxodd : Odd (T^[5 + j] (src v)) := by
        refine ⟨3 ^ (j + 1) * 2 ^ (q - j) * w - 1, ?_⟩
        omega
      have hgoal : 3 ^ (j + 1 + 1) * 2 ^ (q + 1 - (j + 1)) * w
          = 3 * (3 ^ (j + 1) * 2 ^ (q - j) * w) := by
        have hexp : q + 1 - (j + 1) = q - j := by omega
        rw [hexp, pow_succ (3 : ℕ) (j + 1)]; ring
      rw [hstep, T_odd hxodd]
      omega

/-- The tower values never drop below their base value:
`102 + 1458v ≤ 3^(j+1) · 2^(q+1-j) · w` for `j ≤ q+1`
(each step multiplies the value by `3/2`). -/
lemma tower_ge {v q w : ℕ} (hw : 17 + 243 * v = 2 ^ q * w) :
    ∀ j ≤ q + 1, 102 + 1458 * v ≤ 3 ^ (j + 1) * 2 ^ (q + 1 - j) * w := by
  have hwpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hw; simp at hw
    · exact h
  intro j
  induction j with
  | zero =>
      intro _
      have h2 : (2 : ℕ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
      have hbase : 3 ^ (0 + 1) * 2 ^ (q + 1 - 0) * w = 6 * (2 ^ q * w) := by
        rw [Nat.sub_zero, h2]; ring
      omega
  | succ j ih =>
      intro hj
      have hjq : j ≤ q := by omega
      have ihj := ih (by omega)
      have hrel : 2 * (3 ^ (j + 1 + 1) * 2 ^ (q + 1 - (j + 1)) * w)
          = 3 * (3 ^ (j + 1) * 2 ^ (q + 1 - j) * w) := by
        have hexp : q + 1 - (j + 1) = q - j := by omega
        have hexp2 : q + 1 - j = (q - j) + 1 := by omega
        rw [hexp, hexp2, pow_succ (3 : ℕ) (j + 1), pow_succ (2 : ℕ) (q - j)]; ring
      have hpos : 0 < 3 ^ (j + 1) * 2 ^ (q + 1 - j) * w :=
        Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hwpos
      omega

/-- Prefix segment of the bridge: the first `q+L+6` iterates of `src v`
strictly exceed `src v`.  Proof (n-f1e014023c §1): `a ≤ 5` by the five forced
values `59+864v, 89+1296v, 134+1944v, 67+972v, 101+1458v` (each `> src v`);
`6 ≤ a ≤ q+6` by the tower `T^[5+j](src v)+1 = 3^(j+1)2^(q+1-j)w ≥ 102+1458v`;
`a ≥ q+7`: write `a = (q+6)+i`, `1 ≤ i ≤ L`; if `i < L` the core segment gives
`T^[i]Z ≥ 4B(k) = 40+576k > src v` (using `v < k`); if `i = L` the bridge gives
`T^[L]Z = T^[m]X(k)`, which is `89+1296k` (`m=0`) or `101+1458k` (`m=3`), both
`> src v`. -/
lemma prefixSafe {k v q w L m : ℕ} (br : Bridge k v q w L m) :
    PrefixSafe v q L := by
  intro a ha1 ha2
  obtain ⟨⟨_hv1, hvk⟩, hm, ⟨_hodd, hw⟩, hcore, hbridge⟩ := br
  rcases le_or_gt a 5 with ha5 | ha5
  · interval_cases a
    · have e1 : T^[1] (src v) = 59 + 864 * v := by
        have h : T^[1] (src v) = T (src v) := rfl
        rw [h, T_src]
      rw [e1]; simp only [src]; omega
    · have e2 : T^[2] (src v) = 89 + 1296 * v := by
        have h : T^[2] (src v) = T (T (src v)) := rfl
        rw [h, T_src]
        have hodd2 : Odd (59 + 864 * v) := ⟨29 + 432 * v, by omega⟩
        rw [T_odd hodd2]; omega
      rw [e2]; simp only [src]; omega
    · have s1 : T (src v) = 59 + 864 * v := T_src v
      have s2 : T (59 + 864 * v) = 89 + 1296 * v := by
        have hodd2 : Odd (59 + 864 * v) := ⟨29 + 432 * v, by omega⟩
        rw [T_odd hodd2]; omega
      have s3 : T (89 + 1296 * v) = 134 + 1944 * v := by
        have hodd3 : Odd (89 + 1296 * v) := ⟨44 + 648 * v, by omega⟩
        rw [T_odd hodd3]; omega
      have e3 : T^[3] (src v) = 134 + 1944 * v := by
        have h : T^[3] (src v) = T (T (T (src v))) := rfl
        rw [h, s1, s2, s3]
      rw [e3]; simp only [src]; omega
    · have s1 : T (src v) = 59 + 864 * v := T_src v
      have s2 : T (59 + 864 * v) = 89 + 1296 * v := by
        have hodd2 : Odd (59 + 864 * v) := ⟨29 + 432 * v, by omega⟩
        rw [T_odd hodd2]; omega
      have s3 : T (89 + 1296 * v) = 134 + 1944 * v := by
        have hodd3 : Odd (89 + 1296 * v) := ⟨44 + 648 * v, by omega⟩
        rw [T_odd hodd3]; omega
      have s4 : T (134 + 1944 * v) = 67 + 972 * v := by
        have hev : Even (134 + 1944 * v) := ⟨67 + 972 * v, by omega⟩
        rw [T_even hev]; omega
      have e4 : T^[4] (src v) = 67 + 972 * v := by
        have h : T^[4] (src v) = T (T (T (T (src v)))) := rfl
        rw [h, s1, s2, s3, s4]
      rw [e4]; simp only [src]; omega
    · rw [iter5_src]; simp only [src]; omega
  · rcases le_or_gt a (q + 6) with haq | haq
    · -- 6 ≤ a ≤ q+6: tower segment, a = 5+j with j ≤ q+1
      have ht := tower hw (a - 5) (by omega)
      have hg := tower_ge hw (a - 5) (by omega)
      have haa : a = 5 + (a - 5) := by omega
      rw [haa]
      simp only [src] at ht hg ⊢
      omega
    · -- a ≥ q+7: write a = (q+6)+i, 1 ≤ i ≤ L
      set i := a - (q + 6) with hi
      have hi1 : 1 ≤ i := by omega
      have hiL : i ≤ L := by omega
      have haa : a = i + (q + 6) := by omega
      have hiter : T^[a] (src v) = T^[i] (T^[q + 6] (src v)) := by
        rw [haa, Function.iterate_add_apply]
      rw [hiter]
      rcases lt_or_eq_of_le hiL with hiL' | hiL'
      · have hc := hcore i hiL'
        simp only [B, src] at hc ⊢
        omega
      · have hiEq : i = L := hiL'
        rw [hiEq, hbridge]
        rcases hm with rfl | rfl
        · simp only [Function.iterate_zero_apply, X, src]; omega
        · rw [iter3_X]; simp only [src]; omega

/-- The bridge at clock `q+L+6`: `T^[q+L+6](src v) = T^[m](X k)`. -/
lemma bridge_hit {k v q w L m : ℕ} (br : Bridge k v q w L m) :
    T^[q + L + 6] (src v) = T^[m] (X k) := by
  obtain ⟨_, _, _, _, hbridge⟩ := br
  rw [show q + L + 6 = L + (q + 6) by omega, Function.iterate_add_apply, hbridge]

/-- Split/reindex (n-f1e014023c §2): under a Bridge at `(k, v)`,
`OorAt v ↔ TailSafe k v q L m`.  Forward: apply `Live` at clock
`(q+L+6)+j ≤ size (src v)` and reindex by the bridge.  Reverse: clocks
`a ≤ q+L+6` are `PrefixSafe`; clocks `a > q+L+6` reindex to `TailSafe`. -/
lemma oor_iff_tailSafe {k v q w L m : ℕ} (br : Bridge k v q w L m) :
    OorAt v ↔ TailSafe k v q L m := by
  constructor
  · intro hLive j hj1 hj2
    have h := hLive ((q + L + 6) + j) (by omega)
    rw [show (q + L + 6) + j = j + (q + L + 6) by omega,
      Function.iterate_add_apply, bridge_hit br] at h
    exact h
  · intro hTail a ha
    rcases eq_zero_or_pos a with rfl | ha1
    · simp
    · rcases le_or_gt a (q + L + 6) with hale | hagt
      · exact le_of_lt (prefixSafe br a ha1 hale)
      · have hj1 : 1 ≤ a - (q + L + 6) := by omega
        have hj2 : a - (q + L + 6) ≤ Nat.size (src v) - (q + L + 6) := by omega
        have h := hTail (a - (q + L + 6)) hj1 hj2
        have haa : a = (a - (q + L + 6)) + (q + L + 6) := by omega
        rw [haa, Function.iterate_add_apply, bridge_hit br]
        exact h

/-- Membership decomposition (n-f1e014023c §3, part lean-a121d1ce7d10):
with the table only through hypotheses `hS` (membership = hit by some ray of
`rays`) and `hray0` (`ray0 ∈ rays`, and `Hit ray0 (B v) ↔ OorAt v` for
`v ≥ 1`), under a Bridge at `(k, v)`:

`S (B v) ↔ TailSafe k v q L m ∨ AltHit rays v`.

`AltHit` is value-based (`r ≠ ray0`), so a hit of `ray0` itself is exactly
the `OorAt v` case, converted to `TailSafe` by `oor_iff_tailSafe`. -/
theorem memS_iff {S : ℕ → Prop} {rays : List Ray}
    (hS : ∀ c, S c ↔ ∃ r ∈ rays, Hit r c)
    (hray0 : ray0 ∈ rays ∧ ∀ v, 1 ≤ v → (Hit ray0 (B v) ↔ OorAt v))
    {k v q w L m : ℕ} (hv1 : 1 ≤ v) (br : Bridge k v q w L m) :
    S (B v) ↔ TailSafe k v q L m ∨ AltHit rays v := by
  rw [hS]
  constructor
  · rintro ⟨r, hrmem, hrhit⟩
    by_cases hr : r = ray0
    · subst hr
      left
      exact (oor_iff_tailSafe br).mp ((hray0.2 v hv1).mp hrhit)
    · right
      exact ⟨r, hrmem, hr, hrhit⟩
  · rintro (h | ⟨r, hrmem, hr, hrhit⟩)
    · exact ⟨ray0, hray0.1, (hray0.2 v hv1).mpr ((oor_iff_tailSafe br).mpr h)⟩
    · exact ⟨r, hrmem, hrhit⟩

/-- Donor corollary (n-f1e014023c §4): if a donor `N ≥ src v` merges with the
endpoint, `T^[sigma]N = T^[m]X(k)`, and the donor orbit survives at `src v`'s
level on the whole shifted horizon
`sigma < a ≤ sigma + (size (src v) - (q+L+6))`, then `TailSafe k v q L m`.
Proof: reindex the survival at clock `a = j + sigma`. -/
theorem tailSafe_of_donor {k v q L m sigma N : ℕ}
    (hit : T^[sigma] N = T^[m] (X k))
    (_hle : src v ≤ N)
    (hsurv : ∀ a, sigma < a → a ≤ sigma + (Nat.size (src v) - (q + L + 6)) →
      src v ≤ T^[a] N) :
    TailSafe k v q L m := by
  intro j hj1 hj2
  have h := hsurv (j + sigma) (by omega) (by omega)
  rw [Function.iterate_add_apply, hit] at h
  exact h

/-- The B-oor donor orbit: `T^[2](4B(k)-1) = X(k)`, since
`4B(k)-1 = 39+576k`, `T(39+576k) = 59+864k`, `T(59+864k) = 89+1296k = X(k)`. -/
lemma donor_orbit (k : ℕ) : T^[2] (4 * B k - 1) = X k := by
  have hdon : 4 * B k - 1 = 39 + 576 * k := by simp only [B]; omega
  have s1 : T (39 + 576 * k) = 59 + 864 * k := by
    have hodd : Odd (39 + 576 * k) := ⟨19 + 288 * k, by omega⟩
    rw [T_odd hodd]; omega
  have s2 : T (59 + 864 * k) = 89 + 1296 * k := by
    have hodd : Odd (59 + 864 * k) := ⟨29 + 432 * k, by omega⟩
    rw [T_odd hodd]; omega
  have h2 : T^[2] (4 * B k - 1) = T (T (4 * B k - 1)) := rfl
  rw [h2, hdon, s1, s2]; simp only [X]

/-- `src v ≤ 4B(k)-1` when `v < k` (the donor side condition of `tailSafe_of_donor`
at the B-oor instance `N = 4B(k)-1`, `sigma = m+2`). -/
lemma src_le_donor {v k : ℕ} (hvk : v < k) : src v ≤ 4 * B k - 1 := by
  simp only [B, src]; omega

/-- B-oor instance of the donor corollary: donor `N = 4B(k)-1` at clock
`sigma = m+2`, where `T^[m+2]N = T^[m](T^[2]N) = T^[m](X k)` by `donor_orbit`,
with `src v ≤ N` (from `v < k`) and survival on the shifted horizon, gives
`TailSafe k v q L m`. -/
theorem tailSafe_of_B_donor {k v q L m : ℕ} (hvk : v < k)
    (hsurv : ∀ a, m + 2 < a → a ≤ m + 2 + (Nat.size (src v) - (q + L + 6)) →
      src v ≤ T^[a] (4 * B k - 1)) :
    TailSafe k v q L m := by
  apply tailSafe_of_donor (N := 4 * B k - 1) (sigma := m + 2)
  · rw [Function.iterate_add_apply, donor_orbit]
  · exact src_le_donor hvk
  · exact hsurv

end CollatzConjecture.GateBridgeMemS
