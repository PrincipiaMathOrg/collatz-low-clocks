import Collatz.Community.Ledger.OneFamilyRetainedSource

/-! # Row scan for the cofinal deletion of `k ≡ 91 (mod 13824)` (findings n-c8615e1591)

Part lean-29f4bd9180db. For `n = 4C - 1 = 52455 + 7962624 t` (the only source of `C = 13114 + 1990656 t` that is
live on some occurrence, request 0), no actual row retains `n` (`not_keep`): a kernel scan of the 12,188 rows of
`OneFamilyRetainedSource.rows` (split over the 52 landed pieces) shows that each row either never certifies `Keep`
(slope `3d ≤ 2s` and gap `3b + 1 < 2a`), or its terminal progression misses `52455 (mod 7962624)` modulo
`gcd(d, 7962624)`, or it is row 1, leaf `(4490, 2, 12)` (`x = 59 + 48 u`, `y = 39 + 32 u`), where `y = n` forces
`x = 78683 + 11943936 t`, which drops at shortcut step 13 (`8192 T^13 x = 6561 x + 12485`), so `x` is never live.
The affine replay lemmas are repeated here (namespace `OneFamilyRetainedSourceRowScan`) so that this module is
independent of the request scan. -/

namespace CollatzConjecture.OneFamilyRetainedSourceRowScan

open OneFamilyRetainedSource TriplingOneFamilySparseRequests

set_option maxRecDepth 100000

/-! ## Shortcut steps on arithmetic progressions -/

/-- One shortcut step on the progression `A + S u` with `S` even. -/
def affStep (A S : ℕ) : Option (ℕ × ℕ) :=
  if S % 2 = 0 then
    if A % 2 = 0 then some (A/2, S/2) else some ((3*A+1)/2, 3*(S/2))
  else none

theorem affStep_sound {A S A' S' : ℕ} (h : affStep A S = some (A', S')) (u : ℕ) :
    shortcutStep (A + S*u) = A' + S'*u := by
  have hS : S % 2 = 0 := by
    by_contra hS
    simp [affStep, hS] at h
  have e : S*u = 2*((S/2)*u) := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hS)]
  by_cases hA : A % 2 = 0
  · have h' : A/2 = A' ∧ S/2 = S' := by simpa [affStep, hS, hA] using h
    obtain ⟨rfl, rfl⟩ := h'
    rw [step_eq, e]
    generalize (S/2)*u = v
    rw [if_pos (by omega)]
    omega
  · have h' : (3*A+1)/2 = A' ∧ 3*(S/2) = S' := by simpa [affStep, hS, hA] using h
    obtain ⟨rfl, rfl⟩ := h'
    have e2 : 3*(S/2)*u = 3*((S/2)*u) := by ring
    rw [step_eq, e, e2]
    generalize (S/2)*u = v
    rw [if_neg (by omega)]
    omega

/-- `m` shortcut steps on `A + S u`, while the stride stays even. -/
def affIter : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, A, S => some (A, S)
  | m+1, A, S =>
    match affStep A S with
    | none => none
    | some p => affIter m p.1 p.2

theorem affIter_sound : ∀ (m A S : ℕ) (p : ℕ × ℕ), affIter m A S = some p →
    ∀ u, shortcutStep^[m] (A + S*u) = p.1 + p.2*u
  | 0, A, S, p, h, u => by
    simp only [affIter, Option.some.injEq] at h
    subst h
    rfl
  | m+1, A, S, p, h, u => by
    simp only [affIter] at h
    split at h
    · contradiction
    · rename_i q hq
      rw [Function.iterate_succ_apply, affStep_sound (A' := q.1) (S' := q.2) hq u]
      exact affIter_sound m q.1 q.2 p h u

/-- Uniform drop certificate at step `m`: `0 < A' < A`, `S' ≤ S`, and `m` is within the bit length of `A`. -/
def dropAt (A S m : ℕ) : Bool :=
  match affIter m A S with
  | none => false
  | some p => decide (0 < m ∧ 0 < p.1 ∧ p.1 < A ∧ p.2 ≤ S ∧ 2^(m-1) ≤ A)

def dropAny (A S : ℕ) : Bool := (List.range 65).any (fun m => dropAt A S m)

theorem drops_of_iter (n : ℕ) : ∀ j f x, j ≤ f → 0 < shortcutStep^[j] x →
    shortcutStep^[j] x < n → TriplingOneFamilySparseRequests.drops n f x = true
  | 0, f, x, _, p, l => by
    simp only [Function.iterate_zero, id] at p l
    cases f with
    | zero => simp [TriplingOneFamilySparseRequests.drops, p, l]
    | succ f => simp [TriplingOneFamilySparseRequests.drops, p, l]
  | j+1, 0, x, h, _, _ => absurd h (by omega)
  | j+1, f+1, x, h, p, l => by
    rw [Function.iterate_succ_apply] at p l
    simp only [TriplingOneFamilySparseRequests.drops, Bool.or_eq_true]
    exact Or.inr (drops_of_iter n j f (shortcutStep x) (by omega) p l)

theorem not_live_of_dropAt {A S m : ℕ} (h : dropAt A S m = true) (u : ℕ) : ¬ live (A + S*u) := by
  unfold dropAt at h
  split at h
  · contradiction
  · rename_i p hp
    simp only [decide_eq_true_eq] at h
    obtain ⟨m0, p0, pA, pS, pm⟩ := h
    have it := affIter_sound m A S p hp u
    have sizeA : m ≤ Nat.size A := by
      have := Nat.lt_size.mpr pm
      omega
    have size : m ≤ Nat.size (A + S*u) := sizeA.trans (Nat.size_le_size (Nat.le_add_right _ _))
    have le : p.2 * u ≤ S * u := Nat.mul_le_mul_right u pS
    have d := drops_of_iter (A + S*u) m (Nat.size (A + S*u)) (A + S*u) size (by rw [it]; omega)
      (by rw [it]; omega)
    unfold live
    rw [d]
    simp

theorem not_live_of_dropAny {A S : ℕ} (h : dropAny A S = true) (u : ℕ) : ¬ live (A + S*u) := by
  obtain ⟨m, _, hm⟩ := List.any_eq_true.mp h
  exact not_live_of_dropAt hm u

/-- Euclid's algorithm with fuel (kernel-friendly). Soundness of the scans below never uses that this is the
gcd: every divisibility they rely on is checked separately. -/
def gcdF : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f+1, a, b => if b = 0 then a else gcdF f b (a % b)


def N0 : ℕ := 52455
def NS : ℕ := 7962624

/-- Shifted row 1 of `descent.tsv` (`2 12 I`): start `59 + 48 u`, terminal `39 + 32 u`. -/
def row1 : Leaf := (4490, 2, 12)

theorem term_row1 : term row1 = some (39, 32) := by decide +kernel

/-- The per-row test (see the module doc). -/
def rowOK (e : Leaf) : Bool :=
  match term e with
  | none => true
  | some p =>
    decide (3 * p.2 ≤ 2 * stride e ∧ 3 * p.1 + 1 < 2 * start e) ||
    decide (p.1 % gcdF 100 p.2 NS ≠ N0 % gcdF 100 p.2 NS ∧ p.2 % gcdF 100 p.2 NS = 0 ∧
      NS % gcdF 100 p.2 NS = 0) ||
    decide (e = row1)

theorem piece_ok_00 : (leavesOf (1+4*49064) 0 4).all rowOK = true := by decide +kernel
theorem piece_ok_01 : (leavesOf (1+4*49005) 2 12).all rowOK = true := by decide +kernel
theorem piece_ok_02 : (leavesOf (1+4*8142) 6 384).all rowOK = true := by decide +kernel
theorem piece_ok_03 : (leavesOf (1+4*8162) 198 384).all rowOK = true := by decide +kernel
theorem piece_ok_04 : (leavesOf (1+4*16345) 102 192).all rowOK = true := by decide +kernel
theorem piece_ok_05 : (leavesOf (1+4*24415) 54 96).all rowOK = true := by decide +kernel
theorem piece_ok_06 : (leavesOf (1+4*32501) 30 192).all rowOK = true := by decide +kernel
theorem piece_ok_07 : (leavesOf (1+4*32596) 126 192).all rowOK = true := by decide +kernel
theorem piece_ok_08 : (leavesOf (1+4*32638) 78 96).all rowOK = true := by decide +kernel
theorem piece_ok_09 : (leavesOf (1+4*33903) 18 24).all rowOK = true := by decide +kernel
theorem piece_ok_10 : (leavesOf (1+4*48966) 10 24).all rowOK = true := by decide +kernel
theorem piece_ok_11 : (leavesOf (1+4*48907) 22 72).all rowOK = true := by decide +kernel
theorem piece_ok_12 : (leavesOf (1+4*48865) 46 144).all rowOK = true := by decide +kernel
theorem piece_ok_13 : (leavesOf (1+4*48885) 118 144).all rowOK = true := by decide +kernel
theorem piece_ok_14 : (leavesOf (1+4*48947) 70 72).all rowOK = true := by decide +kernel
theorem piece_ok_15 : (leavesOf (1+4*59868) 1 144).all rowOK = true := by decide +kernel
theorem piece_ok_16 : (leavesOf (1+4*59888) 73 144).all rowOK = true := by decide +kernel
theorem piece_ok_17 : (leavesOf (1+4*65350) 25 72).all rowOK = true := by decide +kernel
theorem piece_ok_18 : (leavesOf (1+4*65288) 49 144).all rowOK = true := by decide +kernel
theorem piece_ok_19 : (leavesOf (1+4*65308) 121 144).all rowOK = true := by decide +kernel
theorem piece_ok_20 : (leavesOf (1+4*65409) 13 24).all rowOK = true := by decide +kernel
theorem piece_ok_21 : (leavesOf (1+4*81780) 5 12).all rowOK = true := by decide +kernel
theorem piece_ok_22 : (leavesOf (1+4*73509) 9 144).all rowOK = true := by decide +kernel
theorem piece_ok_23 : (leavesOf (1+4*73526) 57 144).all rowOK = true := by decide +kernel
theorem piece_ok_24 : (leavesOf (1+4*73546) 105 144).all rowOK = true := by decide +kernel
theorem piece_ok_25 : (leavesOf (1+4*73692) 33 48).all rowOK = true := by decide +kernel
theorem piece_ok_26 : (leavesOf (1+4*81741) 21 24).all rowOK = true := by decide +kernel
theorem piece_ok_27 : (leavesOf (1+4*89994) 3 48).all rowOK = true := by decide +kernel
theorem piece_ok_28 : (leavesOf (1+4*89848) 27 192).all rowOK = true := by decide +kernel
theorem piece_ok_29 : (leavesOf (1+4*89806) 123 384).all rowOK = true := by decide +kernel
theorem piece_ok_30 : (leavesOf (1+4*89826) 315 384).all rowOK = true := by decide +kernel
theorem piece_ok_31 : (leavesOf (1+4*89972) 75 96).all rowOK = true := by decide +kernel
theorem piece_ok_32 : (leavesOf (1+4*110621) 15 192).all rowOK = true := by decide +kernel
theorem piece_ok_33 : (leavesOf (1+4*90069) 111 384).all rowOK = true := by decide +kernel
theorem piece_ok_34 : (leavesOf (1+4*90089) 303 384).all rowOK = true := by decide +kernel
theorem piece_ok_35 : (leavesOf (1+4*114614) 63 192).all rowOK = true := by decide +kernel
theorem piece_ok_36 : (leavesOf (1+4*114634) 159 192).all rowOK = true := by decide +kernel
theorem piece_ok_37 : (leavesOf (1+4*136795) 39 384).all rowOK = true := by decide +kernel
theorem piece_ok_38 : (leavesOf (1+4*136815) 231 384).all rowOK = true := by decide +kernel
theorem piece_ok_39 : (leavesOf (1+4*138163) 135 192).all rowOK = true := by decide +kernel
theorem piece_ok_40 : (leavesOf (1+4*138205) 87 96).all rowOK = true := by decide +kernel
theorem piece_ok_41 : (leavesOf (1+4*163487) 7 72).all rowOK = true := by decide +kernel
theorem piece_ok_42 : (leavesOf (1+4*139050) 31 288).all rowOK = true := by decide +kernel
theorem piece_ok_43 : (leavesOf (1+4*139070) 175 288).all rowOK = true := by decide +kernel
theorem piece_ok_44 : (leavesOf (1+4*139238) 103 144).all rowOK = true := by decide +kernel
theorem piece_ok_45 : (leavesOf (1+4*163445) 55 144).all rowOK = true := by decide +kernel
theorem piece_ok_46 : (leavesOf (1+4*163403) 127 288).all rowOK = true := by decide +kernel
theorem piece_ok_47 : (leavesOf (1+4*163423) 271 288).all rowOK = true := by decide +kernel
theorem piece_ok_48 : (leavesOf (1+4*178667) 19 72).all rowOK = true := by decide +kernel
theorem piece_ok_49 : (leavesOf (1+4*178687) 43 72).all rowOK = true := by decide +kernel
theorem piece_ok_50 : (leavesOf (1+4*178704) 67 72).all rowOK = true := by decide +kernel
theorem piece_ok_51 : (leavesOf (1+4*16365) 11 12).all rowOK = true := by decide +kernel

/-- **All 12,188 actual rows pass the scan** (split over the 52 landed pieces; `pieceRows_eq`). -/
theorem rows_ok : rows.all rowOK = true := by
  rw [← pieceRows_eq]
  unfold pieceRows
  rw [List.all_flatMap]
  change ((leavesOf (1+4*49064) 0 4).all rowOK && ((leavesOf (1+4*49005) 2 12).all rowOK && ((leavesOf (1+4*8142) 6 384).all rowOK && ((leavesOf (1+4*8162) 198 384).all rowOK && ((leavesOf (1+4*16345) 102 192).all rowOK && ((leavesOf (1+4*24415) 54 96).all rowOK && ((leavesOf (1+4*32501) 30 192).all rowOK && ((leavesOf (1+4*32596) 126 192).all rowOK && ((leavesOf (1+4*32638) 78 96).all rowOK && ((leavesOf (1+4*33903) 18 24).all rowOK && ((leavesOf (1+4*48966) 10 24).all rowOK && ((leavesOf (1+4*48907) 22 72).all rowOK && ((leavesOf (1+4*48865) 46 144).all rowOK && ((leavesOf (1+4*48885) 118 144).all rowOK && ((leavesOf (1+4*48947) 70 72).all rowOK && ((leavesOf (1+4*59868) 1 144).all rowOK && ((leavesOf (1+4*59888) 73 144).all rowOK && ((leavesOf (1+4*65350) 25 72).all rowOK && ((leavesOf (1+4*65288) 49 144).all rowOK && ((leavesOf (1+4*65308) 121 144).all rowOK && ((leavesOf (1+4*65409) 13 24).all rowOK && ((leavesOf (1+4*81780) 5 12).all rowOK && ((leavesOf (1+4*73509) 9 144).all rowOK && ((leavesOf (1+4*73526) 57 144).all rowOK && ((leavesOf (1+4*73546) 105 144).all rowOK && ((leavesOf (1+4*73692) 33 48).all rowOK && ((leavesOf (1+4*81741) 21 24).all rowOK && ((leavesOf (1+4*89994) 3 48).all rowOK && ((leavesOf (1+4*89848) 27 192).all rowOK && ((leavesOf (1+4*89806) 123 384).all rowOK && ((leavesOf (1+4*89826) 315 384).all rowOK && ((leavesOf (1+4*89972) 75 96).all rowOK && ((leavesOf (1+4*110621) 15 192).all rowOK && ((leavesOf (1+4*90069) 111 384).all rowOK && ((leavesOf (1+4*90089) 303 384).all rowOK && ((leavesOf (1+4*114614) 63 192).all rowOK && ((leavesOf (1+4*114634) 159 192).all rowOK && ((leavesOf (1+4*136795) 39 384).all rowOK && ((leavesOf (1+4*136815) 231 384).all rowOK && ((leavesOf (1+4*138163) 135 192).all rowOK && ((leavesOf (1+4*138205) 87 96).all rowOK && ((leavesOf (1+4*163487) 7 72).all rowOK && ((leavesOf (1+4*139050) 31 288).all rowOK && ((leavesOf (1+4*139070) 175 288).all rowOK && ((leavesOf (1+4*139238) 103 144).all rowOK && ((leavesOf (1+4*163445) 55 144).all rowOK && ((leavesOf (1+4*163403) 127 288).all rowOK && ((leavesOf (1+4*163423) 271 288).all rowOK && ((leavesOf (1+4*178667) 19 72).all rowOK && ((leavesOf (1+4*178687) 43 72).all rowOK && ((leavesOf (1+4*178704) 67 72).all rowOK && ((leavesOf (1+4*16365) 11 12).all rowOK && true)))))))))))))))))))))))))))))))))))))))))))))))))))) = true
  rw [piece_ok_00, piece_ok_01, piece_ok_02, piece_ok_03, piece_ok_04, piece_ok_05, piece_ok_06, piece_ok_07, piece_ok_08, piece_ok_09, piece_ok_10, piece_ok_11, piece_ok_12, piece_ok_13, piece_ok_14, piece_ok_15, piece_ok_16, piece_ok_17, piece_ok_18, piece_ok_19, piece_ok_20, piece_ok_21, piece_ok_22, piece_ok_23, piece_ok_24, piece_ok_25, piece_ok_26, piece_ok_27, piece_ok_28, piece_ok_29, piece_ok_30, piece_ok_31, piece_ok_32, piece_ok_33, piece_ok_34, piece_ok_35, piece_ok_36, piece_ok_37, piece_ok_38, piece_ok_39, piece_ok_40, piece_ok_41, piece_ok_42, piece_ok_43, piece_ok_44, piece_ok_45, piece_ok_46, piece_ok_47, piece_ok_48, piece_ok_49, piece_ok_50, piece_ok_51]
  rfl

/-- The dangerous row 1 never has a live start over `n = 52455 + 7962624 t`: its start is
`78683 + 11943936 t`, which drops at shortcut step 13. -/
theorem row1_drop : dropAt 78683 11943936 13 = true := by decide +kernel

theorem rowOK_sound {e : Leaf} (he : rowOK e = true) {b d : ℕ} (ht : term e = some (b, d))
    {s t : ℕ} (hy : b + d * s = N0 + NS * t) (lv : live (start e + stride e * s))
    (le : 2 * (start e + stride e * s) ≤ 3 * (N0 + NS * t) + 1) : False := by
  unfold rowOK at he
  rw [ht] at he
  simp only [Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with (⟨s1, s2⟩ | ⟨ne, d1, d2⟩) | eq1
  · have m := Nat.mul_le_mul_right s s1
    rw [← hy] at le
    nlinarith
  · generalize hg : gcdF 100 d NS = g at ne d1 d2
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero d1
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero d2
    have h1 : (b + d * s) % g = b % g := by
      rw [ha, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    have h2 : (N0 + NS * t) % g = N0 % g := by
      rw [hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hy] at h1
    exact ne (h1.symm.trans h2)
  · subst eq1
    rw [term_row1] at ht
    obtain ⟨hb, hd⟩ := Prod.mk.inj (Option.some.inj ht)
    subst hb
    subst hd
    have hs : s = 1638 + 248832 * t := by
      unfold N0 NS at hy
      omega
    subst hs
    have x : start row1 + stride row1 * (1638 + 248832 * t) = 78683 + 11943936 * t := by
      show 4*(2+12)+3 + 4*12*(1638 + 248832 * t) = 78683 + 11943936 * t
      ring
    rw [x] at lv
    exact not_live_of_dropAt row1_drop t lv

/-- **`n = 4C - 1` is never retained** on the progression. -/
theorem not_keep (t : ℕ) : ¬ Keep (N0 + NS * t) := by
  rintro (h | h | ⟨e, he, b, d, ht, s, hy, lv, le⟩)
  · unfold N0 NS at h
    omega
  · unfold N0 NS at h
    omega
  · exact rowOK_sound (List.all_eq_true.mp rows_ok e he) ht hy lv le

#print axioms rows_ok
#print axioms not_keep

end CollatzConjecture.OneFamilyRetainedSourceRowScan
