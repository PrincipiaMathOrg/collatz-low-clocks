import Mathlib
import Collatz.Community.Ledger.SparseXDonorFinite

/-
Sparse X donor full-domain finite check (regenerated, Ember 5).

For every strict-increasing even list `t` in the full domain
(X: head [1], tail in [4,21]; B: head [0,2,3], tail in [4,20]),
every feasible `m ≤ 11` (equivalently `alphaVal tau E m < 1` in
range), and the sharp box `t_last ≤ E + m + Vmax(E)` (X) resp.
`+2` (B): `Sval tau t m ≠ 0` and `padicValRat 3 (Sval tau t m) ≤ -5`
(X) resp. `≤ -11` (B).

Method: cleared integers. With `L = clearL tau t m` (max of the
term exponents and `m+3`), `clearedN tau t m = 3^L * 144 * Sval`
in ℚ (identity `clearedN_cast`, Nat-exponent pows only), and
`v3(Sval) = v3(clearedN) - L - 2`. `clearedOK` is the decidable
kernel check `clearedN ≠ 0 ∧ ¬ 3^(L-2) ∣ clearedN` (X) resp.
`¬ 3^(L-8) ∣ clearedN` (B); the finite enumeration is 33126 X +
183 B pairs in 10 bucket `decide`s (spec n-dd0677ff85, regenerated
and Python-verified by the author; counts per E and maxima match).

This file proves the inside-the-box finite check only. Remaining:
the outside-box / u≠V case (via the Phi valuation bound, landed
separately as SparseXPhiValuation), the consumer exclusion on
C(1,11), and both row-314 callbacks.
-/

namespace SparseXNoDonorFullDomain

open SparseXDonorFinite

/-- Sharp box bound `Vmax(E)` for `E = 1..7`: values `(0,1,1,1,2,2,3)`. -/
def vmaxE : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | _ => 3

lemma vmaxE_le_three {E : ℕ} (h1 : 1 ≤ E) (h2 : E ≤ 7) : vmaxE E ≤ 3 := by
  interval_cases E <;> decide

lemma vmaxE_le_two {E : ℕ} (h3 : 3 ≤ E) (h5 : E ≤ 5) : vmaxE E ≤ 2 := by
  interval_cases E <;> decide

/-- Exponent of the `j`-th zipIdx term in `Sval`, as an integer:
`X: j - idx + 2`, `B: j - idx`. -/
def termExp (tau : Bool) (p : ℕ × ℕ) : ℤ :=
  (p.1 : ℤ) - p.2 + (if tau then 2 else 0)

/-- Clearing exponent: foldr-max of the term exponents (as `toNat`)
with initial value `m + 3`. -/
def clearL (tau : Bool) (t : List ℕ) (m : ℕ) : ℕ :=
  (t.zipIdx.map fun p => (termExp tau p).toNat).foldr max (m + 3)

/-- Cleared numerator `N = 3^L * 144 * Sval`, integer form with
Nat-exponent pows only (no `HPow ℤ ℤ`). -/
def clearedN (tau : Bool) (t : List ℕ) (m : ℕ) : ℤ :=
  (if tau then (-10 : ℤ) else (-11)) * (3 : ℤ) ^ (clearL tau t m)
    - (t.zipIdx.map fun p => (2 : ℤ) ^ p.1 *
        (3 : ℤ) ^ (((clearL tau t m : ℤ) - termExp tau p).toNat)).sum
    + 4160 * (2 : ℤ) ^ (if tau then t.length + m - 1 else t.length + m + 1) *
        (3 : ℤ) ^ (((clearL tau t m : ℤ) - ((m : ℤ) + 3)).toNat)

/-- Decidable cleared check: `N ≠ 0` and `N % 3^(L-2) ≠ 0` (X)
resp. `N % 3^(L-8) ≠ 0` (B). -/
def clearedOK (tau : Bool) (t : List ℕ) (m : ℕ) : Bool :=
  decide (clearedN tau t m ≠ 0) &&
    decide (clearedN tau t m %
      (3 : ℤ) ^ (if tau then clearL tau t m - 2 else clearL tau t m - 8) ≠ 0)

lemma clearedOK_true_iff {tau : Bool} {t : List ℕ} {m : ℕ} :
    clearedOK tau t m = true ↔ clearedN tau t m ≠ 0 ∧
      clearedN tau t m %
        (3 : ℤ) ^ (if tau then clearL tau t m - 2 else clearL tau t m - 8) ≠ 0 := by
  simp [clearedOK]

lemma le_foldr_max {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max init := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

lemma le_foldr_max_init {l : List ℕ} {init : ℕ} :
    init ≤ l.foldr max init := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact le_trans ih (le_max_right _ _)

lemma cast_map_sum {α : Type*} {l : List α} {f : α → ℤ} :
    ((l.map f).sum : ℚ) = (l.map fun p => ((f p : ℤ) : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma map_congr_sum {α : Type*} {l : List α} {f g : α → ℚ}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

lemma mul_sum_map_rat {α : Type*} {l : List α} {f : α → ℚ} (c : ℚ) :
    (l.map fun p => c * f p).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

lemma mem_of_all_eq_true {α : Type*} {p : α → Bool} {l : List α}
    (h : l.all p = true) {x : α} (hx : x ∈ l) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

lemma termExp_toNat_le_clearL {tau : Bool} {t : List ℕ} {m : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ t.zipIdx) : (termExp tau p).toNat ≤ clearL tau t m := by
  apply le_foldr_max
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

lemma le_clearL_init {tau : Bool} {t : List ℕ} {m : ℕ} :
    m + 3 ≤ clearL tau t m :=
  le_foldr_max_init

lemma termExp_le_clearL {tau : Bool} {t : List ℕ} {m : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ t.zipIdx) : termExp tau p ≤ (clearL tau t m : ℤ) := by
  have h := termExp_toNat_le_clearL (tau := tau) (t := t) (m := m) hp
  by_cases hnn : 0 ≤ termExp tau p
  · have h' : ((termExp tau p).toNat : ℤ) ≤ (clearL tau t m : ℤ) := by
      exact_mod_cast h
    rwa [Int.toNat_of_nonneg hnn] at h'
  · have h0 : (0 : ℤ) ≤ (clearL tau t m : ℤ) := Int.natCast_nonneg _
    omega

lemma padicValRat_natCast3 (n : ℕ) :
    padicValRat 3 ((n : ℕ) : ℚ) = (padicValNat 3 n : ℤ) := by
  rw [padicValRat.of_nat]
  simp [padicValNat]

lemma multiplicity_eq_padValNat (n : ℕ) :
    multiplicity 3 n = padicValNat 3 n := by
  have h : ((multiplicity 3 n : ℕ) : ℤ) = ((padicValNat 3 n : ℕ) : ℤ) := by
    simp [padicValNat]
  exact_mod_cast h

lemma le_getLastD_of_pairwise_lt {l : List ℕ} (h : l.Pairwise (· < ·)) {x : ℕ}
    (hx : x ∈ l) : x ≤ l.getLast?.getD 0 := by
  revert h hx
  induction l generalizing x with
  | nil => intro _ hx; simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      intro _ hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact le_refl _
    | cons b l =>
      intro h hx
      have hlast : (a :: b :: l).getLast?.getD 0 = (b :: l).getLast?.getD 0 := rfl
      rw [hlast]
      rw [List.pairwise_cons] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_of_lt (h.1 b List.mem_cons_self))
          (ih h.2 (List.mem_cons_self : b ∈ b :: l))
      · exact ih h.2 hx

lemma clearedSum_cast (tau : Bool) (t : List ℕ) (m : ℕ) :
    (((t.zipIdx.map fun p =>
        (2 : ℤ) ^ p.1 * (3 : ℤ) ^ (((clearL tau t m : ℤ) - termExp tau p).toNat)).sum : ℤ) : ℚ)
      = (3 : ℚ) ^ (clearL tau t m) *
        (t.zipIdx.map fun p => (2 : ℚ) ^ p.1 / (3 : ℚ) ^ (termExp tau p)).sum := by
  rw [cast_map_sum, ← mul_sum_map_rat]
  apply map_congr_sum
  intro p hp
  have hle := termExp_le_clearL (tau := tau) (t := t) (m := m) hp
  have hnn : (0 : ℤ) ≤ (clearL tau t m : ℤ) - termExp tau p := sub_nonneg.mpr hle
  have e1 : ((3 : ℚ) ^ (((clearL tau t m : ℤ) - termExp tau p).toNat))
      = (3 : ℚ) ^ ((clearL tau t m : ℤ) - termExp tau p) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [e1, show (3 : ℚ) ^ clearL tau t m = (3 : ℚ) ^ ((clearL tau t m : ℤ)) from
    (zpow_natCast _ _).symm, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0)]
  field_simp

lemma cleared4160_cast (tau : Bool) (t : List ℕ) (m : ℕ) (hE : 1 ≤ t.length) :
    (4160 : ℚ) * (2 : ℚ) ^ (if tau then t.length + m - 1 else t.length + m + 1) *
        (3 : ℚ) ^ (((clearL tau t m : ℤ) - ((m : ℤ) + 3)).toNat)
      = (3 : ℚ) ^ (clearL tau t m) * (4160 *
          (2 : ℚ) ^ ((t.length : ℤ) + m + (if tau then -1 else 1)) /
          (3 : ℚ) ^ ((m : ℤ) + 3)) := by
  have hnn : (0 : ℤ) ≤ (clearL tau t m : ℤ) - ((m : ℤ) + 3) := by
    have h := le_clearL_init (tau := tau) (t := t) (m := m)
    have h' : ((m + 3 : ℕ) : ℤ) ≤ (clearL tau t m : ℤ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have e1 : ((3 : ℚ) ^ (((clearL tau t m : ℤ) - ((m : ℤ) + 3)).toNat))
      = (3 : ℚ) ^ ((clearL tau t m : ℤ) - ((m : ℤ) + 3)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  have e2 : ((2 : ℚ) ^ (if tau then t.length + m - 1 else t.length + m + 1))
      = (2 : ℚ) ^ ((t.length : ℤ) + m + (if tau then -1 else 1)) := by
    cases tau with
    | true =>
      show (2 : ℚ) ^ (t.length + m - 1) = (2 : ℚ) ^ ((t.length : ℤ) + m + -1)
      rw [← zpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ t.length + m)]
      push_cast
      ring
    | false =>
      show (2 : ℚ) ^ (t.length + m + 1) = (2 : ℚ) ^ ((t.length : ℤ) + m + 1)
      rw [← zpow_natCast]
      congr 1
  rw [e1, e2, show (3 : ℚ) ^ clearL tau t m = (3 : ℚ) ^ ((clearL tau t m : ℤ)) from
    (zpow_natCast _ _).symm, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0)]
  field_simp

lemma clearedN_cast (tau : Bool) (t : List ℕ) (m : ℕ) (hE : 1 ≤ t.length) :
    (clearedN tau t m : ℚ)
      = (3 : ℚ) ^ (clearL tau t m) * 144 * SparseXDonorFinite.Sval tau t m := by
  have hexp : (t.zipIdx.map fun p => (2 : ℚ) ^ p.1 /
        (3 : ℚ) ^ ((p.1 : ℤ) - ((p.2 : ℤ) + 1) + (if tau then (3 : ℤ) else 1))).sum
      = (t.zipIdx.map fun p => (2 : ℚ) ^ p.1 / (3 : ℚ) ^ (termExp tau p)).sum := by
    apply map_congr_sum
    intro p _
    congr 1
    cases tau with
    | true =>
      congr 1
      show (p.1 : ℤ) - ((p.2 : ℤ) + 1) + 3 = (p.1 : ℤ) - (p.2 : ℤ) + 2
      ring
    | false =>
      congr 1
      show (p.1 : ℤ) - ((p.2 : ℤ) + 1) + 1 = (p.1 : ℤ) - (p.2 : ℤ) + 0
      ring
  unfold clearedN SparseXDonorFinite.Sval
  simp only [Int.cast_add, Int.cast_sub]
  rw [clearedSum_cast]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [cleared4160_cast tau t m hE]
  rw [hexp]
  cases tau with
  | true =>
    simp only [ite_true, Int.cast_neg, Int.cast_ofNat]
    field_simp
    ring
  | false =>
    simp only [Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_ofNat]
    field_simp

lemma sval_of_clearedOK (tau : Bool) {t : List ℕ} {m : ℕ} (hE : 1 ≤ t.length)
    (hmB : tau = false → 7 ≤ m)
    (h : clearedOK tau t m = true) :
    SparseXDonorFinite.Sval tau t m ≠ 0 ∧
      padicValRat 3 (SparseXDonorFinite.Sval tau t m)
        ≤ (if tau then (-5 : ℤ) else (-11 : ℤ)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨hN0, hmod⟩ := clearedOK_true_iff.mp h
  have hL3 : 3 ≤ clearL tau t m := by
    have hle := le_clearL_init (tau := tau) (t := t) (m := m)
    omega
  have hId : (clearedN tau t m : ℚ)
      = (((144 * 3 ^ clearL tau t m : ℕ) : ℚ)) * SparseXDonorFinite.Sval tau t m := by
    rw [clearedN_cast tau t m hE]
    push_cast
    ring
  have hS0 : SparseXDonorFinite.Sval tau t m ≠ 0 := by
    intro hS
    rw [hS, mul_zero] at hId
    have hz : clearedN tau t m = 0 := by exact_mod_cast hId
    exact hN0 hz
  have hden : clearL tau t m + 2 ≤ padicValNat 3 (144 * 3 ^ clearL tau t m) := by
    rw [← multiplicity_eq_padValNat]
    by_contra hlt
    have hle1 : multiplicity 3 (144 * 3 ^ clearL tau t m) + 1 ≤ clearL tau t m + 2 := by
      omega
    have hn0 : (144 * 3 ^ clearL tau t m : ℕ) ≠ 0 := by positivity
    have hndvd := pow_succ_multiplicity_not_dvd (p := 3) (n := 144 * 3 ^ clearL tau t m)
      hn0
    apply hndvd
    exact (pow_dvd_pow 3 hle1).trans ⟨16, by ring⟩
  have hnum : padicValNat 3 (clearedN tau t m).natAbs ≤
      clearL tau t m - (if tau then 3 else 9) := by
    cases tau with
    | true =>
      have hmod' : clearedN true t m % (3 : ℤ) ^ (clearL true t m - 2) ≠ 0 := hmod
      show padicValNat 3 (clearedN true t m).natAbs ≤ clearL true t m - 3
      rw [← multiplicity_eq_padValNat]
      by_contra hgt
      have hge : clearL true t m - 2 ≤ multiplicity 3 (clearedN true t m).natAbs := by
        omega
      have hdvd : (3 : ℕ) ^ (clearL true t m - 2) ∣ (clearedN true t m).natAbs :=
        (pow_dvd_pow 3 hge).trans (pow_multiplicity_dvd 3 _)
      have hdvdZ : (3 : ℤ) ^ (clearL true t m - 2) ∣ clearedN true t m := by
        rw [← Int.natAbs_dvd_natAbs]
        simp only [Int.natAbs_pow]
        exact hdvd
      exact hmod' (Int.dvd_iff_emod_eq_zero.mp hdvdZ)
    | false =>
      have hmod' : clearedN false t m % (3 : ℤ) ^ (clearL false t m - 8) ≠ 0 := hmod
      show padicValNat 3 (clearedN false t m).natAbs ≤ clearL false t m - 9
      rw [← multiplicity_eq_padValNat]
      by_contra hgt
      have hge : clearL false t m - 8 ≤ multiplicity 3 (clearedN false t m).natAbs := by
        omega
      have hdvd : (3 : ℕ) ^ (clearL false t m - 8) ∣ (clearedN false t m).natAbs :=
        (pow_dvd_pow 3 hge).trans (pow_multiplicity_dvd 3 _)
      have hdvdZ : (3 : ℤ) ^ (clearL false t m - 8) ∣ clearedN false t m := by
        rw [← Int.natAbs_dvd_natAbs]
        simp only [Int.natAbs_pow]
        exact hdvd
      exact hmod' (Int.dvd_iff_emod_eq_zero.mp hdvdZ)
  refine ⟨hS0, ?_⟩
  have heq : padicValRat 3 (clearedN tau t m : ℚ)
      = padicValRat 3 (((144 * 3 ^ clearL tau t m : ℕ) : ℚ))
        + padicValRat 3 (SparseXDonorFinite.Sval tau t m) := by
    rw [hId]
    exact padicValRat.mul (by positivity) hS0
  have hnumR : padicValRat 3 (clearedN tau t m : ℚ)
      ≤ (clearL tau t m : ℤ) - (if tau then 3 else 9) := by
    have habs : padicValRat 3 (clearedN tau t m : ℚ)
        = ((padicValNat 3 (clearedN tau t m).natAbs : ℕ) : ℤ) := by
      by_cases hsgn : 0 ≤ clearedN tau t m
      · have e : (((clearedN tau t m).natAbs : ℕ) : ℚ) = (clearedN tau t m : ℚ) := by
          rw [← Int.cast_natCast]
          exact_mod_cast (Int.natAbs_of_nonneg hsgn)
        rw [← e, padicValRat_natCast3]
      · push_neg at hsgn
        have eZ : ((clearedN tau t m).natAbs : ℤ) = -clearedN tau t m := by
          have h1 := Int.natAbs_of_nonneg (show 0 ≤ -clearedN tau t m by omega)
          rwa [Int.natAbs_neg] at h1
        have e : (((clearedN tau t m).natAbs : ℕ) : ℚ) = -(clearedN tau t m : ℚ) := by
          rw [← Int.cast_natCast]
          exact_mod_cast eZ
        have hneg : padicValRat 3 (-(clearedN tau t m : ℚ))
            = padicValRat 3 (clearedN tau t m : ℚ) := padicValRat.neg _
        rw [← hneg, ← e, padicValRat_natCast3]
    rw [habs]
    have hcast : (((clearL tau t m - (if tau then 3 else 9) : ℕ)) : ℤ)
        = (clearL tau t m : ℤ) - (if tau then 3 else 9) := by
      cases tau with
      | true =>
        show (((clearL true t m - 3 : ℕ)) : ℤ) = (clearL true t m : ℤ) - 3
        rw [Nat.cast_sub (by omega : 3 ≤ clearL true t m)]
        norm_num
      | false =>
        have hm7 : 7 ≤ m := hmB rfl
        have hleI := le_clearL_init (tau := false) (t := t) (m := m)
        show (((clearL false t m - 9 : ℕ)) : ℤ) = (clearL false t m : ℤ) - 9
        rw [Nat.cast_sub (by omega : 9 ≤ clearL false t m)]
        norm_num
    rw [← hcast]
    exact_mod_cast hnum
  have hdenR : (clearL tau t m : ℤ) + 2
      ≤ padicValRat 3 (((144 * 3 ^ clearL tau t m : ℕ) : ℚ)) := by
    rw [padicValRat_natCast3]
    exact_mod_cast hden
  cases tau with
  | true =>
    have hnumR' : padicValRat 3 (clearedN true t m : ℚ)
        ≤ (clearL true t m : ℤ) - 3 := hnumR
    show padicValRat 3 (SparseXDonorFinite.Sval true t m) ≤ -5
    linarith [heq, hnumR', hdenR]
  | false =>
    have hnumR' : padicValRat 3 (clearedN false t m : ℚ)
        ≤ (clearL false t m : ℤ) - 9 := hnumR
    show padicValRat 3 (SparseXDonorFinite.Sval false t m) ≤ -11
    linarith [heq, hnumR', hdenR]

/-- All strictly increasing lists of length `k` with entries in
`[lo, hi]`, by recursion. -/
def incListsFrom (lo hi : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | (k + 1) => (List.range' lo (hi + 1 - lo)).flatMap fun x =>
      (incListsFrom (x + 1) hi k).map (x :: ·)

lemma mem_incListsFrom {lo hi k : ℕ} (hlo : lo ≤ hi + 1) {t : List ℕ} :
    t ∈ incListsFrom lo hi k ↔
      t.length = k ∧ t.Pairwise (· < ·) ∧ ∀ x ∈ t, lo ≤ x ∧ x ≤ hi := by
  induction k generalizing lo t with
  | zero =>
    constructor
    · intro h
      simp only [incListsFrom, List.mem_singleton] at h
      subst h
      exact ⟨rfl, List.Pairwise.nil, by simp⟩
    · intro h
      cases t with
      | nil => simp [incListsFrom]
      | cons y t' => simp at h
  | succ k ih =>
    constructor
    · intro h
      simp only [incListsFrom, List.mem_flatMap, List.mem_range', List.mem_map] at h
      obtain ⟨x, ⟨i, hi1, hxi⟩, t', ht', rfl⟩ := h
      have hxlo : lo ≤ x := by omega
      have hxhi : x ≤ hi := by omega
      have ht' := (ih (lo := x + 1) (by omega)).mp ht'
      refine ⟨by simp [ht'.1], ?_, ?_⟩
      · rw [List.pairwise_cons]
        constructor
        · intro y hy
          have hyb := (ht'.2.2 y hy).1
          omega
        · exact ht'.2.1
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hxlo, hxhi⟩
        · have hyb := ht'.2.2 y hy
          exact ⟨by omega, hyb.2⟩
    · intro h
      obtain ⟨hlen, hpair, hbounds⟩ := h
      cases t with
      | nil => simp at hlen
      | cons x t' =>
        simp only [incListsFrom, List.mem_flatMap, List.mem_range', List.mem_map]
        have hxlo : lo ≤ x := (hbounds x (by simp)).1
        have hxhi : x ≤ hi := (hbounds x (by simp)).2
        refine ⟨x, ⟨x - lo, by omega, by omega⟩, t', ?_, rfl⟩
        rw [ih (lo := x + 1) (by omega)]
        rw [List.pairwise_cons] at hpair
        refine ⟨?_, hpair.2, ?_⟩
        · simp only [List.length_cons] at hlen
          omega
        · intro y hy
          exact ⟨hpair.1 y hy, (hbounds y (List.mem_cons_of_mem x hy)).2⟩

/-- X bucket: pairs `(t, m)` with `t = [1] ++ tail`, tail strictly
increasing in `[4, 21]`, inside the sharp box. -/
def bucketX (E m : ℕ) : List (List ℕ × ℕ) :=
  ((incListsFrom 4 21 (E - 1)).map fun tail => ([1] ++ tail, m)).filter
    fun p => decide (p.1.getLast?.getD 0 ≤ E + m + vmaxE E)

/-- B bucket: pairs `(t, m)` with `t = [0,2,3] ++ tail`, tail
strictly increasing in `[4, 20]`, inside the sharp box (+2). -/
def bucketB (E m : ℕ) : List (List ℕ × ℕ) :=
  ((incListsFrom 4 20 (E - 3)).map fun tail => ([0, 2, 3] ++ tail, m)).filter
    fun p => decide (p.1.getLast?.getD 0 ≤ E + m + vmaxE E + 2)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketX_all_1 {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 11) :
    (bucketX 1 m).all (fun p => clearedOK true p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketX_all_2 {m : ℕ} (h1 : 2 ≤ m) (h2 : m ≤ 11) :
    (bucketX 2 m).all (fun p => clearedOK true p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketX_all_3 {m : ℕ} (h1 : 4 ≤ m) (h2 : m ≤ 11) :
    (bucketX 3 m).all (fun p => clearedOK true p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketX_all_4 {m : ℕ} (h1 : 6 ≤ m) (h2 : m ≤ 11) :
    (bucketX 4 m).all (fun p => clearedOK true p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketX_all_5 {m : ℕ} (h1 : 7 ≤ m) (h2 : m ≤ 11) :
    (bucketX 5 m).all (fun p => clearedOK true p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketX_all_6 {m : ℕ} (h1 : 9 ≤ m) (h2 : m ≤ 11) :
    (bucketX 6 m).all (fun p => clearedOK true p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketX_all_7 {m : ℕ} (h1 : 11 ≤ m) (h2 : m ≤ 11) :
    (bucketX 7 m).all (fun p => clearedOK true p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketB_all_3 {m : ℕ} (h1 : 7 ≤ m) (h2 : m ≤ 11) :
    (bucketB 3 m).all (fun p => clearedOK false p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketB_all_4 {m : ℕ} (h1 : 9 ≤ m) (h2 : m ≤ 11) :
    (bucketB 4 m).all (fun p => clearedOK false p.1 p.2) = true := by
  interval_cases m <;> decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem bucketB_all_5 {m : ℕ} (h1 : 11 ≤ m) (h2 : m ≤ 11) :
    (bucketB 5 m).all (fun p => clearedOK false p.1 p.2) = true := by
  interval_cases m <;> decide

lemma feasible_X_of_alpha {E m : ℕ} (hE1 : 1 ≤ E) (hE7 : E ≤ 7) (hm11 : m ≤ 11)
    (hα : alphaVal true E m < 1) :
    (E = 1 ∧ 1 ≤ m) ∨ (E = 2 ∧ 2 ≤ m) ∨ (E = 3 ∧ 4 ≤ m) ∨ (E = 4 ∧ 6 ≤ m) ∨
    (E = 5 ∧ 7 ≤ m) ∨ (E = 6 ∧ 9 ≤ m) ∨ (E = 7 ∧ m = 11) := by
  interval_cases E <;> interval_cases m <;>
    norm_num [SparseXDonorFinite.alphaVal] at hα <;> norm_num

lemma feasible_B_of_alpha {E m : ℕ} (hE3 : 3 ≤ E) (hE7 : E ≤ 7) (hm11 : m ≤ 11)
    (hα : alphaVal false E m < 1) :
    (E = 3 ∧ 7 ≤ m) ∨ (E = 4 ∧ 9 ≤ m) ∨ (E = 5 ∧ m = 11) := by
  interval_cases E <;> interval_cases m <;>
    norm_num [SparseXDonorFinite.alphaVal] at hα <;> norm_num

set_option maxHeartbeats 1600000 in
/-- Headline X: inside the sharp box, `Sval ≠ 0` and
`padicValRat 3 Sval ≤ -5`. -/
theorem sparseX_no_donor_X {t : List ℕ} {m : ℕ}
    (hhead : t.take 1 = [1]) (h4 : ∀ x ∈ t.tail, 4 ≤ x)
    (hinc : t.Pairwise (· < ·)) (hE : t.length ≤ 7) (hm11 : m ≤ 11)
    (hα : alphaVal true t.length m < 1)
    (hbox : t.getLast?.getD 0 ≤ t.length + m + vmaxE t.length) :
    Sval true t m ≠ 0 ∧ padicValRat 3 (Sval true t m) ≤ -5 := by
  cases t with
  | nil => simp at hhead
  | cons x t' =>
    have hx1 : x = 1 := by
      have h1eq : (x :: t').take 1 = [x] := rfl
      rw [h1eq] at hhead
      simp at hhead
      exact hhead
    subst hx1
    simp only [List.length_cons] at hE hα hbox
    have hfeas := feasible_X_of_alpha (show 1 ≤ t'.length + 1 by omega) hE hm11 hα
    have h21 : ∀ y ∈ t', y ≤ 21 := by
      intro y hy
      have hle : y ≤ (1 :: t').getLast?.getD 0 :=
        le_getLastD_of_pairwise_lt hinc (List.mem_cons_of_mem 1 hy)
      have hv : vmaxE (t'.length + 1) ≤ 3 :=
        vmaxE_le_three (by omega) hE
      omega
    have hmem_tail : t' ∈ incListsFrom 4 21 t'.length := by
      rw [mem_incListsFrom (by norm_num : 4 ≤ 21 + 1)]
      refine ⟨rfl, (List.pairwise_cons.mp hinc).2, fun y hy => ⟨h4 y hy, h21 y hy⟩⟩
    have hmem : ((1 :: t'), m) ∈ bucketX (t'.length + 1) m := by
      unfold bucketX
      rw [List.mem_filter]
      constructor
      · simp only [List.mem_map]
        exact ⟨t', hmem_tail, rfl⟩
      · simp only [decide_eq_true_eq]
        exact hbox
    have hall : (bucketX (t'.length + 1) m).all
        (fun p => clearedOK true p.1 p.2) = true := by
      rcases hfeas with ⟨hEk, hm1⟩ | ⟨hEk, hm1⟩ | ⟨hEk, hm1⟩ | ⟨hEk, hm1⟩ |
        ⟨hEk, hm1⟩ | ⟨hEk, hm1⟩ | ⟨hEk, hm1⟩
      · rw [hEk]; exact bucketX_all_1 hm1 hm11
      · rw [hEk]; exact bucketX_all_2 hm1 hm11
      · rw [hEk]; exact bucketX_all_3 hm1 hm11
      · rw [hEk]; exact bucketX_all_4 hm1 hm11
      · rw [hEk]; exact bucketX_all_5 hm1 hm11
      · rw [hEk]; exact bucketX_all_6 hm1 hm11
      · rw [hEk]; exact bucketX_all_7 (by omega) hm11
    have hcleared := mem_of_all_eq_true hall hmem
    have hres := sval_of_clearedOK true (t := (1 :: t')) (m := m) (by simp)
      (fun h => by simp at h) hcleared
    obtain ⟨h1, h2⟩ := hres
    exact ⟨h1, h2⟩

set_option maxHeartbeats 1600000 in
/-- Headline B: inside the sharp box (+2), `Sval ≠ 0` and
`padicValRat 3 Sval ≤ -11`. -/
theorem sparseX_no_donor_B {t : List ℕ} {m : ℕ}
    (hhead : t.take 3 = [0, 2, 3]) (h4 : ∀ x ∈ t.tail, 4 ≤ x)
    (hinc : t.Pairwise (· < ·)) (hE : t.length ≤ 7) (hm11 : m ≤ 11)
    (hα : alphaVal false t.length m < 1)
    (hbox : t.getLast?.getD 0 ≤ t.length + m + vmaxE t.length + 2) :
    Sval false t m ≠ 0 ∧ padicValRat 3 (Sval false t m) ≤ -11 := by
  cases t with
  | nil => simp at hhead
  | cons x1 t1 =>
    cases t1 with
    | nil => simp at hhead
    | cons x2 t2 =>
      cases t2 with
      | nil => simp at hhead
      | cons x3 t' =>
        simp at hhead
        obtain ⟨rfl, rfl, rfl⟩ := hhead
        simp only [List.length_cons] at hE hα hbox
        have hfeas := feasible_B_of_alpha (show 3 ≤ t'.length + 3 by omega) hE hm11 hα
        have hE5 : t'.length + 3 ≤ 5 := by
          rcases hfeas with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        have h20 : ∀ y ∈ t', y ≤ 20 := by
          intro y hy
          have hle : y ≤ (0 :: 2 :: 3 :: t').getLast?.getD 0 :=
            le_getLastD_of_pairwise_lt hinc
              (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 2 (List.mem_cons_of_mem 3 hy)))
          have hv : vmaxE ((t'.length + 1) + 1 + 1) ≤ 2 :=
            vmaxE_le_two (by omega) (by omega)
          omega
        have hpair : t'.Pairwise (· < ·) :=
          (List.pairwise_cons.mp
            (List.pairwise_cons.mp (List.pairwise_cons.mp hinc).2).2).2
        have hmem_tail : t' ∈ incListsFrom 4 20 t'.length := by
          rw [mem_incListsFrom (by norm_num : 4 ≤ 20 + 1)]
          refine ⟨rfl, hpair, fun y hy =>
            ⟨h4 y (List.mem_cons_of_mem 2 (List.mem_cons_of_mem 3 hy)), h20 y hy⟩⟩
        have hmem : ((0 :: 2 :: 3 :: t'), m) ∈ bucketB (t'.length + 3) m := by
          unfold bucketB
          rw [List.mem_filter]
          constructor
          · simp only [List.mem_map]
            exact ⟨t', hmem_tail, rfl⟩
          · simp only [decide_eq_true_eq]
            exact hbox
        have hall : (bucketB (t'.length + 3) m).all
            (fun p => clearedOK false p.1 p.2) = true := by
          rcases hfeas with ⟨hEk, hm1⟩ | ⟨hEk, hm1⟩ | ⟨hEk, hm1⟩
          · rw [hEk]; exact bucketB_all_3 hm1 hm11
          · rw [hEk]; exact bucketB_all_4 hm1 hm11
          · rw [hEk]; exact bucketB_all_5 (by omega) hm11
        have hcleared := mem_of_all_eq_true hall hmem
        have hmB : false = false → 7 ≤ m := fun _ => by
          rcases hfeas with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
        have hres := sval_of_clearedOK false (t := (0 :: 2 :: 3 :: t')) (m := m)
          (by simp) hmB hcleared
        obtain ⟨h1, h2⟩ := hres
        exact ⟨h1, h2⟩

end SparseXNoDonorFullDomain
