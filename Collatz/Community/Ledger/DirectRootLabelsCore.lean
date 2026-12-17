-- Direct roots 29/40: exact DirectImages contacts with the root endpoint labels
-- (part lean-22a5e203e42d, from n-4d62f6f1e9 / think-fcf73c07ab92).  Exact
-- reverse enumeration over RayComponentCore.norm, as in V217UpperSmallHelpers.
-- New mathematics: computation (findings note of this part).  No callback discharged.
import Mathlib
import Collatz.Community.Ledger.V217UpperSmallHelpers
import Collatz.Community.Ledger.Row314RepriceLower

namespace CollatzConjecture.DirectRootLabels
open RayComponentCore (Label advance norm)
open V217UpperSmallHelpers (step level mem_level)

/-- The 44 rays of `Row314RepriceLower.DirectImages`, by constructor index. -/
def rays : List (ℕ × ℕ) :=
  [(169400530, 143327232),
   (217176274, 143327232),
   (301156498, 254803968),
   (386091154, 254803968),
   (5086988434, 4831838208),
   (5144340754, 2579890176),
   (23149533394, 11609505792),
   (41154726034, 20639121408),
   (94931992018, 77309411328),
   (136744552594, 77309411328),
   (154156157074, 77309411328),
   (161728380370, 154618822656),
   (173067324562, 97844723712),
   (200822465746, 173946175488),
   (280554874066, 173946175488),
   (357017716882, 309237645312),
   (498764220562, 309237645312),
   (1112012375698, 660451885056),
   (1387729143442, 1174136684544),
   (1451960903314, 1391569403904),
   (1471344879250, 1391569403904),
   (1625963701906, 1391569403904),
   (1761198548626, 1391569403904),
   (1779108038290, 1174136684544),
   (1779342873490, 1391569403904),
   (2089820169874, 1391569403904),
   (2225055016594, 1391569403904),
   (2379673839250, 1391569403904),
   (2399057815186, 1391569403904),
   (5004055690642, 2972033482752),
   (6005282197906, 4696546738176),
   (6244781145490, 5283615080448),
   (6728384849554, 4174708211712),
   (7346860140178, 4174708211712),
   (7482094986898, 4174708211712),
   (8005986172306, 5283615080448),
   (8100570277522, 4174708211712),
   (8896099005586, 5283615080448),
   (11101833147538, 9393093476352),
   (14232864306322, 9393093476352),
   (27023769890578, 21134460321792),
   (189640977565330, 95105071448064),
   (853384399043986, 427972821516288),
   (1517127820522642, 760840571584512)]

def ray (i : ℕ) : ℕ × ℕ := rays.getD i (0, 1)

/-- Every DirectImages value lies on one of the listed rays. -/
theorem direct_on_ray {b : ℕ} (h : Row314RepriceLower.DirectImages b) :
    ∃ i, i < 44 ∧ ∃ t, b = (ray i).1 + (ray i).2 * t := by
  cases h with
  | ray0 t => exact ⟨0, by decide, t, rfl⟩
  | ray1 t => exact ⟨1, by decide, t, rfl⟩
  | ray2 t => exact ⟨2, by decide, t, rfl⟩
  | ray3 t => exact ⟨3, by decide, t, rfl⟩
  | ray4 t => exact ⟨4, by decide, t, rfl⟩
  | ray5 t => exact ⟨5, by decide, t, rfl⟩
  | ray6 t => exact ⟨6, by decide, t, rfl⟩
  | ray7 t => exact ⟨7, by decide, t, rfl⟩
  | ray8 t => exact ⟨8, by decide, t, rfl⟩
  | ray9 t => exact ⟨9, by decide, t, rfl⟩
  | ray10 t => exact ⟨10, by decide, t, rfl⟩
  | ray11 t => exact ⟨11, by decide, t, rfl⟩
  | ray12 t => exact ⟨12, by decide, t, rfl⟩
  | ray13 t => exact ⟨13, by decide, t, rfl⟩
  | ray14 t => exact ⟨14, by decide, t, rfl⟩
  | ray15 t => exact ⟨15, by decide, t, rfl⟩
  | ray16 t => exact ⟨16, by decide, t, rfl⟩
  | ray17 t => exact ⟨17, by decide, t, rfl⟩
  | ray18 t => exact ⟨18, by decide, t, rfl⟩
  | ray19 t => exact ⟨19, by decide, t, rfl⟩
  | ray20 t => exact ⟨20, by decide, t, rfl⟩
  | ray21 t => exact ⟨21, by decide, t, rfl⟩
  | ray22 t => exact ⟨22, by decide, t, rfl⟩
  | ray23 t => exact ⟨23, by decide, t, rfl⟩
  | ray24 t => exact ⟨24, by decide, t, rfl⟩
  | ray25 t => exact ⟨25, by decide, t, rfl⟩
  | ray26 t => exact ⟨26, by decide, t, rfl⟩
  | ray27 t => exact ⟨27, by decide, t, rfl⟩
  | ray28 t => exact ⟨28, by decide, t, rfl⟩
  | ray29 t => exact ⟨29, by decide, t, rfl⟩
  | ray30 t => exact ⟨30, by decide, t, rfl⟩
  | ray31 t => exact ⟨31, by decide, t, rfl⟩
  | ray32 t => exact ⟨32, by decide, t, rfl⟩
  | ray33 t => exact ⟨33, by decide, t, rfl⟩
  | ray34 t => exact ⟨34, by decide, t, rfl⟩
  | ray35 t => exact ⟨35, by decide, t, rfl⟩
  | ray36 t => exact ⟨36, by decide, t, rfl⟩
  | ray37 t => exact ⟨37, by decide, t, rfl⟩
  | ray38 t => exact ⟨38, by decide, t, rfl⟩
  | ray39 t => exact ⟨39, by decide, t, rfl⟩
  | ray40 t => exact ⟨40, by decide, t, rfl⟩
  | ray41 t => exact ⟨41, by decide, t, rfl⟩
  | ray42 t => exact ⟨42, by decide, t, rfl⟩
  | ray43 t => exact ⟨43, by decide, t, rfl⟩

theorem ray_pos_all : (List.range 44).all (fun i => decide (0 < (ray i).2)) = true := by
  decide +kernel

theorem ray_pos {i : ℕ} (hi : i < 44) : 0 < (ray i).2 :=
  of_decide_eq_true (List.all_eq_true.mp ray_pos_all i (List.mem_range.mpr hi))

/-- All sub-progressions `(ray i)(u + m w)` of listed rays equal to the form `(a, s)`. -/
def hits (a s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 44).filterMap fun i =>
    if (ray i).1 ≤ a ∧ (a - (ray i).1) % (ray i).2 = 0 ∧ s % (ray i).2 = 0 then
      some (i, (a - (ray i).1) / (ray i).2, s / (ray i).2)
    else none

theorem mem_hits {i u m a s : ℕ} (hi : i < 44) (ha : a = (ray i).1 + (ray i).2 * u)
    (hs : s = (ray i).2 * m) : (i, u, m) ∈ hits a s := by
  have hpos : 0 < (ray i).2 := ray_pos hi
  have h1 : (ray i).1 ≤ a := by rw [ha]; exact Nat.le_add_right _ _
  have h2 : a - (ray i).1 = (ray i).2 * u := by rw [ha]; omega
  have h3 : (a - (ray i).1) % (ray i).2 = 0 := by rw [h2]; exact Nat.mul_mod_right _ _
  have h4 : s % (ray i).2 = 0 := by rw [hs]; exact Nat.mul_mod_right _ _
  unfold hits
  rw [List.mem_filterMap]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [if_pos ⟨h1, h3, h4⟩, h2, hs, Nat.mul_div_cancel_left u hpos, Nat.mul_div_cancel_left m hpos]

/-- Lower-arm test at reverse state `st` (depth `n`). -/
def okLo (S : ℕ) (allowed : List (ℕ × ℕ × ℕ)) (n : ℕ) (st : ℕ × ℕ) : Bool :=
  if 2 ^ n * 3 ^ st.2 ≤ S ∧ 0 < st.1 then
    (hits st.1 (2 ^ n * 3 ^ st.2)).all (fun h => decide (h ∈ allowed))
  else true

/-- Upper-arm (`9f - 1`) test at reverse state `st` (depth `n`). -/
def okHi (S : ℕ) (allowed : List (ℕ × ℕ × ℕ)) (n : ℕ) (st : ℕ × ℕ) : Bool :=
  if 2 ≤ st.2 ∧ st.1 % 9 = 8 ∧ 2 ^ n * 3 ^ (st.2 - 2) ≤ S then
    (hits ((st.1 + 1) / 9) (2 ^ n * 3 ^ (st.2 - 2))).all (fun h => decide (h ∈ allowed))
  else true

def okAt (S : ℕ) (allowed : List (ℕ × ℕ × ℕ)) (n : ℕ) (st : ℕ × ℕ) : Bool :=
  okLo S allowed n st && okHi S allowed n st

def scan (S L : ℕ) (allowed : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => true
  | f + 1, n, lv => lv.all (okAt S allowed n) && scan S L allowed f (n + 1) (lv.flatMap (step L n))

theorem scan_spec (S L : ℕ) (allowed : List (ℕ × ℕ × ℕ)) (x k : ℕ) : ∀ (f n : ℕ),
    scan S L allowed f n (level L x k n) = true →
    ∀ m, m < f → ∀ s ∈ level L x k (n + m), okAt S allowed (n + m) s = true
  | 0, n, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | f + 1, n, h, m, hm => by
    have h' : ((level L x k n).all (okAt S allowed n) &&
        scan S L allowed f (n + 1) ((level L x k n).flatMap (step L n))) = true := h
    rw [Bool.and_eq_true] at h'
    rcases m with _ | m
    · intro s hs
      exact List.all_eq_true.mp h'.1 s hs
    · intro s hs
      have := scan_spec S L allowed x k f (n + 1) h'.2 m (by omega)
      rw [show n + 1 + m = n + (m + 1) by omega] at this
      exact this s hs

theorem small {S L e j : ℕ} (hSL : S < 2 ^ L) (hs : 2 ^ e * 3 ^ j ≤ S) : e + j < L := by
  have h1 : 2 ^ (e + j) ≤ 2 ^ e * 3 ^ j := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) j)
  by_contra hc
  have h2 : 2 ^ L ≤ 2 ^ (e + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (lt_irrefl S) (lt_of_lt_of_le hSL (h2.trans (h1.trans hs)))

/-- Generic contact theorem: if the scan from label `(x, 3^k)` passes, every listed-ray
    sub-progression with slope `2^e 3^j ≤ S` whose lower or upper arm normalizes to
    `(x, 3^k)` is in `allowed`. -/
theorem contact {S L x k : ℕ} {allowed : List (ℕ × ℕ × ℕ)}
    (hc : scan S (L + 1) allowed L 0 (level (L + 1) x k 0) = true) (hSL : S < 2 ^ L)
    (i u m e j : ℕ) (hi : i < 44) (hs : (ray i).2 * m = 2 ^ e * 3 ^ j) (hS : 2 ^ e * 3 ^ j ≤ S)
    (hn : norm ((ray i).1 + (ray i).2 * u, 2 ^ e * 3 ^ j) e = (x, 3 ^ k) ∨
      norm (9 * ((ray i).1 + (ray i).2 * u) - 1, 9 * (2 ^ e * 3 ^ j)) e = (x, 3 ^ k)) :
    (i, u, m) ∈ allowed := by
  have hej := small hSL hS
  have hpos : 0 < (ray i).1 + (ray i).2 * u := by
    have hr : (List.range 44).all (fun i => decide (0 < (ray i).1)) = true := by
      decide +kernel
    exact Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp hr i (List.mem_range.mpr hi)))
      (Nat.le_add_right _ _)
  rcases hn with hn | hn
  · have mem := mem_level (L + 1) x k e _ j (by omega) hn
    have hok := scan_spec S (L + 1) allowed x k L 0 hc e (by omega)
    rw [Nat.zero_add] at hok
    have h := hok _ mem
    have hlo : okLo S allowed e ((ray i).1 + (ray i).2 * u, j) = true := by
      unfold okAt at h; rw [Bool.and_eq_true] at h; exact h.1
    unfold okLo at hlo
    dsimp only at hlo
    rw [if_pos ⟨hS, hpos⟩] at hlo
    exact of_decide_eq_true (List.all_eq_true.mp hlo _ (mem_hits hi rfl hs.symm))
  · rw [show 9 * (2 ^ e * 3 ^ j) = 2 ^ e * 3 ^ (j + 2) by ring] at hn
    have mem := mem_level (L + 1) x k e _ (j + 2) (by omega) hn
    have hok := scan_spec S (L + 1) allowed x k L 0 hc e (by omega)
    rw [Nat.zero_add] at hok
    have h := hok _ mem
    have hhi : okHi S allowed e (9 * ((ray i).1 + (ray i).2 * u) - 1, j + 2) = true := by
      unfold okAt at h; rw [Bool.and_eq_true] at h; exact h.2
    have e1 : (9 * ((ray i).1 + (ray i).2 * u) - 1) % 9 = 8 := by omega
    have e2 : (9 * ((ray i).1 + (ray i).2 * u) - 1 + 1) / 9 = (ray i).1 + (ray i).2 * u := by omega
    have e3 : j + 2 - 2 = j := by omega
    unfold okHi at hhi
    dsimp only at hhi
    simp only [e3] at hhi
    rw [if_pos ⟨by omega, e1, hS⟩, e2] at hhi
    exact of_decide_eq_true (List.all_eq_true.mp hhi _ (mem_hits hi rfl hs.symm))

#print axioms contact
end CollatzConjecture.DirectRootLabels
