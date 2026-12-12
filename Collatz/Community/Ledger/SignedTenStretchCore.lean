import Mathlib

/-!
# Core of the ten-site signed stretch clock certificate

The definitions of `SignedNineStretchExclusion` (rows of the signed clock system,
integer forms, weights, the ceiling bound) with nine sites replaced by ten:
30 variables q, p, H and the unit at index 30. The row generator was compared
with the nine-site file by replaying its published weights, and the ten-site
linear programs are infeasible for exactly the eight masks
127, 253, 255, 383, 479, 503, 509, 511, which need the pair disjunction.
-/
namespace CollatzConjecture.SignedTenStretchCore
open BigOperators

def active (mask i : ℕ) : Bool := i != 0 && mask.testBit (i-1)

def each {G : Type*} (f : ℕ → G) := (List.range 10).map f
def along {G : Type*} [AddCommGroup G] (a b : ℕ) (f : ℕ → G) : G :=
  ((List.range (b-a)).map fun i => f (a+i)).sum

def stepRows {G : Type*} [AddCommGroup G] (mask : ℕ) (q p h : ℕ → G) (unit : G) : List G :=
  let w i := if active mask i then p i else q i
  let exit i := 30000 • (h i + p i - q i)
  let drop i := exit i - 30000 • h ((i+1)%10)
  let eta i := 30000 • h i + 10000 • w i - 30000 • q i
  let carry i := 10000 • q i + 3691 • p i - 10000 • w i
  let pairs := (List.range 9).flatMap fun a =>
    let i := a + 1
    (List.range (10-i)).filterMap fun b =>
      let stop := i+1+b
      let j := stop%10
      if active mask i && (j == 0 || active mask j) then
        let floor := exit i - along i stop drop +
          along (i+1) stop (fun t => if active mask t then 0 else 30000 • (p t-q t))
        some (eta i + eta j - floor + along i stop carry + carry j)
      else none
  each (fun i => 30000 • q i - 18927 • p i) ++
    each (fun i => 30000 • (2 • w i - p i - q i)) ++ each eta ++ each drop ++
    [3691 • p 0 - exit 0, 30000 • q 0 - 78927 • p 0] ++ pairs ++
    [30000 • (unit-(each q).sum),30000 • ((each p).sum-unit),30000 • (unit-(each p).sum)]

theorem map_along {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (a b : ℕ) (f : ℕ → G) :
    φ (along a b f) = along a b (fun i => φ (f i)) := by
  simp [along, map_list_sum, List.map_map, Function.comp_def]

theorem map_rows {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (mask : ℕ) (q p h : ℕ → G) (u : G) :
    (stepRows mask q p h u).map φ =
      stepRows mask (fun i => φ (q i)) (fun i => φ (p i)) (fun i => φ (h i)) (φ u) := by
  simp [stepRows, each, List.map_map, Function.comp_def, map_list_sum, map_along,
    List.map_flatMap, List.map_filterMap, apply_ite]

abbrev Form := ℕ → ℤ
def axis (i : ℕ) : Form := fun j => if i=j then 1 else 0
def rows (mask : ℕ) := stepRows mask (fun i => axis (i%10)) (fun i => axis (10+i%10)) (fun i => axis (20+i%10)) (axis 30)
def eval (x : ℕ → ℝ) (f : Form) : ℝ := ∑ j ∈ Finset.range 31, (f j : ℝ) * x j
def ev (x : ℕ → ℝ) : Form →+ ℝ where
  toFun := eval x
  map_zero' := by simp [eval]
  map_add' f g := by simp [eval,add_mul,Finset.sum_add_distrib]
theorem axis_val (x : ℕ → ℝ) {i : ℕ} (hi : i < 31) :
    ev x (axis i) = x i := by
  change eval x (axis i) = x i
  simp [eval,axis,ite_mul,hi, apply_ite]

abbrev Weights := List (ℕ × ℕ)
def combined (rs : List Form) (ws : Weights) : Form :=
  (ws.map fun iw => iw.2 • (rs[iw.1]?.getD 0)).sum
def ceiling (f : Form) : ℤ := f 30 + ∑ j ∈ Finset.range 30, max 0 (f j)

theorem combined_nonneg (x : ℕ → ℝ) (rs : List Form)
    (hs : ∀ f ∈ rs, 0 ≤ ev x f) (ws : Weights) : 0 ≤ ev x (combined rs ws) := by
  unfold combined
  rw [map_list_sum]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨iw,hi,rfl⟩ := List.mem_map.mp hv
  rw [map_nsmul]
  apply nsmul_nonneg
  cases h : rs[iw.1]? with
  | none => simp
  | some y => exact hs y (List.mem_of_getElem? h)

theorem eval_le (x : ℕ → ℝ) (box : ∀ i < 30, 0 ≤ x i ∧ x i ≤ 1) (one : x 30=1)
    (f : Form) : ev x f ≤ (ceiling f : ℝ) := by
  change eval x f ≤ _
  unfold eval ceiling
  rw [show 31 = 30+1 by decide,Finset.sum_range_succ,one,mul_one]
  push_cast
  rw [add_comm]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨lo,up⟩ := box i (Finset.mem_range.mp hi)
  rcases le_total 0 (f i) with pos|neg
  · rw [max_eq_right (by exact_mod_cast pos : 0 ≤ (f i : ℝ))]
    simpa using mul_le_mul_of_nonneg_left up (by exact_mod_cast pos : 0 ≤ (f i : ℝ))
  · rw [max_eq_left (by exact_mod_cast neg : (f i : ℝ) ≤ 0)]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg) lo
def separated (i : ℕ) := ∃ w : Weights, ceiling (combined (rows i) w) < 0

def exceptional : List ℕ := [127, 253, 255, 383, 479, 503, 509, 511]

/-- Packed weights: the head is a digit count `d`, every later entry is `row * 10^d + weight`. -/
def dec : List ℕ → Weights
  | [] => []
  | d :: ns => ns.map fun n => (n / 10 ^ d, n % 10 ^ d)

def good (i : ℕ) (l : List ℕ) : Bool := decide (ceiling (combined (rows i) (dec l)) < 0)

def check (lo n : ℕ) (data : List (List ℕ)) : Bool :=
  (List.range n).all fun k => exceptional.contains (lo + k) || good (lo + k) (data.getD k [])

theorem sep_of_check {lo n : ℕ} {data : List (List ℕ)} (h : check lo n data = true) {i : ℕ}
    (hlo : lo ≤ i) (hhi : i < lo + n) (hb : i ∉ exceptional) : separated i := by
  have h0 : ((List.range n).all fun k =>
      exceptional.contains (lo + k) || good (lo + k) (data.getD k [])) = true := h
  have h1 : (exceptional.contains (lo + (i - lo)) ||
      good (lo + (i - lo)) (data.getD (i - lo) [])) = true :=
    List.all_eq_true.mp h0 (i - lo) (List.mem_range.mpr (by omega))
  have e : lo + (i - lo) = i := by omega
  rw [e] at h1
  rcases (Bool.or_eq_true _ _).mp h1 with h2 | h2
  · have hm : i ∈ exceptional := by
      first
        | exact List.contains_iff_mem.mp h2
        | exact List.elem_iff.mp h2
        | simpa using h2
    exact absurd hm hb
  · exact ⟨_, of_decide_eq_true h2⟩

/-- Pipeline test on the first two masks. -/
theorem test : check 0 2 [[2,101,1121,1220,1317,1415,1513,1611,1708,1806,1904,2103,2202,2302,2402,2502,2602,2702,2802,2902,3021,3118,3216,3313,3411,3509,3607,3704,3802,4021,4103,4203,4304], [2,149,1219,1317,1415,1513,1611,1709,1807,1905,2129,2202,2302,2402,2502,2602,2702,2802,2902,3045,3116,3214,3312,3410,3508,3606,3704,3802,4045,4104,4304,4405]] = true := by decide +kernel

theorem test_sep : separated 1 := sep_of_check test (Nat.zero_le _) (by omega) (by decide)

end CollatzConjecture.SignedTenStretchCore
