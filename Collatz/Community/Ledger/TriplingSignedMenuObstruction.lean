import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! Finite fixed-clock one-helper menus on the directed 19+432t row miss an entire tail of a progression. -/

namespace NoUniformSignedCycles

open Function

def step (x : ℤ) : ℤ := if x%2=0 then x/2 else (3*x+1)/2

def c (t : ℤ) : ℤ := 19+432*t

def lower : ℤ := c (-1)

def upper : ℤ := 9*c (-1)-1

def oddCount (x : ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => oddCount x n + (if step^[n] x % 2 = 0 then 0 else 1)

def affineFactor (x : ℤ) (n : ℕ) : ℚ := (3:ℚ)^oddCount x n / (2:ℚ)^n

theorem lower_at_fifteen : step^[15] lower = -1 := by decide +kernel

theorem upper_at_forty_one : step^[41] upper = -17 := by decide +kernel

theorem negative_one_period : step (-1) = -1 := by decide

theorem negative_seventeen_period : step^[11] (-17) = -17 := by decide +kernel

theorem negative_one_factor : affineFactor (-1) 1 = 3/2 := by decide +kernel

theorem negative_seventeen_factor : affineFactor (-17) 11 = (3:ℚ)^7/2^11 := by
  decide +kernel

private theorem negative_seventeen_distinct :
    ∀ i j : Fin 11, step^[i.val] (-17) = step^[j.val] (-17) → i=j := by decide +kernel

private theorem negative_seventeen_excludes_negative_one :
    ∀ i : Fin 11, step^[i.val] (-17) ≠ -1 := by decide +kernel

theorem iterate_mod_of_period {x : ℤ} {p : ℕ} (hp : step^[p] x = x) (n : ℕ) :
    step^[n] x = step^[n%p] x := by
  have hmul (k : ℕ) : step^[p*k] x = x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, iterate_add_apply, hp, ih]
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [iterate_add_apply, hmul]

private theorem lower_at_forty_one : step^[41] lower = -1 := by decide +kernel

theorem aligned_lower (n : ℕ) : step^[41+n] lower = -1 := by
  rw [Nat.add_comm, iterate_add_apply, lower_at_forty_one,
    iterate_mod_of_period (p := 1) (by simpa using negative_one_period), Nat.mod_one, iterate_zero_apply]

theorem aligned_upper (n : ℕ) :
    step^[41+n] upper = step^[n%11] (-17) := by
  rw [Nat.add_comm, iterate_add_apply, upper_at_forty_one,
    iterate_mod_of_period negative_seventeen_period]

/-- A common shift aligns both orbits with their disjoint eventual cycles,
including when the original clocks precede the first visit to a cycle. -/
theorem no_cross_meeting (i j : ℕ) : step^[i] lower ≠ step^[j] upper := by
  intro meet
  have shift := congrArg (step^[41]) meet
  rw [← iterate_add_apply, ← iterate_add_apply, aligned_lower, aligned_upper] at shift
  exact negative_seventeen_excludes_negative_one ⟨j%11, Nat.mod_lt _ (by decide)⟩ shift.symm

theorem upper_meeting_mod {i j : ℕ} (meet : step^[i] upper = step^[j] upper) :
    i%11 = j%11 := by
  have shift := congrArg (step^[41]) meet
  rw [← iterate_add_apply, ← iterate_add_apply, aligned_upper, aligned_upper] at shift
  have eq := negative_seventeen_distinct
    ⟨i%11, Nat.mod_lt _ (by decide)⟩ ⟨j%11, Nat.mod_lt _ (by decide)⟩ shift
  exact congrArg Fin.val eq

theorem oddCount_add (x : ℤ) (m n : ℕ) :
    oddCount x (m+n) = oddCount x m + oddCount (step^[m] x) n := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [Nat.add_succ, oddCount, oddCount, ih, Nat.add_comm m n, iterate_add_apply, Nat.add_assoc]

private theorem oddCount_laps {x : ℤ} {p o : ℕ} (hp : step^[p] x=x)
    (ho : oddCount x p=o) (k : ℕ) :
    oddCount x (p*k)=o*k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (p*k) p, oddCount_add, hp, ho, ih, Nat.mul_succ, Nat.add_comm]

private theorem negative_seventeen_phase_count :
    ∀ i : Fin 11, oddCount (step^[i.val] (-17)) 11=7 := by decide +kernel

private theorem phase_period (q : ℕ) : step^[11] (step^[q] (-17)) = step^[q] (-17) := by
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, negative_seventeen_period]

private theorem aligned_upper_oddCount {i j k : ℕ} (h : j=i+11*k) :
    oddCount upper (41+j) = oddCount upper (41+i)+7*k := by
  rw [h, ← Nat.add_assoc, oddCount_add, aligned_upper,
    oddCount_laps (phase_period _) (negative_seventeen_phase_count ⟨i%11, Nat.mod_lt _ (by decide)⟩)]

private theorem aligned_lower_oddCount {i j k : ℕ} (h : j=i+k) :
    oddCount lower (41+j) = oddCount lower (41+i)+k := by
  rw [h, ← Nat.add_assoc, oddCount_add, aligned_lower]
  simpa using congrArg (fun n => oddCount lower (41+i)+n)
    (oddCount_laps (p := 1) (o := 1)
      (by simpa using negative_one_period) (by decide +kernel) k)

private theorem remove_align_from_oddCount {x : ℤ} {i j d : ℕ}
    (meet : step^[i] x = step^[j] x)
    (h : oddCount x (41+j) = oddCount x (41+i)+d) :
    oddCount x j = oddCount x i+d := by
  rw [Nat.add_comm 41 j, Nat.add_comm 41 i, oddCount_add, oddCount_add, meet] at h
  omega

/-- Repeat visits on the same upper signed orbit differ by complete laps
and by exactly seven odd shortcut steps per lap. -/
theorem upper_meeting_laps {i j : ℕ} (hij : i ≤ j) (meet : step^[i] upper = step^[j] upper) :
    ∃ k : ℕ, j=i+11*k ∧ oddCount upper j=oddCount upper i+7*k := by
  have hmod := upper_meeting_mod meet
  let k := (j-i)/11
  have h : j=i+11*k := by dsimp [k]; omega
  exact ⟨k, h, remove_align_from_oddCount meet (aligned_upper_oddCount h)⟩

theorem lower_meeting_laps {i j : ℕ} (hij : i ≤ j) (meet : step^[i] lower = step^[j] lower) :
    ∃ k : ℕ, j=i+k ∧ oddCount lower j=oddCount lower i+k := by
  let k := j-i
  have h : j=i+k := by dsimp [k]; omega
  exact ⟨k, h, remove_align_from_oddCount meet (aligned_lower_oddCount h)⟩

theorem upper_meeting_factor {i j : ℕ} (hij : i ≤ j) (meet : step^[i] upper = step^[j] upper) :
    ∃ k : ℕ, j=i+11*k ∧ affineFactor upper j=affineFactor upper i*((3:ℚ)^7/2^11)^k := by
  obtain ⟨k, hc, ho⟩ := upper_meeting_laps hij meet
  refine ⟨k, hc, ?_⟩
  unfold affineFactor
  rw [ho, hc, pow_add, pow_add, pow_mul, pow_mul, div_pow, div_mul_div_comm]

theorem lower_meeting_factor {i j : ℕ} (hij : i ≤ j) (meet : step^[i] lower = step^[j] lower) :
    ∃ k : ℕ, j=i+k ∧ affineFactor lower j=affineFactor lower i*(3/2)^k := by
  obtain ⟨k, hc, ho⟩ := lower_meeting_laps hij meet
  refine ⟨k, hc, ?_⟩
  unfold affineFactor
  rw [ho, hc, pow_add, pow_add, div_pow, div_mul_div_comm]


end NoUniformSignedCycles

namespace CollatzConjecture.NoUniformSignedDynamics

/-- A translation whose first nonnegative residue has a smaller nonnegative
image strictly decreases the corresponding residue at every signed lift. -/
theorem residue_decreases_of_translation {M t b : ℤ} (hM : 0 < M)
    (hb : b < 0) (hr : 0 ≤ t % M + b) : (t + b) % M < t % M := by
  have hlt : t % M + b < M := by
    linarith [Int.emod_lt_of_pos t hM]
  calc
    (t+b) % M = (t % M+b) % M := by
      rw [Int.add_emod t b, Int.add_emod (t % M) b, Int.emod_emod]
    _ = t % M+b := Int.emod_eq_of_lt hr hlt
    _ < t % M := by linarith

/-- Strict decreases in `[0,M)` cannot last for M consecutive steps. -/
theorem contraction_in_block (M : ℕ) (r : ℕ → ℤ) (a : ℕ → ℚ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < M) (ha : ∀ i, a i ≤ 1)
    (hs : ∀ i, a i = 1 → r (i+1) < r i) (n : ℕ) :
    ∃ j < M, a (n+j) < 1 := by
  by_contra! h
  have drop : ∀ k ≤ M, r (n+k) + k ≤ r n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have eq : a (n+k) = 1 := le_antisymm (ha _) (h k (by omega))
      have hstep := hs (n+k) eq
      have hprev := ih (by omega)
      rw [← Nat.add_assoc]
      push_cast at hprev ⊢
      omega
  rcases hr n with ⟨_, hn⟩
  have hd := drop M le_rfl
  have hnon := (hr (n+M)).1
  omega

private theorem block_bound {x a : ℕ → ℚ} {ρ C : ℚ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hC : 0 ≤ C) (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, a i ≤ 1)
    (hstep : ∀ i, x (i+1) ≤ a i * x i + C) (n k : ℕ) :
    x (n+k) ≤ x n + k * C ∧
      ((∃ j < k, a (n+j) ≤ ρ) → x (n+k) ≤ ρ * x n + k * C) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have hstep' : x (n+k+1) ≤ x (n+k) + C := by
      have hmul := mul_le_mul_of_nonneg_right (ha (n+k)) (hx (n+k))
      have h := hstep (n+k)
      linarith
    have hbase := ih.1
    constructor
    · push_cast
      linarith
    · rintro ⟨j,hj,hs⟩
      by_cases hsmall : j < k
      · have hind := ih.2 ⟨j,hsmall,hs⟩
        push_cast
        linarith
      · have eq : j = k := by omega
        subst j
        have hm := mul_le_mul_of_nonneg_right hs (hx (n+k))
        have hi := mul_le_mul_of_nonneg_left hbase hρ
        have hkC : 0 ≤ (k : ℚ) * C := mul_nonneg (by positivity) hC
        have hρk := mul_le_mul_of_nonneg_right hρ' hkC
        have hf := hstep (n+k)
        push_cast
        linarith

/-- Composite derivative of k successive affine rows starting at n. -/
def slopeProduct (a : ℕ → ℚ) (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => slopeProduct a n k * a (n+k)

/-- Composite offset of the same successive affine rows. -/
def affineOffset (a b : ℕ → ℚ) (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => a (n+k) * affineOffset a b n k + b (n+k)

theorem affine_composition (x : ℕ → ℤ) (a b : ℕ → ℚ)
    (hstep : ∀ i, (x (i+1) : ℚ) = a i * x i + b i) (n k : ℕ) :
    (x (n+k) : ℚ) = slopeProduct a n k * x n + affineOffset a b n k := by
  induction k with
  | zero => simp [slopeProduct,affineOffset]
  | succ k ih =>
    rw [← Nat.add_assoc, hstep, ih, slopeProduct, affineOffset]
    ring

private theorem slopeProduct_bounds (a : ℕ → ℚ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (n k : ℕ) :
    0 < slopeProduct a n k ∧ slopeProduct a n k ≤ 1 ∧
      ((∃ j < k, a (n+j) < 1) → slopeProduct a n k < 1) := by
  induction k with
  | zero => simp [slopeProduct]
  | succ k ih =>
    rw [slopeProduct]
    have hm := (ha (n+k))
    have hpos := mul_pos ih.1 hm.1
    have hprod := mul_le_mul_of_nonneg_left hm.2 ih.1.le
    simp only [mul_one] at hprod
    refine ⟨hpos, hprod.trans ih.2.1, ?_⟩
    rintro ⟨j,hj,hs⟩
    by_cases hj' : j < k
    · exact hprod.trans_lt (ih.2.2 ⟨j,hj',hs⟩)
    · have he : j = k := by omega
      subst j
      have h := mul_lt_mul_of_pos_left hs ih.1
      rw [mul_one] at h
      exact h.trans_le ih.2.1

/-- A nonnegative integer itinerary with bounded translation runs and uniformly
contracting other slopes has a repeated state with a strict contraction in the loop. -/
theorem exists_contracting_loop (M : ℕ) (hM : 0 < M) (u r : ℕ → ℤ) (a : ℕ → ℚ)
    (ρ C : ℚ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hC : 0 ≤ C)
    (hu : ∀ i, 0 ≤ u i) (hr : ∀ i, 0 ≤ r i ∧ r i < M)
    (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (hs : ∀ i, a i = 1 → r (i+1) < r i)
    (hc : ∀ i, a i < 1 → a i ≤ ρ)
    (hstep : ∀ i, (u (i+1) : ℚ) ≤ a i * u i + C) :
    ∃ n k : ℕ, 0 < k ∧ u (n+k) = u n ∧ 0 < slopeProduct a n k ∧
      slopeProduct a n k < 1 := by
  let B : ℚ := (u 0 : ℚ) + (M : ℚ) * C / (1-ρ)
  have hden : 0 < 1-ρ := by linarith
  have hfrac : 0 ≤ (M : ℚ) * C / (1-ρ) := div_nonneg (mul_nonneg (by positivity) hC) hden.le
  have hB0 : (u 0 : ℚ) ≤ B := by dsimp [B]; linarith
  have hB : ρ * B + (M : ℚ) * C ≤ B := by
    have hq : ((M : ℚ) * C / (1-ρ)) * (1-ρ) = (M : ℚ) * C := div_mul_cancel₀ _ hden.ne'
    have hbase : 0 ≤ 1-ρ := hden.le
    have haux := mul_nonneg (show (0 : ℚ) ≤ u 0 by exact_mod_cast hu 0) hbase
    dsimp [B]
    nlinarith only [hq,haux]
  have hblocks : ∀ n, (u (n*M) : ℚ) ≤ B := by
    intro n
    induction n with
    | zero => simpa using hB0
    | succ n ih =>
      obtain ⟨j,hj,hit⟩ := contraction_in_block M r a hr (fun i => (ha i).2) hs (n*M)
      have castu : ∀ i, (0 : ℚ) ≤ u i := by
        intro i
        exact_mod_cast hu i
      have hb := (block_bound hρ hρ'.le hC castu (fun i => (ha i).2) hstep (n*M) M).2
        ⟨j,hj,hc _ hit⟩
      rw [Nat.succ_mul]
      have hi := mul_le_mul_of_nonneg_left ih hρ
      linarith
  let K : ℤ := ⌈B⌉
  have hK (n : ℕ) : u (n*M) ≤ K := by
    have h : (u (n*M) : ℚ) ≤ (K : ℚ) := (hblocks n).trans (Int.le_ceil B)
    exact_mod_cast h
  let f : ℕ → Fin (K.toNat + 1) := fun n => ⟨(u (n*M)).toNat, by
    have h := hK n
    have hi := hu (n*M)
    omega⟩
  obtain ⟨s,t,hst,hft⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hval : u (s*M) = u (t*M) := by
    have h := congrArg Fin.val hft
    change (u (s*M)).toNat = (u (t*M)).toNat at h
    have hs := hu (s*M)
    have ht := hu (t*M)
    omega
  have finish (i j : ℕ) (hij : i < j) (hij' : u (i*M) = u (j*M)) :
      ∃ n k : ℕ, 0 < k ∧ u (n+k) = u n ∧ 0 < slopeProduct a n k ∧
        slopeProduct a n k < 1 := by
    let k := (j-i)*M
    have hkm : M ≤ k := by
      simpa [k] using Nat.mul_le_mul_right M (show 1 ≤ j-i by omega)
    have he : i*M+k = j*M := by
      dsimp [k]
      rw [← Nat.add_mul]
      congr 1
      omega
    obtain ⟨l,hl,hl'⟩ := contraction_in_block M r a hr (fun i => (ha i).2) hs (i*M)
    have slopes := slopeProduct_bounds a ha (i*M) k
    exact ⟨i*M,k,lt_of_lt_of_le hM hkm,he ▸ hij'.symm,slopes.1,
      slopes.2.2 ⟨l,lt_of_lt_of_le hl hkm,hl'⟩⟩
  rcases lt_or_gt_of_ne hst with h | h
  · exact finish s t h hval
  · exact finish t s h hval.symm

/-- Signed form. At a translation row, the chosen map sends the least
nonnegative representative of the current residue to a nonnegative value. -/
theorem exists_contracting_signed_loop (M : ℕ) (hM : 0 < M) (x : ℕ → ℤ)
    (a b : ℕ → ℚ) (ρ C : ℚ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hC : 0 ≤ C)
    (hx : ∀ i, x i < 0) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hb : ∀ i, -b i ≤ C) (hc : ∀ i, a i < 1 → a i ≤ ρ)
    (hstep : ∀ i, (x (i+1) : ℚ) = a i * x i + b i)
    (htranslation : ∀ i, a i = 1 → b i < 0 ∧ 0 ≤ ((x i % M : ℤ) : ℚ) + b i) :
    ∃ n k : ℕ, 0 < k ∧ x (n+k) = x n ∧ 0 < slopeProduct a n k ∧
      slopeProduct a n k < 1 ∧
      (x n : ℚ) = slopeProduct a n k * x n + affineOffset a b n k := by
  let u := fun n => -(x n)
  let r := fun n => x n % (M : ℤ)
  have hM' : 0 < (M : ℤ) := by exact_mod_cast hM
  have hu (i : ℕ) : 0 ≤ u i := by
    dsimp [u]
    linarith [hx i]
  have hr (i : ℕ) : 0 ≤ r i ∧ r i < M :=
    ⟨Int.emod_nonneg _ hM'.ne',Int.emod_lt_of_pos _ hM'⟩
  have rs (i : ℕ) (hi : a i = 1) : r (i+1) < r i := by
    let d : ℤ := x (i+1) - x i
    have hd : (d : ℚ) = b i := by
      dsimp [d]
      push_cast
      have h := hstep i
      rw [hi, one_mul] at h
      linarith
    obtain ⟨hneg,hnon⟩ := htranslation i hi
    rw [← hd] at hneg hnon
    have hneg' : d < 0 := by exact_mod_cast hneg
    have hnon' : 0 ≤ x i % M + d := by exact_mod_cast hnon
    have hx' : x (i+1) = x i+d := by dsimp [d]; omega
    dsimp [r]
    rw [hx']
    exact residue_decreases_of_translation hM' hneg' hnon'
  have su (i : ℕ) : (u (i+1) : ℚ) ≤ a i * u i + C := by
    dsimp [u]
    linarith [hstep i,hb i]
  obtain ⟨n,k,hk,heq,hpos,hlt⟩ :=
    exists_contracting_loop M hM u r a ρ C hρ hρ' hC hu hr ha rs hc su
  have eq : x (n+k) = x n := by
    dsimp [u] at heq
    omega
  refine ⟨n,k,hk,eq,hpos,hlt,?_⟩
  simpa only [eq] using affine_composition x a b hstep n k

/-- Finiteness gives a common strict contraction bound and a common offset bound. -/
theorem finite_menu_bounds {ι : Type*} [Finite ι] (a b : ι → ℚ) :
    ∃ ρ C : ℚ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧
      (∀ i, a i < 1 → a i ≤ ρ) ∧ (∀ i, -b i ≤ C) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let slopes : Finset ℚ := insert 0 ((Finset.univ.filter fun i => a i < 1).image a)
  let offsets : Finset ℚ := insert 0 (Finset.univ.image fun i : ι => -b i)
  have hz : (0 : ℚ) ∈ slopes := by simp [slopes]
  have hz' : (0 : ℚ) ∈ offsets := by simp [offsets]
  let ρ := slopes.max' ⟨0,hz⟩
  let C := offsets.max' ⟨0,hz'⟩
  refine ⟨ρ,C,slopes.le_max' _ hz,?_,offsets.le_max' _ hz',?_,?_⟩
  · have hm : ρ ∈ slopes := slopes.max'_mem _
    have hm' := Finset.mem_insert.mp hm
    rcases hm' with eq | hm''
    · simp [eq]
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm''
      exact he ▸ (Finset.mem_filter.mp hi).2
  · intro i hi
    apply slopes.le_max'
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi⟩,rfl⟩))
  · intro i
    apply offsets.le_max'
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

/-- Version for a signed itinerary that chooses one row from a fixed finite menu. -/
theorem exists_contracting_finite_menu_loop {ι : Type*} [Finite ι]
    (M : ℕ) (hM : 0 < M) (x : ℕ → ℤ) (row : ℕ → ι) (a b : ι → ℚ)
    (hx : ∀ i, x i < 0) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hstep : ∀ i, (x (i+1) : ℚ) = a (row i) * x i + b (row i))
    (htranslation : ∀ i, a (row i) = 1 → b (row i) < 0 ∧
      0 ≤ ((x i % M : ℤ) : ℚ) + b (row i)) :
    ∃ n k : ℕ, 0 < k ∧ x (n+k) = x n ∧ 0 < slopeProduct (a ∘ row) n k ∧
      slopeProduct (a ∘ row) n k < 1 ∧
      (x n : ℚ) = slopeProduct (a ∘ row) n k * x n + affineOffset (a ∘ row) (b ∘ row) n k := by
  obtain ⟨ρ,C,hρ,hρ',hC,hc,hb⟩ := finite_menu_bounds a b
  exact exists_contracting_signed_loop M hM x (a ∘ row) (b ∘ row) ρ C hρ hρ' hC hx
    (fun i => ha (row i)) (fun i => hb (row i)) (fun i => hc (row i)) hstep htranslation


end CollatzConjecture.NoUniformSignedDynamics

namespace CollatzConjecture.NoUniformSignedDynamics

/-- If a finite menu covers arbitrarily large lifts, one entry occurs at
arbitrarily large lifts. -/
theorem exists_unbounded_row_of_unbounded {ι : Type*} [Finite ι] (P : ι → ℕ → Prop)
    (h : ∀ K, ∃ k ≥ K, ∃ i, P i k) : ∃ i, ∀ K, ∃ k ≥ K, P i k := by
  classical
  choose k hk using h
  choose row cert using fun j : ℕ => (hk j).2
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber row
  have hi' : (row ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi
  refine ⟨i, ?_⟩
  intro K
  obtain ⟨j,hji,hK⟩ := hi'.exists_gt K
  have he : row j = i := by simpa using hji
  exact ⟨k j,hK.le.trans (hk j).1,he ▸ cert j⟩

theorem exists_unbounded_row {ι : Type*} [Finite ι] (P : ι → ℕ → Prop) (N : ℕ)
    (h : ∀ k ≥ N, ∃ i, P i k) : ∃ i, ∀ K, ∃ k ≥ K, P i k :=
  exists_unbounded_row_of_unbounded P fun K =>
    ⟨max N K,le_max_right _ _,h _ (le_max_left _ _)⟩

/-- If no entry recurs unboundedly, all sufficiently large lifts are uncovered. -/
theorem eventually_uncovered {ι : Type*} [Finite ι] (P : ι → ℕ → Prop)
    (h : ¬ ∃ i, ∀ K, ∃ k ≥ K, P i k) : ∃ N, ∀ k ≥ N, ∀ i, ¬ P i k := by
  by_contra! hc
  exact h (exists_unbounded_row_of_unbounded P (by simpa using hc))

/-- Bounds along arbitrarily large certified lifts constrain the rational
slope, and force a negative intercept difference at equal slopes. -/
theorem affine_bounds_of_unbounded (A B M r : ℚ)
    (h : ∀ K : ℕ, ∃ k ≥ K, 0 ≤ A*k+B ∧ A*k+B < M*k+r) :
    0 ≤ A ∧ A ≤ M ∧ (A = M → B < r) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hA
    have hA' : 0 < -A := neg_pos.mpr hA
    obtain ⟨N, hN⟩ := exists_nat_gt (B / (-A))
    obtain ⟨k, hk, hlo, _⟩ := h N
    have hk' : (N : ℚ) ≤ k := by exact_mod_cast hk
    have hbad := (div_lt_iff₀ hA').mp (hN.trans_le hk')
    linarith
  · by_contra! hA
    have hA' : 0 < A-M := sub_pos.mpr hA
    obtain ⟨N, hN⟩ := exists_nat_gt ((r-B) / (A-M))
    obtain ⟨k, hk, _, hup⟩ := h N
    have hk' : (N : ℚ) ≤ k := by exact_mod_cast hk
    have hbad := (div_lt_iff₀ hA').mp (hN.trans_le hk')
    linarith
  · rintro rfl
    obtain ⟨k, _, _, hup⟩ := h 0
    linarith

/-- Once the residue stride clears the slope denominator, integrality on
one lift implies integrality on every signed lift. -/
theorem affine_integral_on_all_lifts (A B : ℚ) (a k m : ℤ)
    (hA : A = a) (hk : A*k+B = m) (j : ℤ) : ∃ z : ℤ, A*j+B = z := by
  subst A
  refine ⟨a*(j-k)+m,?_⟩
  push_cast
  rw [←hk]
  ring


end CollatzConjecture.NoUniformSignedDynamics

namespace NoUniformSignedAffine

open Function
open NoUniformSignedCycles (step oddCount)

private theorem step_add_double (x d : ℤ) :
    step (x + 2*d) = step x + (if x % 2 = 0 then 1 else 3)*d := by
  have hpar : (x + 2*d) % 2 = x % 2 := by omega
  by_cases hx : x % 2 = 0
  · simp only [step, hpar, hx, ite_true, one_mul]
    omega
  · simp only [step, hpar, hx, ite_false]
    omega

/-- Signed dyadic translation preserves the odd count and changes the iterate
by the integer stride of its parity word. -/
theorem iterate_and_oddCount_add_pow (K : ℕ) (x d : ℤ) :
    step^[K] (x + 2^K*d) = step^[K] x + 3^oddCount x K*d ∧
      oddCount (x + 2^K*d) K = oddCount x K := by
  induction K generalizing d with
  | zero => simp [oddCount]
  | succ K ih =>
    have harg : x + 2^(K+1)*d = x + 2^K*(2*d) := by rw [pow_succ]; ring
    obtain ⟨hshift, hcount⟩ := ih (2*d)
    rw [← harg] at hshift hcount
    have hshift' : step^[K] (x + 2^(K+1)*d) = step^[K] x + 2*(3^oddCount x K*d) := by
      rw [hshift]
      ring
    have hpar : step^[K] (x + 2^(K+1)*d) % 2 = step^[K] x % 2 := by
      rw [hshift']
      omega
    refine ⟨?_, ?_⟩
    · rw [iterate_succ_apply', iterate_succ_apply', hshift', step_add_double, oddCount]
      by_cases hx : step^[K] x % 2 = 0
      · simp [hx]
      · simp only [hx, ite_false, pow_add, pow_one]
        ring
    · simp only [oddCount, hcount, hpar]

theorem iterate_add_pow (K : ℕ) (x d : ℤ) :
    step^[K] (x + 2^K*d) = step^[K] x + 3^oddCount x K*d :=
  (iterate_and_oddCount_add_pow K x d).1

theorem oddCount_add_pow (K : ℕ) (x d : ℤ) :
    oddCount (x + 2^K*d) K = oddCount x K :=
  (iterate_and_oddCount_add_pow K x d).2

theorem affineFactor_add_pow (K : ℕ) (x d : ℤ) :
    NoUniformSignedCycles.affineFactor (x + 2^K*d) K =
      NoUniformSignedCycles.affineFactor x K := by
  simp only [NoUniformSignedCycles.affineFactor, oddCount_add_pow]

/-- Two coincident values on normalized rows determine the same affine
iterate on the entire signed parameter line. -/
theorem affine_rows_of_two_hits {i j : ℕ} {x y u v k₀ k₁ : ℤ} (hne : k₀ ≠ k₁)
    (hit₀ : step^[i] (x + 2^i*u*k₀) = step^[j] (y + 2^j*v*k₀))
    (hit₁ : step^[i] (x + 2^i*u*k₁) = step^[j] (y + 2^j*v*k₁)) :
    (3 : ℤ)^oddCount x i*u = 3^oddCount y j*v ∧
      ∀ k : ℤ, step^[i] (x + 2^i*u*k) = step^[j] (y + 2^j*v*k) ∧
        oddCount (x + 2^i*u*k) i = oddCount x i ∧
        oddCount (y + 2^j*v*k) j = oddCount y j := by
  let a := step^[i] x
  let b := step^[j] y
  let c := (3 : ℤ)^oddCount x i*u
  let d := (3 : ℤ)^oddCount y j*v
  have h₀ : a+c*k₀ = b+d*k₀ := by
    simpa only [mul_assoc, iterate_add_pow, a, b, c, d] using hit₀
  have h₁ : a+c*k₁ = b+d*k₁ := by
    simpa only [mul_assoc, iterate_add_pow, a, b, c, d] using hit₁
  have hprod : (c-d)*(k₁-k₀) = 0 := calc
    _ = (a+c*k₁-(b+d*k₁)) - (a+c*k₀-(b+d*k₀)) := by ring
    _ = 0 := by rw [h₀, h₁, sub_self, sub_self, sub_self]
  have hslope : c = d := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne.symm))
  have hbase : a = b := by
    rw [hslope] at h₀
    exact add_right_cancel h₀
  refine ⟨hslope, ?_⟩
  intro k
  simp only [mul_assoc, iterate_add_pow, oddCount_add_pow, and_self, and_true]
  have heq : a + c*k = b + d*k := by rw [hbase, hslope]
  simpa only [a, b, c, d, mul_assoc] using heq

/-- The same statement when the affine rows share a period divisible by
both clocks' parity periods. -/
theorem affine_rows_of_two_hits_common_period {i j : ℕ} {x y u v M k₀ k₁ : ℤ}
    (hMi : (2 : ℤ)^i ∣ M) (hMj : (2 : ℤ)^j ∣ M) (hne : k₀ ≠ k₁)
    (hit₀ : step^[i] (x + M*u*k₀) = step^[j] (y + M*v*k₀))
    (hit₁ : step^[i] (x + M*u*k₁) = step^[j] (y + M*v*k₁)) :
    (3 : ℤ)^oddCount x i*((M / 2^i)*u) = 3^oddCount y j*((M / 2^j)*v) ∧
      ∀ k : ℤ, step^[i] (x + M*u*k) = step^[j] (y + M*v*k) ∧
        oddCount (x + M*u*k) i = oddCount x i ∧
        oddCount (y + M*v*k) j = oddCount y j := by
  have hi : (2 : ℤ)^i * (M / 2^i) = M := Int.mul_ediv_cancel' hMi
  have hj : (2 : ℤ)^j * (M / 2^j) = M := Int.mul_ediv_cancel' hMj
  have row_i : (2 : ℤ)^i * (M / 2^i*u) = M*u := by rw [← mul_assoc, hi]
  have row_j : (2 : ℤ)^j * (M / 2^j*v) = M*v := by rw [← mul_assoc, hj]
  have h₀ : step^[i] (x + 2^i*(M / 2^i*u)*k₀) = step^[j] (y + 2^j*(M / 2^j*v)*k₀) := by
    rwa [row_i, row_j]
  have h₁ : step^[i] (x + 2^i*(M / 2^i*u)*k₁) = step^[j] (y + 2^j*(M / 2^j*v)*k₁) := by
    rwa [row_i, row_j]
  obtain ⟨hslope, hall⟩ := affine_rows_of_two_hits hne h₀ h₁
  exact ⟨hslope, by simpa only [row_i, row_j] using hall⟩

private theorem cast_ediv_parity_period {M : ℤ} {k : ℕ} (hM : (2 : ℤ)^k ∣ M) :
    ((M / 2^k : ℤ) : ℚ) = (M : ℚ) / 2^k := by
  have h := Int.ediv_mul_cancel hM
  exact (eq_div_iff (by positivity)).2 (by exact_mod_cast h)

/-- A nonzero common period can be cancelled from the two row slopes. -/
theorem affineFactor_eq_of_two_hits_common_period {i j : ℕ} {x y u v M k₀ k₁ : ℤ}
    (hMi : (2 : ℤ)^i ∣ M) (hMj : (2 : ℤ)^j ∣ M) (hM : M ≠ 0) (hne : k₀ ≠ k₁)
    (hit₀ : step^[i] (x + M*u*k₀) = step^[j] (y + M*v*k₀))
    (hit₁ : step^[i] (x + M*u*k₁) = step^[j] (y + M*v*k₁)) :
    NoUniformSignedCycles.affineFactor x i * (u : ℚ) =
      NoUniformSignedCycles.affineFactor y j * (v : ℚ) := by
  have hslope := (affine_rows_of_two_hits_common_period hMi hMj hne hit₀ hit₁).1
  have hq : (3 : ℚ)^oddCount x i * (((M / 2^i : ℤ) : ℚ) * (u : ℚ)) =
      3^oddCount y j * (((M / 2^j : ℤ) : ℚ) * (v : ℚ)) := by exact_mod_cast hslope
  rw [cast_ediv_parity_period hMi, cast_ediv_parity_period hMj] at hq
  apply mul_right_cancel₀ (show (M : ℚ) ≠ 0 by exact_mod_cast hM)
  unfold NoUniformSignedCycles.affineFactor
  calc
    _ = (3 : ℚ)^oddCount x i * ((M : ℚ) / 2^i * (u : ℚ)) := by ring
    _ = 3^oddCount y j * ((M : ℚ) / 2^j * (v : ℚ)) := hq
    _ = _ := by ring


end NoUniformSignedAffine

namespace CollatzConjecture.NoUniformSignedTransport

open Function
open NoUniformSignedCycles (step affineFactor oddCount oddCount_add c lower upper)
open NoUniformSignedDynamics (slopeProduct)

def upperRow (t : ℤ) : ℤ := 9*c t-1

/-- Equality of signed iterates together with the factor read from their
parity words when the second start varies by a multiple of the first. -/
def ClockJoin (x y : ℤ) (a : ℚ) : Prop :=
  ∃ i j : ℕ, step^[i] x=step^[j] y ∧ affineFactor x i = a*affineFactor y j

def Transfer (t u : ℤ) (a : ℚ) : Prop :=
  ClockJoin (c t) (c u) a ∧ ClockJoin (upperRow t) (upperRow u) a

theorem factor_pos (x : ℤ) (n : ℕ) : 0<affineFactor x n := by
  unfold affineFactor
  positivity

theorem factor_add (x : ℤ) (i j : ℕ) :
    affineFactor x (i+j) = affineFactor x i * affineFactor (step^[i] x) j := by
  unfold affineFactor
  rw [oddCount_add,pow_add,pow_add,div_mul_div_comm]

private theorem factor_zero (x : ℤ) : affineFactor x 0=1 := by simp [affineFactor,oddCount]

theorem ClockJoin.refl (x : ℤ) : ClockJoin x x 1 :=
  ⟨0,0,rfl,by simp⟩

theorem ClockJoin.symm {x y : ℤ} {a : ℚ} (ha : a≠0)
    (h : ClockJoin x y a) : ClockJoin y x a⁻¹ := by
  obtain ⟨i,j,he,hf⟩ := h
  refine ⟨j,i,he.symm,?_⟩
  rw [hf,←mul_assoc,inv_mul_cancel₀ ha,one_mul]

theorem ClockJoin.trans {x y z : ℤ} {a b : ℚ}
    (hxy : ClockJoin x y a) (hyz : ClockJoin y z b) : ClockJoin x z (a*b) := by
  obtain ⟨i,j,h₁,f₁⟩ := hxy
  obtain ⟨k,l,h₂,f₂⟩ := hyz
  refine ⟨i+k,l+j,?_,?_⟩
  · calc
      _ = step^[k] (step^[i] x) := by rw [Nat.add_comm i k,iterate_add_apply]
      _ = step^[k] (step^[j] y) := congrArg _ h₁
      _ = step^[j] (step^[k] y) := by rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply]
      _ = step^[j] (step^[l] z) := congrArg _ h₂
      _ = _ := by rw [Nat.add_comm l j,iterate_add_apply]
  · calc
      affineFactor x (i+k) = affineFactor x i*affineFactor (step^[i] x) k := factor_add ..
      _ = a*affineFactor y (j+k) := by rw [f₁,h₁,factor_add,mul_assoc]
      _ = a*affineFactor y (k+j) := by rw [Nat.add_comm j k]
      _ = (a*b)*affineFactor z (l+j) := by rw [factor_add y,f₂,h₂,factor_add z]; ring

theorem Transfer.refl (t : ℤ) : Transfer t t 1 :=
  ⟨ClockJoin.refl _,ClockJoin.refl _⟩

theorem Transfer.symm {t u : ℤ} {a : ℚ} (ha : a≠0)
    (h : Transfer t u a) : Transfer u t a⁻¹ :=
  ⟨h.1.symm ha,h.2.symm ha⟩

theorem Transfer.trans {t u v : ℤ} {a b : ℚ}
    (h : Transfer t u a) (h' : Transfer u v b) : Transfer t v (a*b) :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem transport_interval (z : ℕ → ℤ) (a : ℕ → ℚ)
    (h : ∀ n, Transfer (z n) (z (n+1)) (a n)) (n k : ℕ) :
    Transfer (z n) (z (n+k)) (slopeProduct a n k) := by
  induction k with
  | zero => exact Transfer.refl _
  | succ k ih =>
    rw [slopeProduct,←Nat.add_assoc]
    exact ih.trans (h (n+k))

private theorem product_pos (a : ℕ → ℚ) (ha : ∀ n, 0<a n) (n k : ℕ) :
    0<slopeProduct a n k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih (ha (n+k))

private theorem gain_for_loop {x : ℤ} {p : ℚ} (hp : 1 ≤ p) {a : ℚ}
    (hl : a<1)
    (cycle : ∀ {i j : ℕ}, i ≤ j → step^[i] x=step^[j] x →
      ∃ k : ℕ, affineFactor x j=affineFactor x i*p^k)
    (loop : ClockJoin x x a) : ∃ k : ℕ, a*p^k=1 := by
  obtain ⟨i,j,heq,hfac⟩ := loop
  have hi_lt : affineFactor x i < affineFactor x j := by
    rw [hfac]
    exact (mul_lt_mul_of_pos_right hl (factor_pos _ _)).trans_le (by simp)
  have hij : i ≤ j := by
    by_contra! h
    obtain ⟨k,hk⟩ := cycle h.le heq.symm
    have hg : 1 ≤ p^k := one_le_pow₀ hp
    have le := mul_le_mul_of_nonneg_left hg (factor_pos x j).le
    rw [mul_one,←hk] at le
    exact (not_le_of_gt hi_lt) le
  obtain ⟨k,hk⟩ := cycle hij heq
  refine ⟨k,?_⟩
  have hpos := (factor_pos x i).ne'
  apply mul_left_cancel₀ hpos
  calc
    _ = a*(affineFactor x i*p^k) := by ring
    _ = a*affineFactor x j := congrArg (fun z : ℚ => a*z) hk.symm
    _ = affineFactor x i := hfac.symm
    _ = _ := by ring

private theorem power_two_le {i j a b : ℕ} (hb : Odd b)
    (h : 2^i*a=2^j*b) : i ≤ j := by
  by_contra! hij
  have hd : (2:ℕ)^j*2 ∣ 2^j*b := by
    rw [←pow_succ,←h]
    exact (pow_dvd_pow 2 hij).trans (dvd_mul_right _ _)
  have he := Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hd)
  have hn := Nat.odd_iff.mp hb
  omega

theorem gains_agree_only_trivially {k l : ℕ} (h : ((3:ℚ)/2)^k=(3^7/2^11)^l) :
    k=0 ∧ l=0 := by
  rw [div_pow,div_pow,←pow_mul,←pow_mul] at h
  have eqQ := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have eqN : (3:ℕ)^k*2^(11*l)=3^(7*l)*2^k := by exact_mod_cast eqQ
  have ho1 : Odd ((3:ℕ)^k) := (by decide : Odd (3:ℕ)).pow
  have ho2 : Odd ((3:ℕ)^(7*l)) := (by decide : Odd (3:ℕ)).pow
  have eqN' : (2:ℕ)^(11*l)*3^k=2^k*3^(7*l) := by simpa only [Nat.mul_comm] using eqN
  have hp := le_antisymm (power_two_le ho2 eqN') (power_two_le ho1 eqN'.symm)
  rw [hp] at eqN'
  have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0<2^k) eqN'
  have he' : k=7*l := (Nat.pow_right_injective (by decide : 1<3)) he
  omega

theorem no_contracting_signed_loop {a : ℚ} (ha : 0<a) (hl : a<1)
    (hloop : Transfer (-1) (-1) a) : False := by
  have hlo : ClockJoin lower lower a := hloop.1
  have hup : ClockJoin upper upper a := hloop.2
  obtain ⟨k,hk⟩ := gain_for_loop (by norm_num : (1:ℚ)≤3/2) hl
    (fun hij h => by obtain ⟨m,_,hm⟩ := NoUniformSignedCycles.lower_meeting_factor hij h; exact ⟨m,hm⟩) hlo
  obtain ⟨l,hl'⟩ := gain_for_loop (by norm_num : (1:ℚ)≤3^7/2^11) hl
    (fun hij h => by obtain ⟨m,_,hm⟩ := NoUniformSignedCycles.upper_meeting_factor hij h; exact ⟨m,hm⟩) hup
  have he := mul_left_cancel₀ ha.ne' (hk.trans hl'.symm)
  have hk₀ := (gains_agree_only_trivially he).1
  rw [hk₀,pow_zero,mul_one] at hk
  exact (ne_of_lt hl) hk

theorem no_contracting_itinerary (M : ℕ) (hM : 0<M) (z r : ℕ → ℤ) (a : ℕ → ℚ)
    (hseed : z 0 = -1) (hn : ∀ i, z i<0) (ρ C : ℚ) (hρ : 0≤ρ) (hρ' : ρ<1)
    (hC : 0 ≤ C) (hr : ∀ i, 0 ≤ r i ∧ r i<M) (ha : ∀ i, 0<a i ∧ a i≤1)
    (hs : ∀ i, a i=1 → r (i+1)< r i) (hc : ∀ i, a i<1 → a i≤ρ)
    (hstep : ∀ i, ((-z (i+1):ℤ):ℚ) ≤ a i*((-z i:ℤ):ℚ)+C)
    (htransfer : ∀ i, Transfer (z i) (z (i+1)) (a i)) : False := by
  obtain ⟨n,k,_,hz,hpos,hlt⟩ := NoUniformSignedDynamics.exists_contracting_loop M hM
    (fun i => -z i) r a ρ C hρ hρ' hC (fun i => by have := hn i; omega) hr ha hs hc hstep
  have hz' : z (n+k)=z n := by omega
  have hnloop := transport_interval z a htransfer n k
  rw [hz'] at hnloop
  have hprefix := transport_interval z a htransfer 0 n
  rw [Nat.zero_add,hseed] at hprefix
  have he := (product_pos a (fun i => (ha i).1) 0 n).ne'
  have hh := (hprefix.trans hnloop).trans (hprefix.symm he)
  rw [mul_assoc, mul_comm _ (slopeProduct a 0 n)⁻¹, ←mul_assoc, mul_inv_cancel₀ he,one_mul] at hh
  exact no_contracting_signed_loop hpos hlt hh


end CollatzConjecture.NoUniformSignedTransport

namespace CollatzConjecture.NoUniformSignedMenuCore

open Function
open NoUniformSignedCycles (step affineFactor c)
open NoUniformSignedTransport (ClockJoin Transfer upperRow factor_pos no_contracting_signed_loop)
open NoUniformSignedDynamics (slopeProduct exists_contracting_finite_menu_loop)

/-- Either assignment of a row's two arms to the next row's arms. Swapping
the arms introduces the corresponding factor of nine in the derivative. -/
def Match (t u : ℤ) (a : ℚ) : Prop :=
  Transfer t u a ∨ (ClockJoin (c t) (upperRow u) (9*a) ∧ ClockJoin (upperRow t) (c u) (a/9))

def Separated (t : ℤ) : Prop :=
  ∀ i j : ℕ, step^[i] (c t) ≠ step^[j] (upperRow t)

theorem Match.refl (t : ℤ) : Match t t 1 := Or.inl (NoUniformSignedTransport.Transfer.refl t)

theorem Match.symm {t u : ℤ} {a : ℚ} (ha : a≠0) (h : Match t u a) : Match u t a⁻¹ := by
  rcases h with h | ⟨hlo,hup⟩
  · exact Or.inl (h.symm ha)
  · have h9 : (9:ℚ)≠0 := by decide
    refine Or.inr ⟨?_,?_⟩
    · convert hup.symm (div_ne_zero ha h9) using 1
      field_simp
    · convert hlo.symm (mul_ne_zero h9 ha) using 1
      field_simp

theorem Match.trans {t u v : ℤ} {a b : ℚ} (h : Match t u a) (h' : Match u v b) :
    Match t v (a*b) := by
  rcases h with h | ⟨hlo,hup⟩ <;> rcases h' with h' | ⟨hlo',hup'⟩
  · exact Or.inl (h.trans h')
  · refine Or.inr ⟨?_,?_⟩
    · convert h.1.trans hlo' using 1
      ring
    · convert h.2.trans hup' using 1
      ring
  · refine Or.inr ⟨?_,?_⟩
    · convert hlo.trans h'.2 using 1
      ring
    · convert hup.trans h'.1 using 1
      ring
  · refine Or.inl ⟨?_,?_⟩
    · convert hlo.trans hup' using 1
      ring
    · convert hup.trans hlo' using 1
      ring

private theorem ClockJoin.of_meeting {x y : ℤ} {i j : ℕ} (h : step^[i] x=step^[j] y) :
    ClockJoin x y (affineFactor x i/affineFactor y j) :=
  ⟨i,j,h,(div_mul_cancel₀ _ (factor_pos y j).ne').symm⟩

theorem Match.separated {t u : ℤ} {a : ℚ} (ha : a≠0) (h : Match t u a)
    (ht : Separated t) : Separated u := by
  intro i j hit
  have hcross := ClockJoin.of_meeting hit
  rcases h with h | ⟨hlo,hup⟩
  · obtain ⟨p,q,hq,_⟩ := (h.1.trans hcross).trans (h.2.symm ha)
    exact ht p q hq
  · obtain ⟨p,q,hq,_⟩ := (hup.trans hcross).trans (hlo.symm (by positivity))
    exact ht q p hq.symm

theorem seed_separated : Separated (-1) := NoUniformSignedCycles.no_cross_meeting

theorem no_matching_seed_loop {a : ℚ} (ha : 0<a) (hlt : a<1)
    (h : Match (-1) (-1) a) : False := by
  rcases h with h | ⟨⟨i,j,hmeet,_⟩,_⟩
  · exact no_contracting_signed_loop ha hlt h
  · exact seed_separated i j hmeet

theorem match_interval (z : ℕ → ℤ) (a : ℕ → ℚ)
    (h : ∀ n, Match (z n) (z (n+1)) (a n)) (n k : ℕ) :
    Match (z n) (z (n+k)) (slopeProduct a n k) := by
  induction k with
  | zero => exact Match.refl _
  | succ k ih =>
    rw [slopeProduct,←Nat.add_assoc]
    exact ih.trans (h (n+k))

private theorem product_pos (a : ℕ → ℚ) (ha : ∀ n, 0<a n) (n k : ℕ) :
    0<slopeProduct a n k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih (ha (n+k))

/-- A normalized finite menu cannot supply a signed continuation whenever
the arms are in distinct eventual classes. The hypotheses record exactly
the affine identity and the residue test for translation rows. -/
theorem no_complete_signed_cover {ι : Type*} [Finite ι] {M : ℕ} (hM : 0<M)
    (a b : ι → ℚ) (ha : ∀ r, 0<a r ∧ a r≤1)
    (cover : ∀ t : ℤ, t<0 → Separated t →
      ∃ r : ι, ∃ u : ℤ, u<0 ∧ (u:ℚ)=a r*t+b r ∧ Match t u (a r) ∧
        (a r=1 → b r<0 ∧ 0≤((t%M:ℤ):ℚ)+b r)) :
    False := by
  classical
  let Good := {t : ℤ // t<0 ∧ Separated t}
  let seed : Good := ⟨-1,by decide,seed_separated⟩
  have pick_spec (t : Good) : ∃ p : ι × Good,
      (p.2.val:ℚ)=a p.1*t.val+b p.1 ∧ Match t.val p.2.val (a p.1) ∧
        (a p.1=1 → b p.1<0 ∧ 0≤((t.val%M:ℤ):ℚ)+b p.1) := by
    obtain ⟨r,u,hneg,heq,hmatch,ht⟩ := cover t.val t.2.1 t.2.2
    exact ⟨(r,⟨u,hneg,hmatch.separated (ha r).1.ne' t.2.2⟩),heq,hmatch,ht⟩
  let pick (t : Good) := Classical.choose (pick_spec t)
  let next (t : Good) := (pick t).2
  let z (i : ℕ) : ℤ := (next^[i] seed).val
  let row (i : ℕ) : ι := (pick (next^[i] seed)).1
  have hdata (i : ℕ) : (z (i+1):ℚ)=a (row i)*z i+b (row i) ∧
      Match (z i) (z (i+1)) (a (row i)) ∧
      (a (row i)=1 → b (row i)<0 ∧ 0≤((z i%M:ℤ):ℚ)+b (row i)) := by
    unfold z row
    rw [iterate_succ_apply']
    exact Classical.choose_spec (pick_spec (next^[i] seed))
  obtain ⟨n,k,_,hloop,hpos,hlt,_⟩ := exists_contracting_finite_menu_loop M hM z row a b
    (fun i => (next^[i] seed).2.1) ha (fun i => (hdata i).1) (fun i => (hdata i).2.2)
  have hp := match_interval z (a ∘ row) (fun i => (hdata i).2.1) 0 n
  change Match (-1) (z (0+n)) _ at hp
  rw [Nat.zero_add] at hp
  have hloopMatch := match_interval z (a ∘ row) (fun i => (hdata i).2.1) n k
  rw [hloop] at hloopMatch
  have hppos := (product_pos (a ∘ row) (fun i => (ha (row i)).1) 0 n).ne'
  have hz := (hp.trans hloopMatch).trans (hp.symm hppos)
  rw [mul_assoc, mul_comm _ (slopeProduct (a ∘ row) 0 n)⁻¹, ←mul_assoc,
    mul_inv_cancel₀ hppos,one_mul] at hz
  exact no_matching_seed_loop hpos hlt hz


end CollatzConjecture.NoUniformSignedMenuCore

namespace CollatzConjecture.NoUniformSignedMenu

open Function
open NoUniformSignedCycles (step affineFactor c)
open NoUniformSignedTransport (ClockJoin upperRow factor_pos)
open NoUniformSignedMenuCore (Match Separated)
open NoUniformSignedAffine (affine_rows_of_two_hits_common_period affineFactor_eq_of_two_hits_common_period)
open NoUniformSignedDynamics (exists_unbounded_row_of_unbounded affine_bounds_of_unbounded)

def arm (upper : Bool) (t : ℤ) : ℤ := if upper then upperRow t else c t

def armScale (upper : Bool) : ℤ := if upper then 9 else 1

private theorem arm_with_shift (upper : Bool) (r s : ℤ) :
    arm upper (r+s)=arm upper r+432*armScale upper*s := by
  cases upper <;> simp [arm,armScale,upperRow,c] <;> ring

private theorem arm_nonnegative_sign (upper : Bool) {t : ℤ} (h : 0 ≤ t) : 0<arm upper t := by
  cases upper <;> simp [arm,upperRow,c] <;> omega

private theorem arm_negative_sign (upper : Bool) {t : ℤ} (h : t<0) : arm upper t<0 := by
  cases upper <;> simp [arm,upperRow,c] <;> omega

private theorem step_positive {x : ℤ} (h : 0<x) : 0<step x := by
  unfold step
  split_ifs <;> omega

private theorem step_negative {x : ℤ} (h : x<0) : step x<0 := by
  unfold step
  split_ifs <;> omega

private theorem iter_positive (i : ℕ) {x : ℤ} (h : 0<x) : 0<step^[i] x := by
  induction i with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact step_positive ih

private theorem iter_negative (i : ℕ) {x : ℤ} (h : x<0) : step^[i] x<0 := by
  induction i with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact step_negative ih

private theorem arm_join_same_sign {left right : Bool} {t u : ℤ} {a : ℚ}
    (h : ClockJoin (arm left t) (arm right u) a) : 0 ≤ t ↔ 0 ≤ u := by
  obtain ⟨i,j,he,_⟩ := h
  constructor
  · intro ht
    by_contra! hu
    have hl := iter_positive i (arm_nonnegative_sign left ht)
    have hr := iter_negative j (arm_negative_sign right hu)
    omega
  · intro hu
    by_contra! ht
    have hl := iter_negative i (arm_negative_sign left ht)
    have hr := iter_positive j (arm_nonnegative_sign right hu)
    omega

/-- One offer is a fixed-clock merger, or two joins to an affine helper.
The signed numerator and intercept encode the rational helper with a
positive denominator. The Boolean swap permits either matching of arms. -/
inductive Offer where
  | merge (i j : ℕ)
  | helper (A B : ℤ) (d : ℕ) (hd : 0<d) (swap : Bool) (i j p q : ℕ)

def Offer.period : Offer → ℕ
  | .merge i j => 2^(i+j)
  | .helper _ _ d _ _ i j p q => d*2^(i+j+p+q)

theorem Offer.period_pos (e : Offer) : 0<e.period := by
  cases e with
  | merge => simp [Offer.period]
  | helper A B d hd swap i j p q => exact Nat.mul_pos hd (Nat.pow_pos (by decide))

def Offer.slope : Offer → ℚ
  | .merge _ _ => 1
  | .helper A _ d _ _ _ _ _ _ => (A:ℚ)/d

def Offer.offset : Offer → ℚ
  | .merge _ _ => 0
  | .helper _ B d _ _ _ _ _ _ => (B:ℚ)/d

def Offer.Fits (e : Offer) (t : ℤ) : Prop :=
  match e with
  | .merge i j => step^[i] (c t)=step^[j] (upperRow t)
  | .helper A B d _ swap i j p q =>
      ∃ u : ℤ, 0 ≤ u ∧ u<t ∧ (d:ℤ)*u=A*t+B ∧
        step^[i] (c t)=step^[j] (arm swap u) ∧
        step^[p] (upperRow t)=step^[q] (arm (!swap) u)

private theorem merge_on_signed_lift {i j M : ℕ} {r k₀ k₁ : ℤ}
    (hi : (2:ℤ)^i∣(M:ℤ)) (hj : (2:ℤ)^j∣(M:ℤ)) (hne : k₀≠k₁)
    (h₀ : (Offer.merge i j).Fits (r+(M:ℤ)*k₀))
    (h₁ : (Offer.merge i j).Fits (r+(M:ℤ)*k₁)) (k : ℤ) :
    ¬Separated (r+(M:ℤ)*k) := by
  have hu (s : ℤ) : c (r+(M:ℤ)*s)=c r+(M:ℤ)*432*s := by unfold c; ring
  have hv (s : ℤ) : upperRow (r+(M:ℤ)*s)=upperRow r+(M:ℤ)*3888*s := by unfold upperRow c; ring
  change step^[i] (c (r+(M:ℤ)*k₀))=step^[j] (upperRow (r+(M:ℤ)*k₀)) at h₀
  change step^[i] (c (r+(M:ℤ)*k₁))=step^[j] (upperRow (r+(M:ℤ)*k₁)) at h₁
  rw [hu,hv] at h₀ h₁
  have hit := (affine_rows_of_two_hits_common_period hi hj hne h₀ h₁).2 k
  intro h
  exact h i j (by simpa only [hu,hv] using hit.1)

private theorem arm_on_signed_lift {i j : ℕ} {d S A r u k₀ k₁ : ℤ}
    {left right : Bool} (hd : 0<d) (hS : S≠0)
    (hi : (2:ℤ)^i∣S) (hj : (2:ℤ)^j∣S) (hne : k₀≠k₁)
    (h₀ : step^[i] (arm left (r+d*S*k₀))=step^[j] (arm right (u+A*S*k₀)))
    (h₁ : step^[i] (arm left (r+d*S*k₁))=step^[j] (arm right (u+A*S*k₁))) (k : ℤ) :
    ClockJoin (arm left (r+d*S*k)) (arm right (u+A*S*k))
      (((A:ℚ)/d)*((armScale right:ℤ):ℚ)/((armScale left:ℤ):ℚ)) := by
  have hu (s : ℤ) :
      arm left (r+d*S*s)=arm left r+S*(432*armScale left*d)*s := by rw [arm_with_shift]; ring
  have hv (s : ℤ) :
      arm right (u+A*S*s)=arm right u+S*(432*armScale right*A)*s := by rw [arm_with_shift]; ring
  rw [hu,hv] at h₀ h₁
  have hall := (affine_rows_of_two_hits_common_period hi hj hne h₀ h₁).2 k
  have hfac := affineFactor_eq_of_two_hits_common_period hi hj hS hne h₀ h₁
  refine ⟨i,j,by simpa only [hu,hv] using hall.1,?_⟩
  rw [hu,hv]
  unfold affineFactor at hfac ⊢
  rw [hall.2.1,hall.2.2]
  push_cast at hfac
  have hdQ : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have hscale : ((armScale left:ℤ):ℚ)≠0 := by cases left <;> norm_num [armScale]
  have hx : (432:ℚ)*((armScale left:ℤ):ℚ)*(d:ℚ)≠0 := by positivity
  apply mul_right_cancel₀ hx
  rw [hfac]
  field_simp

private theorem factor_slope_pos {t u : ℤ} {s : ℚ} (h : Match t u s) : 0< s := by
  have positive_factor : ∀ {x y : ℤ} {a : ℚ}, ClockJoin x y a → 0<a := by
    rintro x y a ⟨i,j,_,hf⟩
    have hp := factor_pos x i
    rw [hf] at hp
    exact pos_of_mul_pos_left hp (factor_pos y j).le
  rcases h with h | ⟨h,_⟩
  · exact positive_factor h.1
  · have h' := positive_factor h
    linarith

private theorem signed_match {swap : Bool} {t u : ℤ} {s : ℚ}
    (hl : ClockJoin (arm false t) (arm swap u)
      (s * ((armScale swap:ℤ):ℚ) / ((armScale false:ℤ):ℚ)))
    (hu : ClockJoin (arm true t) (arm (!swap) u)
      (s * ((armScale (!swap):ℤ):ℚ) / ((armScale true:ℤ):ℚ))) : Match t u s := by
  cases swap
  · have hu' : ClockJoin (upperRow t) (upperRow u) s := by
      simpa [arm,armScale] using hu
    exact Or.inl ⟨by simpa [arm,armScale] using hl,hu'⟩
  · exact Or.inr ⟨by simpa [arm,armScale,mul_comm] using hl,by simpa [arm,armScale] using hu⟩

theorem helper_lifts {A B r : ℤ} {d M : ℕ} (hd : 0<d) (hM : 0<M)
    {swap : Bool} {i j p q : ℕ} (hperiod : d*2^(i+j+p+q)∣M)
    (h : ∀ N : ℕ, ∃ k≥N, (Offer.helper A B d hd swap i j p q).Fits (r+(M:ℤ)*k)) :
    ∃ u₀ U : ℤ,
      (∀ k : ℤ, (d:ℤ)*(u₀+U*k)=A*(r+(M:ℤ)*k)+B ∧
        Match (r+(M:ℤ)*k) (u₀+U*k) ((A:ℚ)/d) ∧
        (0 ≤ r+(M:ℤ)*k ↔ 0 ≤ u₀+U*k)) ∧
      0<(A:ℚ)/d ∧ (A:ℚ)/d≤1 ∧
      ((A:ℚ)/d=1 → (B:ℚ)/d<0) := by
  obtain ⟨m,hm⟩ := hperiod
  let S : ℤ := 2^(i+j+p+q)*m
  have hMS : (M:ℤ)=(d:ℤ)*S := by
    dsimp [S]
    exact_mod_cast (show M=d*(2^(i+j+p+q)*m) by simpa only [Nat.mul_assoc] using hm)
  have hS : S≠0 := by intro hz; rw [hz,mul_zero] at hMS; exact hM.ne' (by exact_mod_cast hMS)
  let U : ℤ := A*S
  obtain ⟨k₀,_,fit₀⟩ := h 0
  have keep₀ := fit₀
  obtain ⟨u,_,_,hlin,_,_⟩ := fit₀
  let u₀ : ℤ := u-U*k₀
  have hlinall (k : ℤ) : (d:ℤ)*(u₀+U*k)=A*(r+(M:ℤ)*k)+B := by
    rw [hMS] at hlin ⊢
    unfold u₀ U
    calc
      _ = (d:ℤ)*u+(A*d*S)*(k-k₀) := by ring
      _ = _ := by rw [hlin]; ring
  have fit_data (k : ℕ) (hk : (Offer.helper A B d hd swap i j p q).Fits (r+(M:ℤ)*k)) :
      0 ≤ u₀+U*k ∧ u₀+U*k< r+(M:ℤ)*k ∧
      step^[i] (c (r+(M:ℤ)*k))=step^[j] (arm swap (u₀+U*k)) ∧
      step^[p] (upperRow (r+(M:ℤ)*k))=step^[q] (arm (!swap) (u₀+U*k)) := by
    obtain ⟨y,hy,hyt,he,hl,hu⟩ := hk
    have ey : y=u₀+U*k :=
      mul_left_cancel₀ (show (d:ℤ)≠0 by exact_mod_cast hd.ne') (he.trans (hlinall k).symm)
    exact ey ▸ ⟨hy,hyt,hl,hu⟩
  obtain ⟨k₁,hgt,fit₁⟩ := h (k₀+1)
  have hne : (k₀:ℤ)≠k₁ := by omega
  have period {n : ℕ} (hn : n ≤ i+j+p+q) : (2:ℤ)^n∣S :=
    (pow_dvd_pow 2 hn).trans (dvd_mul_right _ _)
  have first := (fit_data k₀ keep₀).2.2
  have second := (fit_data k₁ fit₁).2.2
  rw [hMS] at first second
  have transports (k : ℤ) : Match (r+(M:ℤ)*k) (u₀+U*k) ((A:ℚ)/d) ∧
      (0 ≤ r+(M:ℤ)*k ↔ 0 ≤ u₀+U*k) := by
    rw [hMS]
    unfold U
    have hl := arm_on_signed_lift (i:=i) (j:=j) (left:=false) (right:=swap)
      (show 0<(d:ℤ) by exact_mod_cast hd) hS (period (by omega)) (period (by omega))
      hne (by simpa only [arm,Bool.false_eq_true,ite_false, U] using first.1)
      (by simpa only [arm,Bool.false_eq_true,ite_false, U] using second.1) k
    have hu := arm_on_signed_lift (i:=p) (j:=q) (left:=true) (right:=!swap)
      (show 0<(d:ℤ) by exact_mod_cast hd) hS (period (by omega)) (period (by omega))
      hne (by simpa only [arm,ite_true, U] using first.2)
      (by simpa only [arm,ite_true, U] using second.2) k
    exact ⟨signed_match hl hu,arm_join_same_sign hl⟩
  have hslope := factor_slope_pos (transports 0).1
  have huBounds : ∀ N : ℕ, ∃ k≥N, 0≤(U:ℚ)*k+(u₀:ℚ) ∧
      (U:ℚ)*k+(u₀:ℚ)<(M:ℚ)*k+(r:ℚ) := by
    intro N
    obtain ⟨k,hk,fit⟩ := h N
    have hfit := fit_data k fit
    exact ⟨k,hk,by exact_mod_cast (show 0 ≤ U*k+u₀ by omega),
      by exact_mod_cast (show U*k+u₀<(M:ℤ)*k+r by omega)⟩
  obtain ⟨_,hle,hstrict⟩ := affine_bounds_of_unbounded U u₀ M r huBounds
  have hD : (0:ℚ)<d := by exact_mod_cast hd
  have hLinSlope : (d:ℚ)*(U:ℚ) = (A:ℚ)*M := by
    have hh : (d:ℤ)*U=A*(M:ℤ) := by rw [hMS]; unfold U; ring
    exact_mod_cast hh
  have hac : (A:ℚ)/d≤1 := by
    apply (div_le_iff₀ hD).2
    have hM' : (0:ℚ)<M := by exact_mod_cast hM
    have hm := mul_le_mul_of_nonneg_left hle hD.le
    rw [hLinSlope] at hm
    rw [one_mul]
    exact le_of_mul_le_mul_right hm hM'
  refine ⟨u₀,U,fun k => ⟨hlinall k,(transports k).1,(transports k).2⟩,hslope,hac,?_⟩
  intro hs
  have hAd : (A:ℚ)=d := by simpa only [one_mul] using (div_eq_iff hD.ne').mp hs
  have hUM : (U:ℚ)=M := by rw [hAd] at hLinSlope; exact mul_left_cancel₀ hD.ne' hLinSlope
  have hUr := hstrict hUM
  have hl0 : (d:ℚ)*u₀ = (A:ℚ)*r+B := by
    exact_mod_cast (show (d:ℤ)*u₀=A*r+B by simpa using hlinall 0)
  rw [hAd] at hl0
  exact div_neg_of_neg_of_pos (by nlinarith [mul_lt_mul_of_pos_left hUr hD]) hD


private theorem normalized_value {A B t u : ℤ} {d : ℕ} (hd : 0<d)
    (h : (d:ℤ)*u=A*t+B) :
    (u:ℚ)=(A:ℚ)/d*t+(B:ℚ)/d := by
  have h' : (d:ℚ)*(u:ℚ)=(A:ℚ)*t+B := by exact_mod_cast h
  have hdQ : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  calc
    _ = ((A:ℚ)*t+B)/d := (eq_div_iff hdQ).2 (by rwa [mul_comm])
    _ = _ := by ring

open scoped BigOperators

/-- Any finite list of rational affine offers with fixed joins misses a
whole progression beyond a cutoff. Each accepted offer either merges the arms,
or transfers both arms to a strictly smaller nonnegative helper parameter.
The statement allows either orientation of the transfer. -/
theorem missed_progression {ι : Type*} [Fintype ι] (menu : ι → Offer) :
    ∃ M>0, ∃ r<M, ∃ N : ℕ, ∀ k ≥ N, ∀ e : ι, ¬(menu e).Fits (r+M*k : ℕ) := by
  classical
  let M := ∏ e : ι, (menu e).period
  have hM : 0<M := by
    dsimp [M]
    exact Finset.prod_pos (fun e _ => (menu e).period_pos)
  refine ⟨M,hM,?_⟩
  by_contra! hcovered
  have periods (e : ι) : (menu e).period∣M := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  let Active := {e : ι // 0<(menu e).slope ∧ (menu e).slope≤1}
  let a (e : Active) := (menu e.val).slope
  let b (e : Active) := (menu e.val).offset
  apply NoUniformSignedMenuCore.no_complete_signed_cover hM a b (fun e => e.2)
  intro t ht hs
  let r := t % (M:ℤ)
  let k := t / (M:ℤ)
  have htR : t=r+(M:ℤ)*k := (Int.emod_add_mul_ediv t (M:ℤ)).symm
  have hMZ : (0:ℤ)<M := by exact_mod_cast hM
  have hr : 0 ≤ r := Int.emod_nonneg _ hMZ.ne'
  have hrlt : r<M := Int.emod_lt_of_pos _ hMZ
  have tail (N : ℕ) : ∃ n≥N, ∃ e, (menu e).Fits (r+(M:ℤ)*n) := by
    obtain ⟨n,hn,e,he⟩ := hcovered r.toNat (by omega) N
    exact ⟨n,hn,e,by simpa only [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg hr] using he⟩
  obtain ⟨e,he⟩ := exists_unbounded_row_of_unbounded (fun e n => (menu e).Fits (r+(M:ℤ)*n)) tail
  have hp := periods e
  cases hem : menu e with
  | merge i j =>
    rw [hem] at hp he
    change (2:ℕ)^(i+j)∣M at hp
    have hi : (2:ℤ)^i∣(M:ℤ) := by
      exact_mod_cast ((pow_dvd_pow 2 (show i ≤ i+j by omega)).trans hp)
    have hj : (2:ℤ)^j∣(M:ℤ) := by
      exact_mod_cast ((pow_dvd_pow 2 (show j ≤ i+j by omega)).trans hp)
    obtain ⟨k₀,_,h₀⟩ := he 0
    obtain ⟨k₁,hgt,h₁⟩ := he (k₀+1)
    exact False.elim ((merge_on_signed_lift hi hj (by omega) h₀ h₁ k) (htR ▸ hs))
  | helper A B d hd swap i j p q =>
    rw [hem] at hp he
    obtain ⟨u₀,U,hall,hpos,hle,hstrict⟩ := helper_lifts hd hM hp he
    let e' : Active := ⟨e,by rw [hem]; exact ⟨hpos,hle⟩⟩
    obtain ⟨heq,hmatch,hsign⟩ := hall k
    have hneg : u₀+U*k<0 := by rw [←htR] at hsign; omega
    have hav : a e'=(A:ℚ)/d := by unfold a e'; rw [hem]; rfl
    have hbv : b e'=(B:ℚ)/d := by unfold b e'; rw [hem]; rfl
    refine ⟨e',u₀+U*k,hneg,?_,?_,?_⟩
    · rw [hav,hbv,htR]
      exact normalized_value hd heq
    · rw [hav,htR]
      exact hmatch
    · intro hslope
      rw [hav] at hslope
      rw [hbv]
      have h0 := hall 0
      simp only [mul_zero,add_zero] at h0
      have hu₀ := h0.2.2.mp hr
      have hval := normalized_value hd h0.1
      refine ⟨hstrict hslope,?_⟩
      change 0≤(r:ℚ)+(B:ℚ)/d
      rw [hslope,one_mul] at hval
      rw [←hval]
      exact_mod_cast hu₀


end CollatzConjecture.NoUniformSignedMenu

namespace CollatzConjecture.NoUniformSignedMenu

open Function
open NoUniformSignedCycles (step c)
open NoUniformSignedTransport (upperRow)

def naturalArm (upper : Bool) (t : ℕ) : ℕ :=
  if upper then 9*(19+432*t)-1 else 19+432*t

private theorem arm_nat (upper : Bool) (t : ℕ) :
    arm upper (t:ℤ)=((naturalArm upper t:ℕ):ℤ) := by
  cases upper
  · simp [arm,naturalArm,c]
  · have h : 1≤9*(19+432*t) := by omega
    simp [arm,naturalArm,upperRow,c,Int.ofNat_sub h]

private theorem step_nat (x : ℕ) : step (x:ℤ)=((shortcutStep x:ℕ):ℤ) := by
  by_cases hx : x%2=0
  · have hi : (x:ℤ)%2=0 := by exact_mod_cast hx
    simp [step,shortcutStep,Nat.even_iff,hx,hi,Int.natCast_ediv]
  · have hi : (x:ℤ)%2≠0 := by exact_mod_cast hx
    simp [step,shortcutStep,Nat.even_iff,hx,hi,Int.natCast_ediv]

private theorem iterate_nat (i x : ℕ) : step^[i] (x:ℤ)=((shortcutStep^[i] x:ℕ):ℤ) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply,iterate_succ_apply,step_nat,ih]

private theorem arm_hit_iff {i j t u : ℕ} {left right : Bool} :
    step^[i] (arm left (t:ℤ))=step^[j] (arm right (u:ℤ)) ↔
      shortcutStep^[i] (naturalArm left t)=shortcutStep^[j] (naturalArm right u) := by
  rw [arm_nat,arm_nat,iterate_nat,iterate_nat]
  exact Int.natCast_inj

def Offer.FitsNatural (e : Offer) (t : ℕ) : Prop :=
  match e with
  | .merge i j => shortcutStep^[i] (naturalArm false t)=shortcutStep^[j] (naturalArm true t)
  | .helper A B d _ swap i j p q =>
      ∃ u : ℕ, u<t ∧ (d:ℤ)*(u:ℤ)=A*(t:ℤ)+B ∧
        shortcutStep^[i] (naturalArm false t)=shortcutStep^[j] (naturalArm swap u) ∧
        shortcutStep^[p] (naturalArm true t)=shortcutStep^[q] (naturalArm (!swap) u)

theorem fitsNatural_iff (e : Offer) (t : ℕ) : e.FitsNatural t ↔ e.Fits (t:ℤ) := by
  cases e with
  | merge i j => exact (arm_hit_iff (i:=i) (j:=j) (t:=t) (u:=t) (left:=false) (right:=true)).symm
  | helper A B d hd swap i j p q =>
    constructor
    · rintro ⟨u,hu,hcoord,h₁,h₂⟩
      exact ⟨u,by omega,by exact_mod_cast hu,hcoord,arm_hit_iff.mpr h₁,arm_hit_iff.mpr h₂⟩
    · rintro ⟨u,hpos,hu,hcoord,h₁,h₂⟩
      have hcast : (u.toNat:ℤ)=u := Int.toNat_of_nonneg hpos
      refine ⟨u.toNat,by omega,by simpa only [hcast] using hcoord,?_,?_⟩
      · exact arm_hit_iff.mp (by simpa only [hcast,arm,Bool.false_eq_true,ite_false] using h₁)
      · exact arm_hit_iff.mp (by simpa only [hcast,arm,ite_true] using h₂)

/-- On the physical 19+432t row, any finite menu of fixed-clock mergers
and one-helper transfers misses a whole progression beyond a cutoff.
The clocks and rational affine formula are fixed per offer. This leaves
parameter-dependent clocks and certificates using more than one helper. -/
theorem missed_progression_natural {ι : Type*} [Fintype ι] (menu : ι → Offer) :
    ∃ M>0, ∃ r<M, ∃ N : ℕ, ∀ k≥N, ∀ e : ι, ¬(menu e).FitsNatural (r+M*k) := by
  obtain ⟨M,hM,r,hr,N,hN⟩ := missed_progression menu
  exact ⟨M,hM,r,hr,N,fun k hk e h => hN k hk e ((fitsNatural_iff (menu e) _).mp h)⟩


end CollatzConjecture.NoUniformSignedMenu

#print axioms CollatzConjecture.NoUniformSignedMenu.missed_progression_natural
