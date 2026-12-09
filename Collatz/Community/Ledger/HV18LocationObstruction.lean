import Collatz.Community.Ledger.HV18Cylinders

/-! A precise obstruction to estimates uniform in interval position for the
actual HV18 past/future tests. This does not assert nonemptiness of JointShell.
The constructed B-run centers are explicitly above their physical dyadic shell. -/

namespace CollatzConjecture.HV18LocationObstruction

open RestrictedMinima RestrictedMinima.Letter Finset Filter
open scoped Topology

def congruenceClass (K u : ℕ) : Prop := 2^K ∣ u ∧ 9^K ∣ u+1

/-- The actual precision tests, without the physical shell restriction. -/
def Precision (K u : ℕ) : Prop :=
  (∃ F v, Path F u v ∧ K ≤ binaryCost F) ∧
  ∃ V w, 0 < w ∧ Path V w u ∧ 2^(5*K) ≤ 3^(2*ternaryCost V)

/-- Actual positive B^K incoming and A^K outgoing histories, retaining the
incoming affine carry 9^K-8^K as an integer identity. -/
theorem class_profiles {K u : ℕ} (hK : 0 < K) (hu : congruenceClass K u) :
    ∃ w v : ℕ, 0 < w ∧ Path (List.replicate K B) w u ∧
      Path (List.replicate K A) u v ∧
      (8:ℤ)^K*(u:ℤ) = (9:ℤ)^K*(w:ℤ)+((9:ℤ)^K-(8:ℤ)^K) := by
  obtain ⟨q, hq⟩ := hu.1
  obtain ⟨r, hr⟩ := hu.2
  have hrpos : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    simp only [hz, mul_zero] at hr
    omega
  have h8 : 8 ≤ (8:ℕ)^K := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (8:ℕ)) hK)
  have hmul : 8^K ≤ 8^K*r := Nat.le_mul_of_pos_right _ hrpos
  have hwpos : 0 < 8^K*r-1 := by omega
  have hwplus : (8^K*r-1)+1 = 8^K*r := by omega
  have hpast : Path (List.replicate K B) (8^K*r-1) u := by
    simpa only [←hr, Nat.add_sub_cancel] using HV18TwistPaths.path_B K r hrpos
  have hfuture : Path (List.replicate K A) u (3^K*q) := by
    simpa only [←hq] using HV18TwistPaths.path_A K q
  have hshift : 8^K*(u+1) = 9^K*((8^K*r-1)+1) := by
    rw [hwplus, hr]
    ring
  have hcast : (8:ℤ)^K*((u:ℤ)+1) = (9:ℤ)^K*((8^K*r-1:ℕ)+1) := by
    exact_mod_cast hshift
  refine ⟨8^K*r-1, 3^K*q, hwpos, hpast, hfuture, ?_⟩
  nlinarith

theorem class_precision {K u : ℕ} (hK : 0 < K) (hu : congruenceClass K u) :
    Precision K u := by
  obtain ⟨w,v,hw,hpast,hfuture,_⟩ := class_profiles hK hu
  constructor
  · refine ⟨List.replicate K A,v,hfuture,?_⟩
    simp [HV18TwistPaths.binaryCost_replicate, bcost]
  · refine ⟨List.replicate K B,w,hw,hpast,?_⟩
    rw [HV18TwistPaths.ternaryCost_replicate]
    change 2^(5*K) ≤ 3^(2*(K*2))
    rw [show 2*(K*2)=4*K by omega, pow_mul, pow_mul]
    norm_num
    exact Nat.pow_le_pow_left (by decide : (32:ℕ) ≤ 81) K

/-- Exact CRT supplies genuine centers at arbitrarily remote locations;
no symbolic replacement of the affine units is used. -/
theorem class_arbitrarily_high (K H : ℕ) :
    ∃ u : ℕ, H ≤ u ∧ congruenceClass K u := by
  have co : Nat.Coprime (2^K) (9^K) := Nat.Coprime.pow K K (by decide)
  obtain ⟨z,hz2,hz9⟩ := Nat.chineseRemainder co 0 (9^K-1)
  have hz2' : 2^K ∣ z := Nat.modEq_zero_iff_dvd.mp hz2
  have hq : 1 ≤ (9:ℕ)^K := Nat.one_le_pow K 9 (by decide)
  have hz9' : 9^K ∣ z+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hh : z+1 ≡ 9^K [MOD 9^K] := by
      simpa only [Nat.sub_add_cancel hq] using hz9.add_right 1
    exact hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (9^K)))
  let u := z+(2^K*9^K)*(H+1)
  have hperiod : 1 ≤ (2:ℕ)^K*9^K := Nat.succ_le_of_lt (by positivity)
  refine ⟨u,?_,?_,?_⟩
  · dsimp [u]
    nlinarith
  · dsimp [u]
    exact dvd_add hz2' (dvd_mul_of_dvd_left (dvd_mul_right (2^K) (9^K)) (H+1))
  · have hmul : 9^K ∣ (2^K*9^K)*(H+1) := by
      exact dvd_mul_of_dvd_left (dvd_mul_left (9^K) (2^K)) (H+1)
    simpa only [u, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using dvd_add hz9' hmul

/-- These witnesses deliberately do NOT lie in the shell of their test
precision. Their height defect is essential to the scope of the obstruction. -/
theorem class_above_physical_shell {K u : ℕ} (hK : 0 < K) (hu : congruenceClass K u) :
    2^(K+1) ≤ u := by
  have h9 : 9^K ≤ u+1 := Nat.le_of_dvd (by omega) hu.2
  have hpow : (2:ℕ)^(K+1) < 9^K := by
    calc
      2^(K+1) ≤ 2^(2*K) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^K := by rw [pow_mul]; norm_num
      _ < 9^K := Nat.pow_lt_pow_left (by decide) hK.ne'
  omega

noncomputable def classWindow (K a : ℕ) : Finset ℕ := by
  classical
  exact (Ico a (a+2^K)).filter (congruenceClass K)

noncomputable def precisionWindow (K a : ℕ) : Finset ℕ := by
  classical
  exact (Ico a (a+2^K)).filter (Precision K)

/-- An exact count, rather than an asymptotic or a heuristic density. -/
theorem classWindow_eq_singleton {K a : ℕ} (ha : congruenceClass K a) :
    classWindow K a = {a} := by
  classical
  have hp : 0 < (2:ℕ)^K := by positivity
  ext x
  simp only [classWindow, mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hx⟩
    by_contra hne
    have hd : 2^K ∣ x-a := Nat.dvd_sub hx.1 ha.1
    have hpos : 0 < x-a := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega
  · rintro rfl
    exact ⟨⟨le_refl _,by omega⟩,ha⟩

theorem classWindow_card {K a : ℕ} (ha : congruenceClass K a) :
    (classWindow K a).card = 1 := by
  rw [classWindow_eq_singleton ha]
  exact card_singleton a

theorem precisionWindow_card_ge_one {K a : ℕ} (hK : 0 < K)
    (ha : congruenceClass K a) : 1 ≤ (precisionWindow K a).card := by
  classical
  have hp : 0 < (2:ℕ)^K := by positivity
  apply Nat.succ_le_iff.mpr
  apply card_pos.mpr
  refine ⟨a,?_⟩
  simp only [precisionWindow, mem_filter, mem_Ico]
  exact ⟨⟨le_refl _,by omega⟩,class_precision hK ha⟩

theorem remote_actual_window (K H : ℕ) (hK : 0 < K) :
    ∃ a : ℕ, H ≤ a ∧ (classWindow K a).card=1 ∧
      1 ≤ (precisionWindow K a).card ∧ 2^(K+1) ≤ a := by
  obtain ⟨a,ha,hclass⟩ := class_arbitrarily_high K H
  exact ⟨a,ha,classWindow_card hclass,precisionWindow_card_ge_one hK hclass,
    class_above_physical_shell hK hclass⟩

/-- A location-independent upper bound for the actual tests cannot drop
below one, even when it is required only at arbitrarily remote locations. -/
theorem uniform_bound_ge_one (U : ℕ → ℝ) (K0 H : ℕ)
    (hU : ∀ K ≥ K0, ∀ a ≥ H, ((precisionWindow K a).card:ℝ) ≤ U K) :
    ∀ K ≥ max K0 1, 1 ≤ U K := by
  intro K hK
  obtain ⟨a,ha,_,hcard,_⟩ := remote_actual_window K H (by omega)
  have hc : (1:ℝ) ≤ (precisionWindow K a).card := by exact_mod_cast hcard
  exact hc.trans (hU K (by omega) a ha)

/-- The negative alternative: no exponentially vanishing bound can hold
uniformly over translates. This says nothing against the fixed shell alone. -/
theorem no_uniform_translated_decay (C r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ¬ ∃ K0 H : ℕ, ∀ K ≥ K0, ∀ a ≥ H,
      ((precisionWindow K a).card:ℝ) ≤ C*r^K := by
  rintro ⟨K0,H,hbound⟩
  have ht : Tendsto (fun K : ℕ => C*r^K) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  have he := ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨K1,hK1⟩ := eventually_atTop.mp he
  let K := max (max K0 1) K1
  have hl := uniform_bound_ge_one (fun j => C*r^j) K0 H hbound K (by omega)
  have hu := hK1 K (by omega)
  linarith

/-- The specified physical interval, for arbitrary masks of the same
moduli and cardinalities. The position of their residues is retained here. -/
def residueWindow (P Q : ℕ) (S T : Finset ℕ) : Finset ℕ :=
  (Ico P (2*P)).filter (fun u => u%P ∈ S ∧ u%Q ∈ T)

/-- A countermodel at the ACTUAL interval location. Marginal cardinalities
alone cannot decide emptiness, even when those cardinalities are exact. -/
theorem masks_with_prescribed_counts (P Q m n : ℕ) (hP : 0 < P) (hPQ : P < Q)
    (hm : 0 < m) (hmP : m ≤ P) (hn : 0 < n) (hnQ : n ≤ Q) :
    ∃ S T : Finset ℕ, S ⊆ range P ∧ T ⊆ range Q ∧
      S.card=m ∧ T.card=n ∧ 1 ≤ (residueWindow P Q S T).card := by
  classical
  have ht : ∃ T : Finset ℕ, T ⊆ range Q ∧ T.card=n ∧ P ∈ T := by
    by_cases hPn : P < n
    · exact ⟨range n,range_mono hnQ,card_range n,mem_range.mpr hPn⟩
    · refine ⟨insert P (range (n-1)),?_,?_,mem_insert_self _ _⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_range.mpr hPQ
        · exact mem_range.mpr (by have hh := mem_range.mp hx; omega)
      · rw [card_insert_of_notMem (by simpa only [mem_range] using (by omega : ¬P<n-1)),card_range]
        omega
  obtain ⟨T,hT,hcard,hmem⟩ := ht
  refine ⟨range m,T,range_mono hmP,hT,card_range m,hcard,?_⟩
  apply Nat.succ_le_iff.mpr
  apply card_pos.mpr
  refine ⟨P,?_⟩
  simp only [residueWindow,mem_filter,mem_Ico]
  refine ⟨⟨le_refl _,by omega⟩,?_,?_⟩
  · simpa only [Nat.mod_self,mem_range] using hm
  · simpa only [Nat.mod_eq_of_lt hPQ] using hmem

/-- Any upper bound valid using only the two moduli, their mask counts,
and the physical interval must be at least one. Residue placement, which
encodes the actual carries, is information beyond these data. -/
theorem cardinality_only_bound_ge_one (P Q m n : ℕ) (hP : 0 < P) (hPQ : P < Q)
    (hm : 0 < m) (hmP : m ≤ P) (hn : 0 < n) (hnQ : n ≤ Q) (U : ℝ)
    (hbound : ∀ S T : Finset ℕ, S ⊆ range P → T ⊆ range Q →
      S.card=m → T.card=n → ((residueWindow P Q S T).card:ℝ) ≤ U) : 1 ≤ U := by
  obtain ⟨S,T,hS,hT,hSm,hTn,hcard⟩ := masks_with_prescribed_counts P Q m n hP hPQ hm hmP hn hnQ
  have hh : (1:ℝ) ≤ (residueWindow P Q S T).card := by exact_mod_cast hcard
  exact hh.trans (hbound S T hS hT hSm hTn)

/-- Quantified version of alternative (c), restricted exactly to arguments
whose upper bound is valid for every placement of masks with those counts.
It is not an assertion about the fixed actual carry-sensitive masks. -/
theorem no_cardinality_only_decay (P Q m n : ℕ → ℕ)
    (hparams : ∀ K ≥ 1, 0 < P K ∧ P K < Q K ∧ 0 < m K ∧ m K ≤ P K ∧
      0 < n K ∧ n K ≤ Q K) (C r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ¬ ∃ K0 : ℕ, ∀ K ≥ K0, ∀ S T : Finset ℕ, S ⊆ range (P K) →
      T ⊆ range (Q K) → S.card=m K → T.card=n K →
      ((residueWindow (P K) (Q K) S T).card:ℝ) ≤ C*r^K := by
  rintro ⟨K0,hbound⟩
  have ht : Tendsto (fun K : ℕ => C*r^K) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  obtain ⟨K1,hK1⟩ := eventually_atTop.mp
    (ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)))
  let K := max (max K0 1) K1
  obtain ⟨hP,hPQ,hm,hmP,hn,hnQ⟩ := hparams K (by omega)
  have hl := cardinality_only_bound_ge_one (P K) (Q K) (m K) (n K)
    hP hPQ hm hmP hn hnQ (C*r^K) (hbound K (by omega))
  have hu := hK1 K (by omega)
  linarith

private theorem mask_with_count_containing (P m x : ℕ) (hm : 0 < m)
    (hmP : m ≤ P) (hx : x < P) :
    ∃ S : Finset ℕ, S ⊆ range P ∧ S.card=m ∧ x ∈ S := by
  classical
  have hc : ((range P).erase x).card=P-1 := by
    rw [card_erase_of_mem (mem_range.mpr hx),card_range]
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq
    (s := (range P).erase x) (n := m-1) (by rw [hc]; omega)
  have hnot : x ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
  refine ⟨insert x T,?_,?_,mem_insert_self _ _⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_range.mpr hx
    · exact (mem_erase.mp (hT hy)).2
  · rw [card_insert_of_notMem hnot,hcard]
    omega

def maskedInterval (a L P Q : ℕ) (S T : Finset ℕ) : Finset ℕ :=
  (Ico a (a+L)).filter (fun u => u%P ∈ S ∧ u%Q ∈ T)

/-- The obstruction at ANY specified nonempty interval, including physical
dyadic shells with larger common moduli caused by stopped-word overshoot.
Even knowing the interval location does not recover discarded residue positions. -/
theorem cardinality_only_interval_bound_ge_one (a L P Q m n : ℕ)
    (hL : 0 < L) (hP : 0 < P) (hQ : 0 < Q)
    (hm : 0 < m) (hmP : m ≤ P) (hn : 0 < n) (hnQ : n ≤ Q) (U : ℝ)
    (hbound : ∀ S T : Finset ℕ, S ⊆ range P → T ⊆ range Q →
      S.card=m → T.card=n → ((maskedInterval a L P Q S T).card:ℝ) ≤ U) : 1 ≤ U := by
  classical
  obtain ⟨S,hS,hSm,haS⟩ := mask_with_count_containing P m (a%P) hm hmP (Nat.mod_lt a hP)
  obtain ⟨T,hT,hTn,haT⟩ := mask_with_count_containing Q n (a%Q) hn hnQ (Nat.mod_lt a hQ)
  have hc : 1 ≤ (maskedInterval a L P Q S T).card := by
    apply Nat.succ_le_iff.mpr
    apply card_pos.mpr
    refine ⟨a,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_refl _,by omega⟩,haS,haT⟩⟩
  have hcr : (1:ℝ) ≤ (maskedInterval a L P Q S T).card := by exact_mod_cast hc
  exact hcr.trans (hbound S T hS hT hSm hTn)

noncomputable def cyclicInterval (a L P Q : ℕ)
    (S : Finset (ZMod P)) (T : Finset (ZMod Q)) : Finset ℕ := by
  classical
  exact (Ico a (a+L)).filter (fun u => (u:ZMod P) ∈ S ∧ (u:ZMod Q) ∈ T)

/-- The entire two masks can be kept up to independent cyclic phase.
Thus internal shape, not only marginal cardinalities, can be preserved. -/
theorem cyclic_phases_hit_interval (a L P Q : ℕ) (hL : 0 < L)
    (S : Finset (ZMod P)) (T : Finset (ZMod Q)) (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ s : ZMod P, ∃ t : ZMod Q,
      (S.image (fun x => x+s)).card=S.card ∧
      (T.image (fun x => x+t)).card=T.card ∧
      1 ≤ (cyclicInterval a L P Q (S.image (fun x => x+s)) (T.image (fun x => x+t))).card := by
  classical
  obtain ⟨x,hx⟩ := hS
  obtain ⟨y,hy⟩ := hT
  let s : ZMod P := (a:ZMod P)-x
  let t : ZMod Q := (a:ZMod Q)-y
  refine ⟨s,t,card_image_of_injective S (fun _ _ h => add_right_cancel h),
    card_image_of_injective T (fun _ _ h => add_right_cancel h),?_⟩
  apply Nat.succ_le_iff.mpr
  apply card_pos.mpr
  refine ⟨a,?_⟩
  simp only [cyclicInterval,mem_filter,mem_Ico]
  refine ⟨⟨le_refl _,by omega⟩,?_,?_⟩
  · exact mem_image.mpr ⟨x,hx,by dsimp [s]; abel⟩
  · exact mem_image.mpr ⟨y,hy,by dsimp [t]; abel⟩

/-- The precise broader no-go class: any bound that is valid for all
independent cyclic phases of the given nonempty masks is at least one. -/
theorem phase_blind_bound_ge_one (a L P Q : ℕ) (hL : 0 < L)
    (S : Finset (ZMod P)) (T : Finset (ZMod Q)) (hS : S.Nonempty) (hT : T.Nonempty)
    (U : ℝ) (hbound : ∀ s : ZMod P, ∀ t : ZMod Q,
      ((cyclicInterval a L P Q (S.image (fun x => x+s)) (T.image (fun x => x+t))).card:ℝ) ≤ U) :
    1 ≤ U := by
  obtain ⟨s,t,_,_,hc⟩ := cyclic_phases_hit_interval a L P Q hL S T hS hT
  have hcr : (1:ℝ) ≤ (cyclicInterval a L P Q
    (S.image (fun x => x+s)) (T.image (fun x => x+t))).card := by exact_mod_cast hc
  exact hcr.trans (hbound s t)

end CollatzConjecture.HV18LocationObstruction
