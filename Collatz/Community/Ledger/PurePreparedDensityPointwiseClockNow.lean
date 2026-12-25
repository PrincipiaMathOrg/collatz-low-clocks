import Collatz.Community.Ledger.PurePreparedDensityGrowingNow

namespace CollatzConjecture.PurePreparedDensityPointwiseClockNow
open Function Classical
open PureIntegerRelayTail (a B)
open PurePreparedAllDepthLinear (ClockReady)
open PurePreparedDensityFiniteNow PurePreparedDensityGrowingNow
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem clockReady_mono (d' d M M' t : ℕ) (hd : d'  ≤  d) (hM : M  ≤  M')
    (h : ClockReady d M t) : ClockReady d' M' t := by
  obtain ⟨l,u,hl,hu,hl9,hu9,hlW,huW,hls,hus,hul,hlb,⟨I,hI,hli⟩,⟨J,hJ,hui⟩,hh⟩ := h
  have ha : 0 < a t := by unfold a;omega
  let D := M'-M
  have e : a t+M'+3 = D+(a t+M+3) := by dsimp [D];omega
  have hp := Nat.pow_le_pow_right (by decide : 1  ≤  (2:ℕ)) hd
  exact ⟨l,u,hl,hu,hl9,hu9,hlW,huW,
    (Nat.mul_le_mul_right l hp).trans_lt hls,(Nat.mul_le_mul_right u hp).trans_lt hus,
    hul,hlb,
    ⟨D+I,by dsimp [D];omega,by rw [e,iterate_add_apply,iterate_add_apply,hli]⟩,
    ⟨D+J,by dsimp [D];omega,by rw [e,iterate_add_apply,iterate_add_apply,hui]⟩,hh⟩

def variableMissing (d : ℕ → ℕ) (m r N X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => ¬ ClockReady (d i) (m+blockClock i) (grade m r N i))

private theorem le_two_pow (H : ℕ) : H  ≤  (2:ℕ)^H := by
  induction H with
  | zero => decide
  | succ H ih =>
    rw [pow_succ]
    have h : 0  <  (2:ℕ)^H := by positivity
    omega

theorem density_one_variable (d : ℕ → ℕ) (m : ℕ)
    (hd : ∀ X, 2  ≤  d X) (hmono : Monotone d)
    (ho : ∀ δ : ℝ, 0  <  δ → ∃ Y : ℕ, ∀ X : ℕ, Y  ≤  X →
      (d X:ℝ)  ≤  δ*Real.sqrt (blockClock X:ℝ))
    (ε : ℝ) (hε : 0  <  ε) :
    ∃ Y : ℕ, ∀ r N X : ℕ, N%2=1 → Y  ≤  X →
      ((variableMissing d m r N X).card:ℝ)/(X:ℝ)  <  ε := by
  obtain ⟨δ,hδ,H0,hbound⟩ := growing_dyadic_epsilon m (ε/2) (by positivity)
  obtain ⟨Y0,hy⟩ := ho (δ/2) (by positivity)
  obtain ⟨T,hT⟩ := exists_nat_gt (max (1:ℝ) (2/ε))
  have hTε : 2/ε  <  (T:ℝ) := (le_max_right _ _).trans_lt hT
  let Z := H0+T+1
  refine ⟨max Y0 (2^(2*(2*Z))),?_⟩
  intro r N X hN hX
  have hX0 : Y0  ≤  X := (le_max_left _ _).trans hX
  have hX1 : (2:ℕ)^(2*(2*Z))  ≤  X := (le_max_right _ _).trans hX
  have hXpos : 0  <  X := (show 0  <  (2:ℕ)^(2*(2*Z)) by positivity).trans_le hX1
  let H := blockClock X/2
  have hZ : Z  ≤  H := by
    have h := blockClock_ge (2*Z) X hX1
    dsimp [H]
    omega
  have hH0 : H0  ≤  H := by dsimp [Z] at hZ;omega
  have hHpos : 0  <  H := by dsimp [Z] at hZ;omega
  have hHX : H  ≤  blockClock X := by dsimp [H];omega
  have h4 : blockClock X  ≤  4*H := by dsimp [H] at *;omega
  have hr4 : (blockClock X:ℝ)  ≤  4*(H:ℝ) := by exact_mod_cast h4
  have hs4 : Real.sqrt (blockClock X:ℝ)  ≤  2*Real.sqrt (H:ℝ) := by
    calc
      _  ≤  Real.sqrt (4*(H:ℝ)) := Real.sqrt_le_sqrt hr4
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hdX : (d X:ℝ)  ≤  δ*Real.sqrt (H:ℝ) := by
    have h := hy X hX0
    have h' := mul_le_mul_of_nonneg_left hs4 (show 0 ≤ δ/2 by positivity)
    linarith
  let P := (2:ℕ)^(2*H)
  have hP : P  ≤  X := by
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 2*H ≤ 2*blockClock X by omega)).trans
      (blockClock_spec X hXpos).1
  have hP2 : P*P  ≤  X := by
    have h : 2*H+2*H  ≤  2*blockClock X := by dsimp [H];omega
    dsimp [P]
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) h).trans (blockClock_spec X hXpos).1
  have hPpos : 0  <  P := by dsimp [P];positivity
  have hT_P : T  ≤  P := by
    have h := le_two_pow (2*H)
    dsimp [P]
    dsimp [Z] at hZ
    omega
  have hs := hbound (d X) H r N X (hd X) hN hH0 hP hdX
  let A := missing (d X) m H r N X
  have hsub : variableMissing d m r N X ⊆ A ∪ Finset.range P := by
    intro i hi
    obtain ⟨hir,hbad⟩ := Finset.mem_filter.mp hi
    by_contra hn
    have hnA : i ∉ A := fun h => hn (Finset.mem_union_left _ h)
    have hnP : i ∉ Finset.range P := fun h => hn (Finset.mem_union_right _ h)
    have hPi : P  ≤  i := by by_contra h;exact hnP (Finset.mem_range.mpr (by omega))
    have hready : ClockReady (d X) (m+H) (grade m r N i) := by
      by_contra hh
      exact hnA (Finset.mem_filter.mpr ⟨hir,hh⟩)
    have hdi : d i  ≤  d X := hmono (by have := Finset.mem_range.mp hir;omega)
    exact hbad (clockReady_mono _ _ _ _ _ hdi (by have := blockClock_ge H i hPi;omega) hready)
  have hc : (variableMissing d m r N X).card  ≤  A.card+P := by
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le A (Finset.range P))
    simpa using h
  have hcR : ((variableMissing d m r N X).card:ℝ)  ≤  (A.card:ℝ)+(P:ℝ) := by exact_mod_cast hc
  have hXR : (0:ℝ) < X := by exact_mod_cast hXpos
  have hPR : (0:ℝ) < P := by exact_mod_cast hPpos
  have hP2R : (P:ℝ)*(P:ℝ) ≤ (X:ℝ) := by exact_mod_cast hP2
  have hTPR : (T:ℝ) ≤ (P:ℝ) := by exact_mod_cast hT_P
  have hsmall : (P:ℝ)/(X:ℝ) < ε/2 := by
    have he := (div_lt_iff₀ hε).mp hTε
    have hh : (2:ℝ) < (P:ℝ)*ε := by nlinarith [mul_le_mul_of_nonneg_right hTPR hε.le]
    have hhh := mul_lt_mul_of_pos_left hh hPR
    apply (div_lt_iff₀ hXR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hP2R hε.le]
  have hsum := div_le_div_of_nonneg_right hcR hXR.le
  rw [add_div] at hsum
  change (A.card:ℝ)/(X:ℝ) < ε/2 at hs
  linarith

theorem blockClock_affine_le (r A i K : ℕ) (hi : 0  <  i)
    (hK : r+A  ≤  (2:ℕ)^(2*K)) (hA : 0  <  A) :
    blockClock (r+A*i)  ≤  blockClock i+K := by
  have hit : i  ≤  r+A*i := by
    have h := Nat.mul_le_mul_right i (show 1  ≤  A by omega)
    simp only [one_mul] at h
    omega
  have htpos : 0  <  r+A*i := hi.trans_le hit
  have hti : r+A*i  ≤  (r+A)*i := by
    have hr := Nat.mul_le_mul_left r (show 1 ≤ i by omega)
    rw [mul_one] at hr
    rw [Nat.add_mul]
    omega
  have hu := (blockClock_spec i hi).2
  have hlt : r+A*i  <  (2:ℕ)^(2*(blockClock i+K+1)) := by
    calc
      _  ≤  (r+A)*i := hti
      _  ≤  (2:ℕ)^(2*K)*i := Nat.mul_le_mul_right _ hK
      _  <  (2:ℕ)^(2*K)*2^(2*(blockClock i+1)) := Nat.mul_lt_mul_of_pos_left hu (by positivity)
      _ = _ := by rw [←pow_add];congr 1;omega
  by_contra hn
  have he : 2*(blockClock i+K+1)  ≤  2*blockClock (r+A*i) := by omega
  have hl := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) he
  have hb := (blockClock_spec (r+A*i) htpos).1
  omega

theorem little_o_affine (d : ℕ→ℕ) (r A : ℕ) (hA : 0  <  A)
    (ho : ∀ δ : ℝ, 0  <  δ → ∃ Y : ℕ, ∀ X : ℕ, Y  ≤  X →
      (d X:ℝ)  ≤  δ*Real.sqrt (blockClock X:ℝ)) :
    ∀ δ : ℝ, 0  <  δ → ∃ Y : ℕ, ∀ i : ℕ, Y  ≤  i →
      (d (r+A*i):ℝ)  ≤  δ*Real.sqrt (blockClock i:ℝ) := by
  intro δ hδ
  obtain ⟨Y0,hy⟩ := ho (δ/2) (by positivity)
  let K := r+A+1
  have hK : r+A  ≤  (2:ℕ)^(2*K) := by
    have h := le_two_pow (2*K)
    dsimp [K] at *
    omega
  refine ⟨max Y0 (2^(2*K)),?_⟩
  intro i hi
  have h0 : Y0  ≤  i := (le_max_left _ _).trans hi
  have h1 : (2:ℕ)^(2*K)  ≤  i := (le_max_right _ _).trans hi
  have hip : 0 < i := (show 0 < (2:ℕ)^(2*K) by positivity).trans_le h1
  have hit : i ≤ r+A*i := by
    have h := Nat.mul_le_mul_right i (show 1 ≤ A by omega)
    simp only [one_mul] at h
    omega
  have hiK := blockClock_ge K i h1
  have hc := blockClock_affine_le r A i K hip hK hA
  have h4 : blockClock (r+A*i)  ≤  4*blockClock i := by omega
  have h4R : (blockClock (r+A*i):ℝ)  ≤  4*(blockClock i:ℝ) := by exact_mod_cast h4
  have hs : Real.sqrt (blockClock (r+A*i):ℝ)  ≤  2*Real.sqrt (blockClock i:ℝ) := by
    calc
      _  ≤  Real.sqrt (4*(blockClock i:ℝ)) := Real.sqrt_le_sqrt h4R
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)];norm_num
  have h := hy (r+A*i) (h0.trans hit)
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ δ/2 by positivity)
  linarith

def gradeMissing (d : ℕ→ℕ) (m r N X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i =>
    ¬ ClockReady (d (grade m r N i)) (m+blockClock (grade m r N i)) (grade m r N i))

/-- One actual (grade-dependent) shrinking schedule, and a clock
bound measured in the grade itself, on every fixed congruence.
No shared donor, original cutoff, or all-grade claim. -/
theorem density_one_grade_variable (d : ℕ→ℕ) (m r N : ℕ) (hN : N%2=1)
    (hd : ∀ X, 2 ≤ d X) (hmono : Monotone d)
    (ho : ∀ δ : ℝ, 0 < δ → ∃ Y : ℕ, ∀ X : ℕ, Y ≤ X →
      (d X:ℝ)  ≤  δ*Real.sqrt (blockClock X:ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, ∀ X : ℕ, Y ≤ X → ((gradeMissing d m r N X).card:ℝ)/(X:ℝ) < ε := by
  let A := (2:ℕ)^m*N
  have hA : 0 < A := Nat.mul_pos (by positivity) (by omega)
  let D := fun i : ℕ => d (r+A*i)
  have hD : Monotone D := by
    intro i j hij
    exact hmono (Nat.add_le_add_left (Nat.mul_le_mul_left A hij) r)
  have hoD : ∀ δ : ℝ, 0 < δ → ∃ Y : ℕ, ∀ i : ℕ, Y ≤ i →
      (D i:ℝ) ≤ δ*Real.sqrt (blockClock i:ℝ) := little_o_affine d r A hA ho
  obtain ⟨Y,hY⟩ := density_one_variable D m (fun i => hd _) hD hoD ε hε
  refine ⟨Y,?_⟩
  intro X hX
  have hsub : gradeMissing d m r N X ⊆ variableMissing D m r N X := by
    intro i hi
    obtain ⟨hir,hbad⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hir,?_⟩
    intro h
    have hit : i ≤ grade m r N i := by
      have hh := Nat.mul_le_mul_right i (show 1 ≤ A by omega)
      simp only [one_mul] at hh
      change i ≤ r+A*i
      omega
    have hclock : blockClock i ≤ blockClock (grade m r N i) := by
      by_cases hip : 0 < i
      · exact blockClock_ge (blockClock i) _ ((blockClock_spec i hip).1.trans hit)
      · have he : i=0 := by omega
        simp [he,blockClock]
    exact hbad (clockReady_mono _ _ _ _ _ (by rfl) (by omega) h)
  have hc := Finset.card_le_card hsub
  have hcR : ((gradeMissing d m r N X).card:ℝ) ≤ (variableMissing D m r N X).card := by exact_mod_cast hc
  exact (div_le_div_of_nonneg_right hcR (by positivity)).trans_lt (hY r N X hN hX)

#print axioms clockReady_mono
#print axioms density_one_variable
#print axioms little_o_affine
#print axioms density_one_grade_variable
end
end CollatzConjecture.PurePreparedDensityPointwiseClockNow
