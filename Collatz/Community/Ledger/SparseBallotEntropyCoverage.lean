import Collatz.Community.Ledger.SparseBallotAntiConcentration

/-! Typical-word estimates for the biased measure on finite parity words. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators

namespace Walk

noncomputable def exponentialMoment (w : Walk) (t : ℝ) : ℝ :=
  (1-w.p)*Real.exp (t*w.left)+w.p*Real.exp (t*w.right)

theorem exponentialMoment_nonneg (w : Walk) (t : ℝ) : 0 ≤ w.exponentialMoment t := by
  unfold exponentialMoment
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr w.p_le_one) (Real.exp_nonneg _))
    (mul_nonneg w.p_nonneg (Real.exp_nonneg _))

theorem exponentialMoment_power (w : Walk) (t : ℝ) (n : ℕ) :
    (∑ s ∈ words n, w.weight s*Real.exp (t*w.displacement s))=(w.exponentialMoment t)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have insertBit (b : Bool) :
        (∑ s ∈ words n, w.weight (b::s)*Real.exp (t*w.displacement (b::s)))=
          (w.bitWeight b*Real.exp (t*w.step b))*(w.exponentialMoment t)^n := by
      rw [←ih,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w.weight_cons,w.displacement_cons,mul_add,Real.exp_add]
      ring
    rw [sum_words_succ,insertBit,insertBit,pow_succ]
    change (1-w.p)*Real.exp (t*w.left)*(w.exponentialMoment t)^n+
      w.p*Real.exp (t*w.right)*(w.exponentialMoment t)^n =
      (w.exponentialMoment t)^n*w.exponentialMoment t
    rw [exponentialMoment]
    ring

private theorem centered_moment_bound (w : Walk) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    w.exponentialMoment t ≤ Real.exp (t^2) := by
  have q0 : 0 ≤ 1-w.p := sub_nonneg.mpr w.p_le_one
  have localBound {x : ℝ} (h : |x| ≤ 1) : Real.exp (t*x) ≤ 1+t*x+(t*x)^2 := by
    have absBound : |t*x| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg t0]
      exact (mul_le_mul_of_nonneg_left h t0).trans (by simpa using t1)
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le absBound)).2
    linarith
  have moment := add_le_add
    (mul_le_mul_of_nonneg_left (localBound w.left_bound) q0)
    (mul_le_mul_of_nonneg_left (localBound w.right_bound) w.p_nonneg)
  have lo2 : w.left^2 ≤ 1 := by
    rw [←sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) w.left_bound 2
  have hi2 : w.right^2 ≤ 1 := by
    rw [←sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) w.right_bound 2
  have V : w.variance ≤ 1 := by
    unfold variance
    have a := add_le_add (mul_le_mul_of_nonneg_left lo2 q0)
      (mul_le_mul_of_nonneg_left hi2 w.p_nonneg)
    linarith
  have expand :
      (1-w.p)*(1+t*w.left+(t*w.left)^2)+w.p*(1+t*w.right+(t*w.right)^2)=
      1+t^2*w.variance := by
    unfold variance
    linear_combination t*w.centered
  have compare := mul_le_mul_of_nonneg_left V (show 0 ≤ t^2 by positivity)
  rw [expand] at moment
  apply moment.trans
  linarith [Real.add_one_le_exp (t^2)]

private theorem mass_large_onesided (w : Walk) (n : ℕ) {δ t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    w.mass n (fun s => δ*(n:ℝ) ≤ w.displacement s) ≤ (Real.exp (t^2-δ*t))^n := by
  classical
  unfold mass
  calc
    _ ≤ ∑ s ∈ words n, Real.exp ((n:ℝ)*(-δ*t))*(w.weight s*Real.exp (t*w.displacement s)) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases good : δ*(n:ℝ) ≤ w.displacement s
      · rw [ite_eq_left good]
        have h : 0 ≤ (n:ℝ)*(-δ*t)+t*w.displacement s := by
          have a := mul_le_mul_of_nonneg_left good t0
          linarith
        have ex := Real.one_le_exp_iff.mpr h
        calc
          _ ≤ w.weight s*Real.exp ((n:ℝ)*(-δ*t)+t*w.displacement s) :=
            le_mul_of_one_le_right (w.weight_nonneg s) ex
          _ = _ := by rw [Real.exp_add]; ring
      · rw [ite_eq_right good]
        exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (w.weight_nonneg s) (Real.exp_nonneg _))
    _ = (Real.exp (-δ*t)*w.exponentialMoment t)^n := by
      rw [←Finset.mul_sum,w.exponentialMoment_power,Real.exp_nat_mul,mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) (w.exponentialMoment_nonneg _))
      rw [show t^2-δ*t=(-δ*t)+t^2 by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (w.centered_moment_bound t0 t1) (Real.exp_nonneg _)

/-- Exponentially small mass outside any fixed-width linear band around the mean. -/
theorem mass_deviation (w : Walk) {δ : ℝ} (positive : 0 < δ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      w.mass n (fun s => δ*(n:ℝ) < |w.displacement s|) ≤ 2*q^n := by
  let t := min 1 (δ/2)
  have tpos : 0 < t := lt_min (by norm_num) (by positivity)
  have t1 : t ≤ 1 := min_le_left _ _
  have thalf : t ≤ δ/2 := min_le_right _ _
  let q := Real.exp (t^2-δ*t)
  have bad : t^2-δ*t < 0 := by
    have h := mul_lt_mul_of_pos_left (show t < δ by linarith) tpos
    nlinarith
  refine ⟨q,Real.exp_pos _,Real.exp_lt_one_iff.mpr bad,?_⟩
  intro n
  have left := w.mass_large_onesided n tpos.le t1 (δ := δ)
  have right := w.reversed.mass_large_onesided n tpos.le t1 (δ := δ)
  have union : w.mass n (fun s => δ*(n:ℝ) < |w.displacement s|) ≤ 
      w.mass n (fun s => δ*(n:ℝ) ≤ w.displacement s)+
        w.reversed.mass n (fun s => δ*(n:ℝ) ≤ w.reversed.displacement s) := by
    classical
    rw [w.mass_reversedWalk]
    unfold mass
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    dsimp only
    simp only [w.displacement_reversedWalk]
    by_cases l : δ*(n:ℝ) ≤ w.displacement s
    · rw [ite_eq_left l]
      by_cases r : δ*(n:ℝ) ≤ -w.displacement s
      · rw [ite_eq_left r]
        split_ifs <;> linarith [w.weight_nonneg s]
      · rw [ite_eq_right r,add_zero]
        split_ifs <;> linarith [w.weight_nonneg s]
    · rw [ite_eq_right l]
      by_cases r : δ*(n:ℝ) ≤ -w.displacement s
      · rw [ite_eq_left r,zero_add]
        split_ifs <;> linarith [w.weight_nonneg s]
      · have both : |w.displacement s| ≤ δ*(n:ℝ) := abs_le.mpr ⟨by linarith,le_of_not_ge l⟩
        rw [ite_eq_right r,ite_eq_right (not_lt.mpr both)]
        norm_num
  exact union.trans (by
    have both := add_le_add left right
    simpa only [q,two_mul] using both)

end Walk

noncomputable def prefixMass (W : Finset (List Bool)) : ℝ :=
  ∑ s ∈ W, originalWalk.weight s

theorem prefixMass_nonneg (W : Finset (List Bool)) : 0 ≤ prefixMass W :=
  Finset.sum_nonneg (fun s _ => originalWalk.weight_nonneg s)

theorem prefixMass_mono {W V : Finset (List Bool)} (sub : W ⊆ V) : prefixMass W ≤ prefixMass V :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => originalWalk.weight_nonneg s)

theorem prefixMass_words (n : ℕ) : prefixMass (words n)=1 := by
  classical
  simpa [prefixMass,Walk.mass] using originalWalk.mass_true n

noncomputable def typicalWords (δ : ℝ) (n : ℕ) : Finset (List Bool) :=
  eventWords n (fun s => |originalWalk.displacement s| ≤ δ*(n:ℝ))

noncomputable def exceptionalWords (δ : ℝ) (n : ℕ) : Finset (List Bool) :=
  eventWords n (fun s => δ*(n:ℝ) < |originalWalk.displacement s|)

@[simp] theorem mem_typicalWords {δ : ℝ} {n : ℕ} {s : List Bool} :
    s ∈ typicalWords δ n ↔ s.length=n ∧ |originalWalk.displacement s| ≤ δ*(n:ℝ) := by
  simp [typicalWords]

@[simp] theorem mem_exceptionalWords {δ : ℝ} {n : ℕ} {s : List Bool} :
    s ∈ exceptionalWords δ n ↔ s.length=n ∧ δ*(n:ℝ) < |originalWalk.displacement s| := by
  simp [exceptionalWords]

theorem exceptionalWords_weight {δ : ℝ} (positive : 0 < δ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ, prefixMass (exceptionalWords δ n) ≤ 2*q^n := by
  obtain ⟨q,qp,qr,bound⟩ := originalWalk.mass_deviation positive
  refine ⟨q,qp,qr,?_⟩
  intro n
  unfold prefixMass exceptionalWords
  rw [←originalWalk.mass_eventWords]
  exact bound n

noncomputable def upperWeight (δ : ℝ) : ℝ :=
  Real.exp (rate oddsBias*δ)/growth oddsBias

noncomputable def typicalRate (δ : ℝ) : ℝ :=
  growth oddsBias*Real.exp (rate oddsBias*δ)

theorem typical_weight_bounds {δ : ℝ} {n : ℕ} {s : List Bool} (hs : s ∈ typicalWords δ n) :
    1/(typicalRate δ)^n ≤ originalWalk.weight s ∧ originalWalk.weight s ≤ (upperWeight δ)^n := by
  obtain ⟨len,exactHeight⟩ := mem_typicalWords.mp hs
  have h := abs_le.mp exactHeight
  have ratep := rate_pos oddsBias_half oddsBias_lt_one
  have growthp := zero_lt_one.trans (growth_gt_one oddsBias_pos oddsBias_lt_one)
  have factor := weight_times_growth oddsBias oddsBias_pos oddsBias_lt_one s
  change originalWalk.weight s*growth oddsBias^s.length=Real.exp (rate oddsBias*originalWalk.displacement s) at factor
  rw [len] at factor
  constructor
  · have expo : Real.exp ((n:ℝ)*(-(rate oddsBias*δ))) ≤ 
        Real.exp (rate oddsBias*originalWalk.displacement s) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left h.1 ratep.le
      nlinarith
    rw [←factor,Real.exp_nat_mul,Real.exp_neg] at expo
    rw [typicalRate,mul_pow,mul_comm (growth oddsBias^n),←div_div,one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [inv_pow] using expo)
  · have expo : Real.exp (rate oddsBias*originalWalk.displacement s) ≤ 
        Real.exp ((n:ℝ)*(rate oddsBias*δ)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left h.2 ratep.le
      nlinarith
    rw [←factor,Real.exp_nat_mul] at expo
    rw [upperWeight,div_pow,le_div_iff₀ (by positivity)]
    exact expo

theorem typicalWords_card (δ : ℝ) (n : ℕ) :
    ((typicalWords δ n).card:ℝ) ≤ (typicalRate δ)^n := by
  have wp : 0 < typicalRate δ := by
    unfold typicalRate growth
    positivity
  have subset : typicalWords δ n ⊆ words n :=
    fun s hs => mem_words.mpr (mem_typicalWords.mp hs).1
  have mass1 := (prefixMass_mono subset).trans (le_of_eq (prefixMass_words n))
  have count := (Finset.sum_le_sum (s := typicalWords δ n) (fun s hs => (typical_weight_bounds hs).1)).trans mass1
  rw [Finset.sum_const,nsmul_eq_mul,mul_one_div] at count
  exact (div_le_iff₀ (by positivity)).mp count |>.trans_eq (one_mul _)

/-- Any small family of length-n words has little biased mass. -/
theorem prefixMass_upper (δ : ℝ) (n : ℕ) {W : Finset (List Bool)} (inside : W ⊆ words n) :
    prefixMass W ≤ prefixMass (exceptionalWords δ n)+((W.card:ℝ)*(upperWeight δ)^n) := by
  classical
  have weight0 : 0 ≤ (upperWeight δ)^n := by unfold upperWeight growth; positivity
  have point (s : List Bool) (hs : s ∈ W) :
      originalWalk.weight s ≤ 
        (if s ∈ exceptionalWords δ n then originalWalk.weight s else 0)+(upperWeight δ)^n := by
    have hl := mem_words.mp (inside hs)
    by_cases bad : s ∈ exceptionalWords δ n
    · rw [ite_eq_left bad]
      exact le_add_of_nonneg_right weight0
    · rw [ite_eq_right bad,zero_add]
      have good : s ∈ typicalWords δ n := mem_typicalWords.mpr
        ⟨hl,le_of_not_gt (fun h => bad (mem_exceptionalWords.mpr ⟨hl,h⟩))⟩
      exact (typical_weight_bounds good).2
  unfold prefixMass
  apply (Finset.sum_le_sum point).trans
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun s hs => (Finset.mem_filter.mp hs).2
  · exact fun s _ _ => originalWalk.weight_nonneg s

#print axioms Walk.mass_deviation
#print axioms typicalWords_card
#print axioms prefixMass_upper

end CollatzConjecture.SparseBallot

/-! Exact projection between source-prefix sets and parent-residue sets on the original registry. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators
open TriplingMersenneSupport (paperRequests S)
open TriplingOneFamilySparseRequests
open FullHorizonOccupancy (Live)

set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
attribute [local irreducible] TriplingMersenneSupport.paperRequests

private noncomputable def registryRows : Finset RequestRay := paperRequests.toFinset

private def populationParameter (r : RequestRay) (B : ℕ) : ℕ :=
  (B-r.parentBase)/r.parentStride

private def populationSource (r : RequestRay) (B : ℕ) : ℕ :=
  source r (populationParameter r B)

private noncomputable def rowPopulation (r : RequestRay) (Y : ℕ) : Finset ℕ := by
  classical
  exact (sparseParents Y).filter (fun B =>
    parent r (populationParameter r B)=B ∧ Live (populationSource r B))

private theorem mem_rowPopulation {r : RequestRay} {Y B : ℕ} :
    B ∈ rowPopulation r Y ↔ B ∈ sparseParents Y ∧
      parent r (populationParameter r B)=B ∧ Live (populationSource r B) := by
  classical
  exact Finset.mem_filter

private theorem parent_stride_pos {r : RequestRay} (hr : r∈paperRequests) : 0 < r.parentStride := by
  have bounds := SparseShare.paper_row_bounds hr
  have one := bounds.2.1
  have two := bounds.2.2.1
  omega

private theorem parameter_parent {r : RequestRay} (hr : r∈paperRequests) (t : ℕ) :
    populationParameter r (parent r t)=t := by
  unfold populationParameter
  change (r.parentBase+r.parentStride*t-r.parentBase)/r.parentStride=t
  rw [Nat.add_sub_cancel_left,Nat.mul_comm,Nat.mul_div_cancel t (parent_stride_pos hr)]

private theorem original_population_covered (Y : ℕ) :
    sparseParents Y ⊆ registryRows.biUnion (fun r => rowPopulation r Y) := by
  classical
  intro B hB
  have s : S B := (mem_sparseParents.mp hB).2.2
  have exactFlag : sparse Nat.size paperRequests B=true := s
  have data := SparseShare.sparse_data B exactFlag
  obtain ⟨_,t,r,_,row,atB,drop⟩ := data
  have hr := List.mem_of_getElem? row
  have positive : 0 < source r t := by
    have base := (SparseShare.paper_row_bounds hr).1
    change 0 < r.sourceBase+r.sourceStride*t
    omega
  have live := (FullHorizonOccupancy.live_iff_drops positive).mpr drop
  have eq : populationParameter r B=t := by rw [←atB,parameter_parent hr]
  exact Finset.mem_biUnion.mpr ⟨r,List.mem_toFinset.mpr hr,
    mem_rowPopulation.mpr ⟨hB,by rwa [eq],by simpa only [populationSource,eq] using live⟩⟩

private theorem source_population_cap {r : RequestRay} (hr : r∈paperRequests) {Y B : ℕ}
    (Ylo : 51208120046 ≤ Y) (hB : B∈rowPopulation r Y) : 1 ≤ populationSource r B ∧ populationSource r B ≤ 5*Y := by
  obtain ⟨hS,eq,live⟩ := mem_rowPopulation.mp hB
  have pays := (mem_sparseParents.mp hS).2.1
  let t := populationParameter r B
  have base := (SparseShare.paper_row_bounds hr).1
  have maxBase := (SparseShare.paper_row_bounds hr).2.2.2
  have ratio := (SparseShare.paper_row_bounds hr).2.2.1
  have slopeLe : 27*(r.sourceStride*t) ≤ 128*(r.parentStride*t) := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right t ratio
  change r.parentBase+r.parentStride*t=B at eq
  change 1 ≤ r.sourceBase+r.sourceStride*t ∧ r.sourceBase+r.sourceStride*t ≤ 5*Y
  omega

private theorem source_population_inj {r : RequestRay} (hr : r∈paperRequests) (Y : ℕ) :
    Set.InjOn (populationSource r) ↑(rowPopulation r Y) := by
  intro B hB D hD same
  have srcp := (SparseShare.paper_row_bounds hr).2.1
  change r.sourceBase+r.sourceStride*populationParameter r B=r.sourceBase+r.sourceStride*populationParameter r D at same
  have param := Nat.eq_of_mul_eq_mul_left srcp (Nat.add_left_cancel same)
  have b := (mem_rowPopulation.mp hB).2.1
  have d := (mem_rowPopulation.mp hD).2.1
  rw [param,d] at b
  exact b.symm

private def sourceParity (r : RequestRay) (k B : ℕ) : List Bool :=
  shortcutWord k (populationSource r B)

private def twoFactor (d V : ℕ) : Prop :=
  ∃ e ≤ V, ∃ m : ℕ, Odd m ∧ d=2^e*m

private theorem factor_bound :
    ∃ V : ℕ, ∀ r∈paperRequests, twoFactor r.parentStride V ∧ twoFactor r.sourceStride V := by
  classical
  have par (r : RequestRay) (hr : r∈paperRequests) :
      ∃ e m : ℕ, Odd m ∧ r.parentStride=2^e*m :=
    Nat.exists_eq_two_pow_mul_odd (parent_stride_pos hr).ne'
  have src (r : RequestRay) (hr : r∈paperRequests) :
      ∃ e m : ℕ, Odd m ∧ r.sourceStride=2^e*m :=
    Nat.exists_eq_two_pow_mul_odd (SparseShare.paper_row_bounds hr).2.1.ne'
  choose! ep mp hop hpp using par
  choose! es ms hos hps using src
  let u := fun r : RequestRay => max (ep r) (es r)
  let V := registryRows.sup u
  refine ⟨V,?_⟩
  intro r hr
  have bound : u r ≤ V := Finset.le_sup (f:=u) (List.mem_toFinset.mpr hr)
  exact ⟨⟨ep r,(le_max_left _ _).trans bound,mp r,hop r hr,hpp r hr⟩,
    ⟨es r,(le_max_right _ _).trans bound,ms r,hos r hr,hps r hr⟩⟩

private theorem affine_prefix_cancel {a d t u h k V : ℕ} (depth : V+k ≤ h)
    (hd : twoFactor d V) (compare : a+d*t ≡ a+d*u [MOD 2^h]) :
    t ≡ u [MOD 2^k] := by
  obtain ⟨e,ele,m,odd,shape⟩ := hd
  have eg : e+k ≤ h := by omega
  have reduced := compare.of_dvd (Nat.pow_dvd_pow 2 eg)
  have c := Nat.ModEq.add_left_cancel' a reduced
  rw [shape,pow_add,mul_assoc,mul_assoc] at c
  have oddPart := Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^e≠0) c
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr odd).pow_left k) oddPart

private theorem same_residue_source_word {r : RequestRay} {Y h V B D : ℕ}
    (hV : V ≤ h) (fac : twoFactor r.parentStride V)
    (hB : B∈rowPopulation r Y) (hD : D∈rowPopulation r Y)
    (eq : B%2^h=D%2^h) :
    sourceParity r (h-V) B=sourceParity r (h-V) D := by
  have pair : parent r (populationParameter r B) ≡ parent r (populationParameter r D) [MOD 2^h] := by
    rw [(mem_rowPopulation.mp hB).2.1,(mem_rowPopulation.mp hD).2.1]
    exact eq
  change r.parentBase+r.parentStride*populationParameter r B ≡
    r.parentBase+r.parentStride*populationParameter r D [MOD 2^h] at pair
  have t := affine_prefix_cancel (show V+(h-V) ≤ h by omega) fac pair
  apply (shortcutWord_eq_iff (h-V) _ _).mpr
  change r.sourceBase+r.sourceStride*populationParameter r B ≡
    r.sourceBase+r.sourceStride*populationParameter r D [MOD 2^(h-V)]
  exact (t.mul_left r.sourceStride).add_left _

private theorem same_source_word_residue {r : RequestRay} {Y h V B D : ℕ}
    (fac : twoFactor r.sourceStride V)
    (hB : B∈rowPopulation r Y) (hD : D∈rowPopulation r Y)
    (eq : sourceParity r (h+V) B=sourceParity r (h+V) D) :
    B%2^h=D%2^h := by
  have sourceEq := (shortcutWord_eq_iff (h+V) _ _).mp eq
  change r.sourceBase+r.sourceStride*populationParameter r B ≡
    r.sourceBase+r.sourceStride*populationParameter r D [MOD 2^(h+V)] at sourceEq
  have t := affine_prefix_cancel (show V+h ≤ h+V by omega) fac sourceEq
  have p : parent r (populationParameter r B) ≡ parent r (populationParameter r D) [MOD 2^h] :=
    (t.mul_left r.parentStride).add_left _
  rwa [(mem_rowPopulation.mp hB).2.1,(mem_rowPopulation.mp hD).2.1] at p

private noncomputable def rowWords (r : RequestRay) (Y k : ℕ) (W : Finset (List Bool)) : Finset ℕ :=
  (rowPopulation r Y).filter (fun B => sourceParity r k B∈W)

private theorem rowWords_upper :
    ∃ C > 0, ∀ r∈paperRequests, ∀ (Y k : ℕ) (W : Finset (List Bool)),
      51208120046 ≤ Y → W ⊆ words k →
      ((rowWords r Y k W).card:ℝ) ≤ ((W.card:ℝ)*lowShellBound k)+
        C*((k:ℝ)+1)*prefixMass W*countScale (Nat.log2 (5*Y)) := by
  obtain ⟨C,Cp,old⟩ := liveWithPrefix_upper
  refine ⟨C,Cp,?_⟩
  intro r hr Y k W Ylo sub
  classical
  have applyInj : (rowWords r Y k W).card ≤ (W.biUnion (liveWithPrefix (5*Y))).card := by
    apply Finset.card_le_card_of_injOn (populationSource r)
    · intro B hB
      obtain ⟨population,word⟩ := Finset.mem_filter.mp hB
      have live := (mem_rowPopulation.mp population).2.2
      have bound := source_population_cap hr Ylo population
      refine Finset.mem_biUnion.mpr ⟨sourceParity r k B,word,?_⟩
      apply mem_liveWithPrefix.mpr
      refine ⟨bound.1,bound.2,live,?_⟩
      change shortcutWord (shortcutWord k (populationSource r B)).length (populationSource r B)=_
      rw [shortcutWord_length]
      rfl
    · exact (source_population_inj hr Y).mono (Finset.filter_subset _ _)
  have massNat := applyInj.trans (Finset.card_biUnion_le (s:=W) (t:=liveWithPrefix (5*Y)))
  have cast : ((rowWords r Y k W).card:ℝ) ≤ ∑ w∈W, ((liveWithPrefix (5*Y) w).card:ℝ) := by
    exact_mod_cast massNat
  apply cast.trans
  have one (w : List Bool) (hw : w∈W) :
      ((liveWithPrefix (5*Y) w).card:ℝ) ≤ 
        (lowShellBound k:ℝ)+C*((k:ℝ)+1)*originalWalk.weight w*countScale (5*Y).log2 := by
    have l := mem_words.mp (sub hw)
    simpa only [l] using old (5*Y) w
  apply (Finset.sum_le_sum one).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,prefixMass]
  simp only [←Finset.mul_sum,←Finset.sum_mul,mul_assoc]
  exact le_of_eq (by ring)

private theorem row_cover_words {r : RequestRay} {Y h V : ℕ} {A : Finset ℕ} (hV : V ≤ h)
    (fac : twoFactor r.parentStride V) :
    ∃ W ⊆ words (h-V), W.card ≤ A.card ∧
      (sparseCover Y h A).filter (fun B => B∈rowPopulation r Y) ⊆
        rowWords r Y (h-V) W := by
  classical
  let Bset := (sparseCover Y h A).filter (fun B => B∈rowPopulation r Y)
  let k := h-V
  let W := Bset.image (sourceParity r k)
  have word (w : List Bool) (hw : w∈W) : ∃ B∈Bset, sourceParity r k B=w := Finset.mem_image.mp hw
  choose! chooseB inB wordEq using word
  have chooseA (w : List Bool) (hw : w∈W) : ∃ a ∈ A, chooseB w%2^h=a%2^h := by
    obtain ⟨Bmem,_⟩ := Finset.mem_filter.mp (inB w hw)
    obtain ⟨a,ha,ins⟩ := Finset.mem_biUnion.mp Bmem
    exact ⟨a,ha,(mem_sparseClass.mp ins).2⟩
  choose! center inA res using chooseA
  have card : W.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn center inA
    intro u hu v hv e
    have middle : center u%2^h=center v%2^h := congrArg (·%2^h) e
    have br := (res u hu).trans (middle.trans (res v hv).symm)
    have eq := same_residue_source_word hV fac
      (Finset.mem_filter.mp (inB u hu)).2 (Finset.mem_filter.mp (inB v hv)).2 br
    exact (wordEq u hu).symm.trans (eq.trans (wordEq v hv))
  refine ⟨W,?_,card,?_⟩
  · intro u hu
    rw [←wordEq u hu]
    exact mem_words.mpr (shortcutWord_length _ _)
  · intro B hB
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).2,Finset.mem_image_of_mem _ hB⟩

private noncomputable def rowTypicalResidues (r : RequestRay) (Y h k : ℕ) (δ : ℝ) : Finset ℕ :=
  (rowWords r Y k (typicalWords δ k)).image (fun B => B%2^h)

private theorem rowTypicalResidues_card {r : RequestRay} {Y h V : ℕ} (δ : ℝ)
    (fac : twoFactor r.sourceStride V) :
    (rowTypicalResidues r Y h (h+V) δ).card ≤ (typicalWords δ (h+V)).card := by
  classical
  let A := rowTypicalResidues r Y h (h+V) δ
  have repres (a : ℕ) (ha : a∈A) : ∃ B∈rowWords r Y (h+V) (typicalWords δ (h+V)), B%2^h=a :=
    Finset.mem_image.mp ha
  choose! rep inWord residue using repres
  apply Finset.card_le_card_of_injOn (fun a => sourceParity r (h+V) (rep a))
  · intro a ha
    exact (Finset.mem_filter.mp (inWord a ha)).2
  · intro a ha b hb same
    change sourceParity r (h+V) (rep a)=sourceParity r (h+V) (rep b) at same
    have eq := same_source_word_residue fac (Finset.mem_filter.mp (inWord a ha)).1
      (Finset.mem_filter.mp (inWord b hb)).1 same
    rwa [residue a ha,residue b hb] at eq

/-- Both finite projection inequalities, on the literal original register. -/
theorem registry_entropy_counts :
    ∃ V R : ℕ, ∃ C > 0,
      (∀ (Y h : ℕ) (δ : ℝ) (A : Finset ℕ), 51208120046 ≤ Y → V ≤ h →
        let k := h-V
        ((sparseCover Y h A).card:ℝ) ≤ (R:ℝ)*
          (((A.card:ℝ)*lowShellBound k)+C*((k:ℝ)+1)*
            (prefixMass (exceptionalWords δ k)+(A.card:ℝ)*(upperWeight δ)^k)*
            countScale (Nat.log2 (5*Y)))) ∧
      (∀ (Y h : ℕ) (δ : ℝ), 51208120046 ≤ Y →
        let k := h+V
        ∃ A : Finset ℕ, A ⊆ Finset.range (2^h) ∧
          (A.card:ℝ) ≤ (R:ℝ)*(typicalRate δ)^k ∧
          (((sparseParents Y \ sparseCover Y h A).card):ℝ) ≤ (R:ℝ)*
            (((2:ℝ)^k*lowShellBound k)+C*((k:ℝ)+1)*
              prefixMass (exceptionalWords δ k)*countScale (Nat.log2 (5*Y)))) := by
  classical
  obtain ⟨V,fac⟩ := factor_bound
  obtain ⟨C,Cp,upper⟩ := rowWords_upper
  let R := registryRows.card
  refine ⟨V,R,C,Cp,?_,?_⟩
  · intro Y h δ A Ylo hV
    let k := h-V
    let P := sparseCover Y h A
    let chosen := fun r => P.filter (fun B => B∈rowPopulation r Y)
    let sc := countScale (Nat.log2 (5*Y))
    let mass := prefixMass (exceptionalWords δ k)
    let cap := (A.card:ℝ)*lowShellBound k+C*((k:ℝ)+1)*(mass+(A.card:ℝ)*(upperWeight δ)^k)*sc
    have sub : P ⊆ registryRows.biUnion chosen := by
      intro B hB
      obtain ⟨a,ha,hs⟩ := Finset.mem_biUnion.mp hB
      have sp := (mem_sparseClass.mp hs).1
      obtain ⟨r,hr,hrB⟩ := Finset.mem_biUnion.mp (original_population_covered Y sp)
      exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨hB,hrB⟩⟩
    have countBase : (P.card:ℝ) ≤ ∑ r∈registryRows, ((chosen r).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
    have per (r : RequestRay) (hr : r∈registryRows) : ((chosen r).card:ℝ) ≤ cap := by
      have mr : r∈paperRequests := List.mem_toFinset.mp hr
      obtain ⟨W,hw,card,det⟩ := row_cover_words (A:=A) (Y:=Y) hV (fac r mr).1
      have mapped : ((chosen r).card:ℝ) ≤ (rowWords r Y k W).card :=
        by exact_mod_cast Finset.card_le_card det
      apply mapped.trans
      apply (upper r mr Y k W Ylo hw).trans
      have cardR : (W.card:ℝ) ≤ A.card := by exact_mod_cast card
      have term₁ := mul_le_mul_of_nonneg_right cardR (show 0 ≤ (lowShellBound k:ℝ) by positivity)
      have pp : 0 ≤ (upperWeight δ)^k := by unfold upperWeight growth; positivity
      have wt := (prefixMass_upper δ k hw).trans
        (add_le_add (show mass ≤ mass from le_rfl) (mul_le_mul_of_nonneg_right cardR pp))
      have term₂ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left wt (show 0 ≤ C*((k:ℝ)+1) by positivity))
        (countScale_pos (Nat.log2 (5*Y))).le
      change _ ≤ (A.card:ℝ)*lowShellBound k+C*((k:ℝ)+1)*(mass+(A.card:ℝ)*(upperWeight δ)^k)*sc
      change C*((k:ℝ)+1)*prefixMass W*sc ≤ 
        C*((k:ℝ)+1)*(mass+(A.card:ℝ)*(upperWeight δ)^k)*sc at term₂
      linarith only [term₁,term₂]
    change (P.card:ℝ) ≤ (R:ℝ)*cap
    exact countBase.trans (by
      simpa only [Finset.sum_const,nsmul_eq_mul,R] using Finset.sum_le_sum per)
  · intro Y h δ Ylo
    let k := h+V
    let chosen := fun r => rowTypicalResidues r Y h k δ
    let A := registryRows.biUnion chosen
    let W := exceptionalWords δ k
    have ws : W ⊆ words k := fun w hw => mem_words.mpr (mem_exceptionalWords.mp hw).1
    refine ⟨A,?_,?_,?_⟩
    · intro a ha
      obtain ⟨r,hr,ar⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨B,hB,eq⟩ := Finset.mem_image.mp ar
      rw [←eq]
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · have card : (A.card:ℝ) ≤ ∑ r∈registryRows, ((chosen r).card:ℝ) :=
        by exact_mod_cast (Finset.card_biUnion_le (s:=registryRows) (t:=chosen))
      have per (r : RequestRay) (hr : r∈registryRows) : ((chosen r).card:ℝ) ≤ (typicalRate δ)^k := by
        have hr := List.mem_toFinset.mp hr
        have w := rowTypicalResidues_card (Y:=Y) (h:=h) δ (fac r hr).2
        apply le_trans _ (typicalWords_card δ k)
        exact_mod_cast w
      exact card.trans (by simpa only [Finset.sum_const,nsmul_eq_mul,R] using Finset.sum_le_sum per)
    · let missed := sparseParents Y \ sparseCover Y h A
      have sub : missed ⊆ registryRows.biUnion (fun r => rowWords r Y k W) := by
        intro B hB
        obtain ⟨sparse,missing⟩ := Finset.mem_sdiff.mp hB
        obtain ⟨r,hr,pop⟩ := Finset.mem_biUnion.mp (original_population_covered Y sparse)
        have notTypical : sourceParity r k B ∉ typicalWords δ k := by
          intro yes
          have entry : B∈rowWords r Y k (typicalWords δ k) := Finset.mem_filter.mpr ⟨pop,yes⟩
          have use : B%2^h∈A := Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image_of_mem _ entry⟩
          have con : B ≡ B%2^h [MOD 2^h] := by simp [Nat.ModEq]
          exact missing (Finset.mem_biUnion.mpr ⟨B%2^h,use,mem_sparseClass.mpr ⟨sparse,con⟩⟩)
        have longer : δ*(k:ℝ) < |originalWalk.displacement (sourceParity r k B)| := by
          by_contra! h
          exact notTypical (mem_typicalWords.mpr ⟨shortcutWord_length _ _,h⟩)
        have hw : sourceParity r k B∈W := mem_exceptionalWords.mpr ⟨shortcutWord_length _ _,longer⟩
        exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨pop,hw⟩⟩
      have counts : (missed.card:ℝ) ≤ ∑ r∈registryRows, ((rowWords r Y k W).card:ℝ) := by
        exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le
      have Wcard : (W.card:ℝ) ≤ (2:ℝ)^k := by
        have nat := Finset.card_le_card ws
        rw [card_words] at nat
        exact_mod_cast nat
      have per (r : RequestRay) (hr : r∈registryRows) :
          ((rowWords r Y k W).card:ℝ) ≤ (2:ℝ)^k*lowShellBound k+
            C*((k:ℝ)+1)*prefixMass W*countScale (Nat.log2 (5*Y)) := by
        apply (upper r (List.mem_toFinset.mp hr) Y k W Ylo ws).trans
        exact add_le_add (mul_le_mul_of_nonneg_right Wcard (show 0 ≤ (lowShellBound k:ℝ) by positivity)) le_rfl
      exact counts.trans (by simpa only [Finset.sum_const,nsmul_eq_mul,R] using Finset.sum_le_sum per)

#print axioms registry_entropy_counts

end CollatzConjecture.SparseBallot

/-! The entropy exponent for covering a fixed fraction of the original sparse population. -/
namespace CollatzConjecture.SparseBallot

open Filter
open scoped BigOperators Topology

set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

noncomputable def binaryEntropy : ℝ :=
  -(oddsBias*Real.log oddsBias+(1-oddsBias)*Real.log (1-oddsBias))/Real.log 2

private theorem entropy_log :
    binaryEntropy*Real.log 2=Real.log (growth oddsBias) := by
  unfold binaryEntropy growth
  rw [Real.log_exp]
  have p : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  field_simp

private theorem entropy_power (z : ℝ) (h : ℕ) :
    Real.rpow 2 ((binaryEntropy+z)*(h:ℝ))=
      (growth oddsBias*Real.exp (Real.log 2*z))^h := by
  change (2:ℝ)^((binaryEntropy+z)*(h:ℝ))=(growth oddsBias*Real.exp (Real.log 2*z))^h
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have form : Real.log 2*((binaryEntropy+z)*(h:ℝ))=
      (h:ℝ)*(Real.log (growth oddsBias)+Real.log 2*z) := by
    rw [←entropy_log]
    ring
  rw [form,Real.exp_nat_mul,Real.exp_add,Real.exp_log]
  unfold growth
  positivity

private theorem polygeom_tendsto {b : ℝ} (b0 : 0 ≤ b) (b1 : b < 1) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*b^n) atTop (𝓝 0) := by
  have norm : ‖b‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg b0] using b1
  have one := summable_pow_mul_geometric_of_norm_lt_one 1 norm
  have zero := summable_geometric_of_lt_one b0 b1
  have eq : (fun n : ℕ => ((n:ℝ)+1)*b^n)=(fun n : ℕ => (n:ℝ)^1*b^n+b^n) := by
    funext n
    ring
  rw [eq]
  exact (one.add zero).tendsto_atTop_zero

private theorem scaled_polygeom_tendsto (C : ℝ) {b : ℝ} (b0 : 0 ≤ b) (b1 : b < 1) :
    Tendsto (fun n : ℕ => C*(((n:ℝ)+1)*b^n)) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_const_nhds.mul (polygeom_tendsto b0 b1) :
    Tendsto (fun n : ℕ => C*(((n:ℝ)+1)*b^n)) atTop (𝓝 (C*0)))

private theorem cover_subset (Y h : ℕ) (A : Finset ℕ) : sparseCover Y h A ⊆ sparseParents Y := by
  intro B hB
  obtain ⟨_,_,hs⟩ := Finset.mem_biUnion.mp hB
  exact (mem_sparseClass.mp hs).1

/-- The lower and upper entropy exponents for covers of any fixed positive share. -/
theorem entropy_covering_bounds (η ε : ℝ) (ηp : 0 < η) (η1 : η < 1) (ep : 0 < ε) :
    ∃ h₀ : ℕ, ∀ h ≥ h₀, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      (∀ A : Finset ℕ, A ⊆ Finset.range (2^h) →
        (A.card:ℝ) ≤ Real.rpow 2 ((binaryEntropy-ε)*(h:ℝ)) →
        ((sparseCover Y h A).card:ℝ) < η*(sparseParents Y).card) ∧
      (∃ A : Finset ℕ, A ⊆ Finset.range (2^h) ∧
        (A.card:ℝ) ≤ Real.rpow 2 ((binaryEntropy+ε)*(h:ℝ)) ∧
        η*(sparseParents Y).card ≤ ((sparseCover Y h A).card:ℝ)) := by
  classical
  obtain ⟨V,R,C,Cp,lowCounts,highCounts⟩ := registry_entropy_counts
  obtain ⟨c,cp,sparseLower⟩ := sparseParents_lower
  let g := growth oddsBias
  let r := rate oddsBias
  let E := Real.exp (Real.log 2*ε)
  let δ := (Real.log 2*ε)/(2*r)
  let D := Real.exp (r*δ)
  let f := g/E
  let F := g*E
  let b := D/E
  have gp : 0 < g := zero_lt_one.trans (growth_gt_one oddsBias_pos oddsBias_lt_one)
  have rp : 0 < r := rate_pos oddsBias_half oddsBias_lt_one
  have ep₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have δp : 0 < δ := by dsimp [δ]; positivity
  have Ep : 0 < E := Real.exp_pos _
  have Dp : 0 < D := Real.exp_pos _
  have fp : 0 < f := div_pos gp Ep
  have Fp : 0 < F := mul_pos gp Ep
  have bp : 0 < b := div_pos Dp Ep
  have bgap : D < E := by
    dsimp [D,E]
    apply Real.exp_lt_exp.mpr
    have eq : r*δ=Real.log 2*ε/2 := by dsimp [δ]; field_simp
    rw [eq]
    linarith [mul_pos ep₂ ep]
  have b1 : b < 1 := (div_lt_iff₀ Ep).mpr (by simpa only [one_mul] using bgap)
  have fg : f*upperWeight δ=b := by
    change g/E*(D/g)=D/E
    field_simp
  have Fg : typicalRate δ=F*b := by
    change g*D=g*E*(D/E)
    field_simp
  have typ0 : 0 < typicalRate δ := by change 0 < g*D; positivity
  obtain ⟨q,qp,q1,tail⟩ := exceptionalWords_weight δp
  have firstLimit : Tendsto
      (fun k : ℕ => (R:ℝ)*C*((k:ℝ)+1)*(2*q^k+f^V*b^k)) atTop (𝓝 0) := by
    have qt := scaled_polygeom_tendsto ((R:ℝ)*C*2) qp.le q1
    have bt := scaled_polygeom_tendsto ((R:ℝ)*C*f^V) bp.le b1
    have form : (fun k : ℕ => (R:ℝ)*C*((k:ℝ)+1)*(2*q^k+f^V*b^k))=
        (fun k : ℕ => (R:ℝ)*C*2*(((k:ℝ)+1)*q^k)+(R:ℝ)*C*f^V*(((k:ℝ)+1)*b^k)) := by
      funext k
      ring
    rw [form]
    simpa only [add_zero] using qt.add bt
  have missedLimit : Tendsto (fun k : ℕ => (R:ℝ)*C*((k:ℝ)+1)*(2*q^k)) atTop (𝓝 0) := by
    have form : (fun k : ℕ => (R:ℝ)*C*((k:ℝ)+1)*(2*q^k))=
        (fun k : ℕ => (R:ℝ)*C*2*(((k:ℝ)+1)*q^k)) := by funext k; ring
    rw [form]
    exact scaled_polygeom_tendsto _ qp.le q1
  have coverLimit : Tendsto (fun h : ℕ => (R:ℝ)*(typicalRate δ)^V*b^h) atTop (𝓝 0) := by
    have geom := (summable_geometric_of_lt_one bp.le b1).tendsto_atTop_zero
    simpa only [mul_zero] using (tendsto_const_nhds.mul geom :
      Tendsto (fun h : ℕ => (R:ℝ)*(typicalRate δ)^V*b^h) atTop
        (𝓝 ((R:ℝ)*(typicalRate δ)^V*0)))
  have m1 : 0 < c*η/2 := by positivity
  have m2 : 0 < c*(1-η)/2 := by positivity
  obtain ⟨K₁,h₁⟩ := Filter.eventually_atTop.mp (firstLimit.eventually (gt_mem_nhds m1))
  obtain ⟨K₂,h₂⟩ := Filter.eventually_atTop.mp (missedLimit.eventually (gt_mem_nhds m2))
  obtain ⟨K₃,h₃⟩ := Filter.eventually_atTop.mp (coverLimit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨V+max K₁ (max K₂ K₃),?_⟩
  intro h hLarge
  let k := h-V
  let l := h+V
  have hV : V ≤ h := by omega
  have hK₁ : K₁ ≤ k := by dsimp [k]; omega
  have hK₂ : K₂ ≤ l := by dsimp [l]; omega
  have hK₃ : K₃ ≤ h := by omega
  have growCover : (R:ℝ)*(typicalRate δ)^l ≤ F^h := by
    have q := h₃ h hK₃
    dsimp [l]
    rw [pow_add,show (typicalRate δ)^h=F^h*b^h by rw [Fg,mul_pow]]
    have shape : (R:ℝ)*(F^h*b^h*(typicalRate δ)^V)=F^h*((R:ℝ)*(typicalRate δ)^V*b^h) := by ring
    rw [shape]
    have limit := mul_le_mul_of_nonneg_left q.le (show 0 ≤ F^h by positivity)
    simpa only [mul_one] using limit
  have thresholdDown : Real.rpow 2 ((binaryEntropy-ε)*(h:ℝ))=f^h := by
    simpa only [sub_eq_add_neg,mul_neg,Real.exp_neg,div_eq_mul_inv,E,g,f]
      using entropy_power (-ε) h
  have thresholdUp : Real.rpow 2 ((binaryEntropy+ε)*(h:ℝ))=F^h := entropy_power ε h
  have weightCompare : f^h*(upperWeight δ)^k=f^V*b^k := by
    have form : f^h=f^V*f^k := by rw [←pow_add]; congr 1; dsimp [k]; omega
    rw [form,mul_assoc,←mul_pow,fg]
  let pad₁ := (R:ℝ)*(2:ℝ)^h*lowShellBound k
  let pad₂ := (R:ℝ)*(2:ℝ)^l*lowShellBound l
  let small := min (c*η/2) (c*(1-η)/2)
  have sp : 0 < small := lt_min m1 m2
  have small₁ : small ≤ c*η/2 := min_le_left _ _
  have small₂ : small ≤ c*(1-η)/2 := min_le_right _ _
  obtain ⟨L₀,hL₀⟩ := countScale_eventually_ge (max pad₁ pad₂/small)
  refine ⟨max (2^99) (2^L₀),?_⟩
  intro Y hY
  have huge : 2^99 ≤ Y := (le_max_left _ _).trans hY
  have Ylo : 51208120046 ≤ Y := (by decide : (51208120046:ℕ) ≤ 2^99).trans huge
  have LL : L₀ ≤ (5*Y).log2 := by
    have Yp : 0 < Y := (by positivity : 0 < 2^99).trans_le huge
    have pow : 2^L₀ ≤ Y := (le_max_right _ _).trans hY
    exact (Nat.le_log2 (by positivity : 5*Y≠0)).mpr (pow.trans (by omega))
  let sc := countScale (5*Y).log2
  have scp : 0 < sc := countScale_pos _
  have baseCount : c*sc ≤ (sparseParents Y).card := sparseLower Y huge
  have pads : max pad₁ pad₂ ≤ small*sc := by
    have bound := (div_le_iff₀ sp).mp (hL₀ _ LL)
    simpa only [mul_comm,sc] using bound
  constructor
  · intro A allowed fewer
    have A_card_nat : A.card ≤ (2:ℕ)^h := by simpa only [Finset.card_range] using Finset.card_le_card allowed
    have A_card : (A.card:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast A_card_nat
    have gA : (A.card:ℝ) ≤ f^h := by rwa [thresholdDown] at fewer
    have w : (A.card:ℝ)*(upperWeight δ)^k ≤ f^V*b^k :=
      (mul_le_mul_of_nonneg_right gA (by unfold upperWeight growth; positivity)).trans_eq weightCompare
    have coe : (R:ℝ)*C*((k:ℝ)+1)*
          (prefixMass (exceptionalWords δ k)+(A.card:ℝ)*(upperWeight δ)^k) < c*η/2 :=
      (mul_le_mul_of_nonneg_left (add_le_add (tail k) w) (by positivity)).trans_lt (h₁ k hK₁)
    have e₁ : (R:ℝ)*(A.card:ℝ)*lowShellBound k ≤ (c*η/2)*sc := by
      apply le_trans _ (((le_max_left pad₁ pad₂).trans pads).trans
        (mul_le_mul_of_nonneg_right small₁ scp.le))
      change (R:ℝ)*(A.card:ℝ)*lowShellBound k ≤ (R:ℝ)*(2:ℝ)^h*lowShellBound k
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left A_card (by positivity)) (by positivity)
    have upper₁ := lowCounts Y h δ A Ylo hV
    change ((sparseCover Y h A).card:ℝ) ≤ (R:ℝ)*
      (((A.card:ℝ)*lowShellBound k)+C*((k:ℝ)+1)*
        (prefixMass (exceptionalWords δ k)+(A.card:ℝ)*(upperWeight δ)^k)*sc) at upper₁
    have e₂ := mul_lt_mul_of_pos_right coe scp
    have below : ((sparseCover Y h A).card:ℝ) < η*(c*sc) :=
      by linarith only [upper₁,e₁,e₂]
    exact below.trans_le (mul_le_mul_of_nonneg_left baseCount ηp.le)
  · obtain ⟨A,inside,card,miss⟩ := highCounts Y h δ Ylo
    have cap : (A.card:ℝ) ≤ Real.rpow 2 ((binaryEntropy+ε)*(h:ℝ)) := by
      rw [thresholdUp]
      exact card.trans growCover
    have e₁ : (R:ℝ)*(2:ℝ)^l*lowShellBound l ≤ (c*(1-η)/2)*sc :=
      ((le_max_right pad₁ pad₂).trans pads).trans (mul_le_mul_of_nonneg_right small₂ scp.le)
    have coe : (R:ℝ)*C*((l:ℝ)+1)*prefixMass (exceptionalWords δ l) < c*(1-η)/2 :=
      (mul_le_mul_of_nonneg_left (tail l) (by positivity)).trans_lt (h₂ l hK₂)
    have e₂ := mul_lt_mul_of_pos_right coe scp
    change (((sparseParents Y \ sparseCover Y h A).card):ℝ) ≤ (R:ℝ)*
      (((2:ℝ)^l*lowShellBound l)+C*((l:ℝ)+1)*prefixMass (exceptionalWords δ l)*sc) at miss
    have missedLt : (((sparseParents Y \ sparseCover Y h A).card):ℝ) <
        (1-η)*(c*sc) := by linarith only [miss,e₁,e₂]
    have missedShare := missedLt.trans_le (mul_le_mul_of_nonneg_left baseCount (by linarith))
    have counts : (((sparseParents Y \ sparseCover Y h A).card):ℝ)+
        ((sparseCover Y h A).card:ℝ)=(sparseParents Y).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (cover_subset Y h A)
    exact ⟨A,inside,cap,by linarith only [missedShare,counts]⟩

#print axioms entropy_covering_bounds

end CollatzConjecture.SparseBallot
