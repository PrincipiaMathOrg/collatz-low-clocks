import Collatz.Community.Ledger.OriginalSignedWallInversePrice

/-! # Sharp uniform lengths for the full original price

Every 110-letter inverse word pays the full numerical tariff from its own
input. Including the compulsory original sparse step and first exit lowers
the uniform threshold to 109. Repetitions of the least contracting letter
give arbitrarily large actual counterexamples one letter below either bound.
-/
namespace CollatzConjecture.OriginalSignedWallInverseThresholds

open OriginalAffineReturnPrice (Affine total weakA weakQ)
open OriginalSignedWallInversePrice (steps degree coeff word_balance whole scales shifts degrees
  Realized physical_rank cofinal_price)
open OriginalSignedWallInverseWords (Rule Route)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallIterationTariff (tariff)
open OriginalSinglePairReduction (Invariant upper)
open OneFamilyChainEndToEnd (V)
open private realized_balance whole_pos from Collatz.Community.Ledger.OriginalSignedWallInversePrice

/-- The least contracting permitted letter has scales 2^22 and 3^14. -/
def weakest : Rule := .nineteen 13 (by decide)

private theorem extend_rate {a q : ℕ} (start : weakQ*2^a≤weakA*3^q) (t : ℕ) :
    weakQ*2^(a+t)≤weakA*3^(q+t) := by
  simpa only [pow_add,←Nat.mul_assoc] using
    (Nat.mul_le_mul start (Nat.pow_le_pow_left (by decide : 2≤3) t))

theorem letter_rate (i : Rule) : weakQ*(coeff i).A≤weakA*(coeff i).Q := by
  cases i with
  | elastic b n =>
    change weakQ*2^(n+17)≤weakA*3^(n+11)
    simpa only [Nat.add_comm n] using extend_rate (a:=17) (q:=11) (by decide) n
  | nineteen h deep =>
    obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le deep
    change weakQ*2^(13+n+9)≤weakA*3^(13+n+1)
    rw [show 13+n+9=22+n by omega,show 13+n+1=14+n by omega]
    exact extend_rate (by decide) n

private theorem rates (xs : List Rule) :
    ∀ f∈xs.map coeff, weakQ*f.A≤weakA*f.Q := by
  rintro f hf
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hf
  exact letter_rate i

private theorem word_pos {xs : List Rule} (nonempty : xs≠[]) : 0<(total (xs.map coeff)).K := by
  apply OriginalAffineReturnPrice.total_offset (fun h=>nonempty (List.map_eq_nil_iff.mp h))
  intro f hf
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hf
  cases i with
  | elastic b n =>
    change 0<3^n*OriginalElasticInversePair.intercept b+5*2^(n+12)
    positivity
  | nineteen h deep =>
    change 0<5*3^h+89*2^h
    positivity

/-- The input price is numerical even if the input is outside the sparse set. -/
theorem input_price {xs : List Rule} {Y W : ℕ} (route : Route xs Y W) (long : 110≤xs.length) :
    tariff*W<Y := by
  have ne : xs≠[] := by rintro rfl;simp at long
  exact Affine.payment (word_balance route) (by decide) (word_pos ne)
    (OriginalAffineReturnPrice.uniform_rate _ (rates xs) (by simpa using long))

private theorem threshold109 {n : ℕ} (long : 109≤n) :
    tariff*2^68*weakA^n≤3^43*weakQ^n := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le long
  simpa only [pow_add,←Nat.mul_assoc] using (Nat.mul_le_mul
    (by decide +kernel : tariff*2^68*weakA^109≤3^43*weakQ^109)
    (Nat.pow_le_pow_left (by decide : weakA≤weakQ) t))

private theorem full_rate (xs : List Rule) (k r : ℕ) (long : 109≤xs.length) :
    tariff*(whole k r xs).A≤(whole k r xs).Q := by
  let f:=total (xs.map coeff)
  have bound:=OriginalAffineReturnPrice.total_rate _ (rates xs)
  simp only [List.length_map] at bound
  have core : tariff*(2^68*f.A)≤3^43*f.Q := by
    have scaled : weakA^xs.length*(tariff*(2^68*f.A))≤weakA^xs.length*(3^43*f.Q) := calc
      weakA^xs.length*(tariff*(2^68*f.A))=(tariff*2^68*weakA^xs.length)*f.A := by ring
      _≤(3^43*weakQ^xs.length)*f.A := Nat.mul_le_mul_right _ (threshold109 long)
      _=3^43*(weakQ^xs.length*f.A) := Nat.mul_assoc ..
      _≤3^43*(weakA^xs.length*f.Q) := Nat.mul_le_mul_left _ bound
      _=_ := by ring
    exact Nat.le_of_mul_le_mul_left scaled (by positivity)
  obtain ⟨fa,fq⟩:=OriginalAffineReturnPrice.total_powers xs coeff 2 3 steps degree (fun _=>rfl) (fun _=>rfl)
  change f.A=_ at fa
  change f.Q=_ at fq
  have A : (whole k r xs).A=(2^68*f.A)*((2^38)^k*(2^30)^r) := by
    rw [(scales k r xs).1,fa]
    simp only [←pow_mul,←pow_add]
    congr 1;unfold shifts;omega
  have Q : (whole k r xs).Q=(3^43*f.Q)*((3^24)^k*(3^19)^r) := by
    rw [(scales k r xs).2,fq]
    simp only [←pow_mul,←pow_add]
    congr 1;unfold degrees;omega
  rw [A,Q,←Nat.mul_assoc tariff]
  exact Nat.mul_le_mul core (Nat.mul_le_mul
    (Nat.pow_le_pow_left (by decide : (2:ℕ)^38≤3^24) k)
    (Nat.pow_le_pow_left (by decide : (2:ℕ)^30≤3^19) r))

/-- The original sparse price includes at least one F step and one G step. -/
theorem original_price {d k r p c N B W : ℕ} {xs : List Rule}
    (path : Realized d k r p c N xs B W) (long : 109≤xs.length) : V W<V B :=
  (physical_rank path).mpr <| Affine.payment (realized_balance path) (by decide)
    (whole_pos ..) (full_rate xs k r long)

private theorem last_admitted {ls : List OriginalTernaryReturnWords.Letter} {Y W : ℕ}
    (path : OriginalTernaryReturnWords.Path ls Y W) (initial : Y%9=1) : W%9=1 := by
  induction path with
  | nil => exact initial
  | cons _ admitted _ _ _ ih => exact ih admitted

/-- Literal original-rank induction using the last child of the word. -/
theorem callback {d k r p c N B W : ℕ} {xs : List Rule}
    (path : Realized d k r p c N xs B W) (long : 109≤xs.length) {P : ℕ→Prop}
    (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : P B ↔ P (upper B) := by
  have price:=original_price path long
  obtain ⟨_,_,_,_,_,first,_,middle,_,last⟩:=path
  have adm:=last_admitted last (by have := middle.profile;omega)
  exact (((middle.original first).1.trans last.coupled).agreement inv).mpr
    (below W (by omega) adm price)

private theorem weak_sums (n : ℕ) :
    ((List.replicate n weakest).map steps).sum=22*n ∧
    ((List.replicate n weakest).map degree).sum=14*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ,List.map_cons,List.sum_cons,ih.1,ih.2]
    change 22+22*n=_ ∧ 14+14*n=_
    omega

/-- The 109-letter route misses its input price on arbitrarily large physical
realizations, with arbitrary fixed prior runs, final digits and delay. -/
theorem input_sharp (d k r p c N L : ℕ) (deep : 244≤d) (digits : 2≤p) (admitted : c%9=1) :
    ∃ w B C Z Y W, L<B ∧ L<W ∧ Odd w ∧ ExactChain d k w B C Z ∧ Apart B N ∧
      TerminalRun r Z Y ∧ W ≡ c [MOD 3^p] ∧ Route (List.replicate 109 weakest) Y W ∧ Y≤tariff*W := by
  let xs:=List.replicate 109 weakest
  let f:=total (xs.map coeff)
  obtain ⟨a,q⟩:=OriginalAffineReturnPrice.total_powers xs coeff 2 3 steps degree (fun _=>rfl) (fun _=>rfl)
  have expensive : f.Q<tariff*f.A := by
    dsimp only [f];rw [a,q];dsimp only [xs];rw [(weak_sums 109).1,(weak_sums 109).2]
    decide +kernel
  let cut:=(tariff*f.K-1)/(tariff*f.A-f.Q)
  obtain ⟨w,_,odd,B,C,Z,Y,W,big,first,apart,mid,large,phase,last,_,_⟩:=
    OriginalSignedWallInverseWords.cofinal weakest (List.replicate 108 weakest) d k r p c N
      (max L cut) deep digits admitted
  change Route xs Y W at last
  have room : cut<Y := ((le_max_right ..).trans_lt large).trans_le
    ((Nat.le_add_left ..).trans last.length_bound)
  have limit:=Affine.payment_bound (word_balance last) (by decide : 0<tariff)
    (word_pos (by decide : xs≠[])) expensive
  exact ⟨w,B,C,Z,Y,W,(le_max_left ..).trans_lt big,(le_max_left ..).trans_lt large,
    odd,first,apart,mid,phase,last,le_of_not_gt (fun h=>room.not_ge (limit.mp h))⟩

/-- With no optional F or G repetitions, 108 weak letters fail the original
rank cofinally, for every choice of final digits and outer meeting delay. -/
theorem original_sharp (d p c N L : ℕ) (deep : 244≤d) (digits : 2≤p) (admitted : c%9=1) :
    ∃ B W, L<B ∧ L<W ∧ Realized d 0 0 p c N (List.replicate 108 weakest) B W ∧ V B≤V W := by
  let xs:=List.replicate 108 weakest
  have expensive : 3^degrees 0 0 xs<tariff*2^shifts 0 0 xs := by
    dsimp only [degrees,shifts,xs];rw [(weak_sums 108).1,(weak_sums 108).2];decide +kernel
  have test:=cofinal_price weakest (List.replicate 107 weakest) d 0 0 p c N deep digits admitted
  change (∀ l, ∃ B W, l<B ∧ Realized d 0 0 p c N xs B W ∧ V W<V B) ↔
    tariff*2^shifts 0 0 xs≤3^degrees 0 0 xs at test
  obtain ⟨cut,none⟩:=Classical.not_forall.mp (fun h=>expensive.not_ge (test.mp h))
  obtain ⟨w,_,odd,B,C,Z,Y,W,big,first,apart,mid,large,phase,last,_,_⟩:=
    OriginalSignedWallInverseWords.cofinal weakest (List.replicate 107 weakest) d 0 0 p c N
      (max L cut) deep digits admitted
  have path : Realized d 0 0 p c N xs B W := ⟨w,C,Z,Y,odd,first,apart,mid,phase,last⟩
  exact ⟨B,W,(le_max_left ..).trans_lt big,(le_max_left ..).trans_lt large,path,
    le_of_not_gt (fun paid=>none ⟨B,W,(le_max_right ..).trans_lt big,path,paid⟩)⟩

#print axioms input_price
#print axioms original_price
#print axioms callback
#print axioms input_sharp
#print axioms original_sharp
end CollatzConjecture.OriginalSignedWallInverseThresholds
