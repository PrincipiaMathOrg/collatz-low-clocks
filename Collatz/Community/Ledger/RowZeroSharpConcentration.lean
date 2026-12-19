import Collatz.Community.Ledger.RowZeroCycleRotation
import Collatz.Community.Ledger.RowZeroReserveLift
import Collatz.Community.Ledger.RowZeroBinomialPoint
import Collatz.Community.Ledger.SparseBallotEntropyCoverage

/-! # Matching dyadic concentration lower bound on the literal row-zero sparse set -/


/-! Transfer from the checked positive-rotation count to the checked reserve-gated suffixes. -/
namespace CollatzConjecture.RowZeroSharpConcentration

open Finset
open scoped BigOperators
open RowZeroReserveLift (pre cnt r z H A)
open RowZeroCycleRotation (ones idx PosWord)

private def reverseWord {m : ℕ} (w : Fin m → Bool) : Fin m → Bool := fun i => w i.rev

private theorem reverseWord_injective (m : ℕ) :
    Function.Injective (reverseWord : (Fin m → Bool) → Fin m → Bool) := by
  intro u v eq
  funext i
  have e := congrFun eq i.rev
  simpa only [reverseWord,Fin.rev_rev] using e

private theorem pre_card {m : ℕ} (v : Fin m → Bool) {j : ℕ} (hj : j ≤ m) :
    pre v j=(univ.filter (fun i : Fin m => i.val < j ∧ v i=true)).card := by
  classical
  unfold pre cnt
  rw [←Finset.card_filter]
  have lt (i : ℕ) (hi : i∈(range j).filter (fun i => RowZeroReserveLift.ext v i=true)) : i < m :=
    (mem_range.mp (mem_filter.mp hi).1).trans_le hj
  apply Finset.card_bij (fun i hi => (⟨i,lt i hi⟩:Fin m))
  · intro i hi
    obtain ⟨iJ,e⟩ := mem_filter.mp hi
    have eq : RowZeroReserveLift.ext v i=v ⟨i,lt i hi⟩ := by simp [RowZeroReserveLift.ext,lt i hi]
    exact mem_filter.mpr ⟨mem_univ _,mem_range.mp iJ,eq.symm.trans e⟩
  · intro a ha b hb e
    exact congrArg Fin.val e
  · intro i hi
    obtain ⟨_,short,odd⟩ := mem_filter.mp hi
    have odd' : RowZeroReserveLift.ext v i.val=true := by
      simpa [RowZeroReserveLift.ext,i.isLt] using odd
    refine ⟨i.val,mem_filter.mpr ⟨mem_range.mpr short,odd'⟩,?_⟩
    exact Fin.ext rfl

private theorem pre_full {n : ℕ} (w : Fin (n+1) → Bool) :
    pre w (n+1)=ones w := by
  rw [pre_card w le_rfl]
  simp only [ones]
  congr 1
  ext i
  simp [Nat.le_of_lt_succ i.isLt]

private theorem reverse_prefix {m : ℕ} (w : Fin m → Bool) {j : ℕ} (hj : j ≤ m) :
    pre (reverseWord w) j+pre w (m-j)=pre w m := by
  classical
  rw [pre_card _ hj,pre_card _ (Nat.sub_le m j),pre_card _ le_rfl]
  let lhs := univ.filter (fun i : Fin m => i.val < j ∧ reverseWord w i=true)
  let T := univ.filter (fun i : Fin m => w i=true)
  let cut := fun i : Fin m => i.val < m-j
  have id (i : Fin m) : i.rev.val=m-(i.val+1) := rfl
  have equal : lhs.image Fin.rev=T.filter (fun i => ¬cut i) := by
    ext i
    constructor
    · rintro fromImage
      obtain ⟨k,hk,rfl⟩ := mem_image.mp fromImage
      obtain ⟨_,kl,kw⟩ := mem_filter.mp hk
      have v := id k
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,kw⟩,?_⟩
      change ¬ k.rev.val < m-j
      omega
    · intro inTail
      obtain ⟨ih,out⟩ := mem_filter.mp inTail
      have bit := (mem_filter.mp ih).2
      have v := id i
      change ¬ i.val < m-j at out
      have short : i.rev.val < j := by have hi := i.isLt; omega
      refine mem_image.mpr ⟨i.rev,mem_filter.mpr ⟨mem_univ _,short,?_⟩,Fin.rev_rev i⟩
      simpa only [reverseWord,Fin.rev_rev] using bit
  have first : lhs.card=(T.filter (fun i => ¬cut i)).card := by
    rw [←equal,Finset.card_image_of_injective _ Fin.rev_injective]
  have second : (univ.filter (fun i : Fin m => i.val < m-j ∧ w i=true))=T.filter cut := by
    ext i
    simp [T,cut,and_comm]
  have third : (univ.filter (fun i : Fin m => i.val < m ∧ w i=true))=T := by
    ext i
    simp [T]
  change lhs.card+_ = _
  rw [first,second,third,add_comm,Finset.card_filter_add_card_filter_not]

private noncomputable def reversedIncrement (b : Bool) : ℝ := if b then 1-r else 1

private theorem reversed_prefix_sum {n j : ℕ} (w : Fin (n+1) → Bool) (hi : j ≤ n+1) :
    (∑ i∈range j, reversedIncrement (w (idx n i)))=(j:ℝ)-r*pre w j := by
  have e (i : ℕ) (hi' : i∈range j) :
      reversedIncrement (w (idx n i))=1-r*(if RowZeroReserveLift.ext w i=true then 1 else 0) := by
    have hn : i < n+1 := (mem_range.mp hi').trans_le hi
    have eq : idx n i=⟨i,hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
    rw [eq]
    simp only [RowZeroReserveLift.ext,dif_pos hn]
    cases h : w ⟨i,hn⟩ <;> simp [h,reversedIncrement]
  rw [Finset.sum_congr rfl e,Finset.sum_sub_distrib,←Finset.mul_sum,pre,cnt]
  simp only [Finset.sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : RowZeroReserveLift.ext w i=true <;> simp [hi]

open Classical in
noncomputable def reserveWords (h L m : ℕ) : Finset (Fin m → Bool) :=
  univ.filter (fun v => pre v m=A L-(h+1) ∧ ∀ j ≤ m, z L-H h ≤ r*pre v j-j)

/-- The exact good-word cardinality bound for the suffix predicate in the reserve lift. -/
theorem reserveWordCount (h L n k : ℕ) (kn : k ≤ n+1)
    (he : z L-H h=r*(k:ℝ)-((n+1:ℕ):ℝ)) (hk : k=A L-(h+1)) :
    (H h-z L)*((n+1).choose k:ℝ) ≤ ((n+1:ℕ):ℝ)*(reserveWords h L (n+1)).card := by
  classical
  let good := univ.filter (fun w : Fin (n+1) → Bool => ones w=k ∧ PosWord reversedIncrement w)
  have rot := RowZeroCycleRotation.rotation_count n k reversedIncrement
    (by change 1-r ≤ 1; linarith [RowZeroReserveLift.r_pos]) (by simp [reversedIncrement])
  rw [RowZeroBinomialPoint.card_ones] at rot
  change ((k:ℝ)*reversedIncrement true+((n+1-k:ℕ):ℝ)*reversedIncrement false)*
    ((n+1).choose k:ℝ) ≤ ((n+1:ℕ):ℝ)*good.card at rot
  have form : (k:ℝ)*reversedIncrement true+((n+1-k:ℕ):ℝ)*reversedIncrement false=H h-z L := by
    simp only [reversedIncrement,ite_true,ite_false,Bool.false_eq_true,Nat.cast_sub kn]
    linarith only [he]
  rw [form] at rot
  apply rot.trans
  have card : good.card ≤ (reserveWords h L (n+1)).card := by
    apply Finset.card_le_card_of_injOn reverseWord
    · intro w hw
      obtain ⟨_,count,pos⟩ := mem_filter.mp hw
      have Wfull : pre w (n+1)=k := (pre_full w).trans count
      have Revfull : pre (reverseWord w) (n+1)=k := by
        have split := reverse_prefix w (show n+1 ≤ n+1 from le_rfl)
        have zero : pre w 0=0 := by simp [pre,cnt]
        rwa [Nat.sub_self,zero,add_zero,Wfull] at split
      refine mem_filter.mpr ⟨mem_univ _,Revfull.trans hk,?_⟩
      intro j hj
      let s := n+1-j
      have sn : s ≤ n+1 := Nat.sub_le _ _
      have js : j+s=n+1 := by dsimp [s]; omega
      have split := reverse_prefix w hj
      change pre (reverseWord w) j+pre w s=pre w (n+1) at split
      have sumN := split.trans Wfull
      have s0 : (r*pre w s:ℝ) ≤ s := by
        by_cases sp : 0 < s
        · have pref := pos s (mem_Icc.mpr ⟨sp,sn⟩)
          rw [reversed_prefix_sum w sn] at pref
          linarith
        · have zero : s=0 := by omega
          simp [zero,pre,cnt]
      have reals : (pre (reverseWord w) j:ℝ)+pre w s=k := by exact_mod_cast sumN
      have clocks : (j:ℝ)+s=((n+1:ℕ):ℝ) := by exact_mod_cast js
      have combine := congrArg (fun x : ℝ => r*x) reals
      linarith only [he,clocks,combine,s0]
    · exact (reverseWord_injective (n+1)).injOn
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card) (by positivity)

#print axioms reserveWordCount

end CollatzConjecture.RowZeroSharpConcentration


/-! The fixed dyadic residue and uniform numerical constants in the row-zero estimate. -/
namespace CollatzConjecture.RowZeroSharpConcentration

open RowZeroReserveLift (r z H A)
open SparseBallot (oddsBias growth rate binaryEntropy)

noncomputable abbrev p : ℝ := oddsBias
noncomputable abbrev rho : ℝ := growth p

private theorem p_numeric : (63/100:ℝ) < p ∧ p < (79/125:ℝ) := by
  obtain ⟨lo,up⟩ := RowZeroBinomialPoint.p_bounds
  change (6309/10000:ℝ) < p at lo
  change p < (631/1000:ℝ) at up
  exact ⟨by linarith,by linarith⟩

theorem p_pos : 0 < p := SparseBallot.oddsBias_pos
theorem p_lt_one : p < 1 := SparseBallot.oddsBias_lt_one

theorem p_q_bound : (1/5:ℝ) ≤ p*(1-p) := by
  obtain ⟨lo,up⟩ := p_numeric
  have prod := mul_le_mul lo.le (show (46/125:ℝ) ≤ 1-p by linarith)
    (by norm_num : (0:ℝ) ≤ 46/125) p_pos.le
  exact (by norm_num : (1/5:ℝ) ≤ (63/100)*(46/125)).trans prod

theorem r_p : r*p=1 := by
  change (Real.log 3 / Real.log 2) * (Real.log 2 / Real.log 3) = 1
  have a := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have b := Real.log_pos (by norm_num : (1:ℝ) < 3)
  field_simp

private theorem r_numeric : (25/16:ℝ) < r ∧ r < 2 := by
  obtain ⟨lo,hi⟩ := p_numeric
  have low : (25/16:ℝ)*p < r*p := by rw [r_p]; linarith
  have high : r*p < 2*p := by rw [r_p]; linarith
  exact ⟨(mul_lt_mul_iff_of_pos_right p_pos).mp low,(mul_lt_mul_iff_of_pos_right p_pos).mp high⟩

theorem ceil_bounds (L : ℕ) : ((L:ℝ)+3)*p ≤ A L ∧ (A L:ℝ) < ((L:ℝ)+3)*p+1 := by
  have denom : 0 < r := RowZeroReserveLift.r_pos
  have formula : ((L:ℝ)+3)/r=((L:ℝ)+3)*p := by
    apply (div_eq_iff denom.ne').2
    rw [mul_assoc,mul_comm p r,r_p,mul_one]
  unfold RowZeroReserveLift.A
  rw [formula]
  exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (by have q:=p_pos; positivity)⟩

theorem endpoint_bounds (L : ℕ) : 5 ≤ z L ∧ z L < 5+r := by
  have lower := RowZeroReserveLift.A_spec L
  have upper := mul_lt_mul_of_pos_left (ceil_bounds L).2 RowZeroReserveLift.r_pos
  have form : r*(((L:ℝ)+3)*p+1)=(L:ℝ)+3+r := by
    rw [show r*(((L:ℝ)+3)*p+1)=((L:ℝ)+3)*(r*p)+r by ring,r_p,mul_one]
  rw [form] at upper
  unfold RowZeroReserveLift.z
  exact ⟨by linarith,by linarith⟩

theorem gap_bounds (h L : ℕ) (hh : 32 ≤ h) : (h:ℝ)/3 ≤ H h-z L ∧ H h-z L ≤ h := by
  have hhR : (32:ℝ) ≤ h := by exact_mod_cast hh
  have h0 : 0 ≤ (h:ℝ) := by positivity
  have rz := r_numeric
  have zz := endpoint_bounds L
  have prodLow := mul_le_mul_of_nonneg_right rz.1.le h0
  have prodHigh := mul_le_mul_of_nonneg_right rz.2.le h0
  unfold RowZeroReserveLift.H
  constructor <;> linarith only [hhR,zz.1,zz.2,rz.1,rz.2,prodLow,prodHigh]

theorem endpoint_weight (L : ℕ) :
    Real.exp (rate p*(z L*p)) ≤ 10 := by
  obtain ⟨pLo,pHi⟩ := p_numeric
  have pp := p_pos
  have qp : 0 < 1-p := sub_pos.mpr p_lt_one
  have rPos := SparseBallot.rate_pos SparseBallot.oddsBias_half p_lt_one
  have yy : z L*p ≤ 21/5 := by
    have prod := mul_le_mul_of_nonneg_right (endpoint_bounds L).2.le pp.le
    have zEq : (5+r)*p=5*p+1 := by rw [add_mul,r_p]
    rw [zEq] at prod
    linarith
  have rateLe : rate p ≤ Real.log (43/25:ℝ) := by
    have rat : p/(1-p) ≤ (43/25:ℝ) := (div_le_iff₀ qp).mpr (by linarith)
    unfold SparseBallot.rate
    rw [←Real.log_div pp.ne' qp.ne']
    exact Real.strictMonoOn_log.monotoneOn (div_pos pp qp) (by norm_num : (0:ℝ) < 43/25) rat
  have small : (21/5:ℝ)*Real.log (43/25:ℝ) ≤ Real.log 10 := by
    have num : (43:ℕ)^21 ≤ 10^5*25^21 := by decide
    have real : ((43/25:ℝ)^21) ≤ (10:ℝ)^5 := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      exact_mod_cast num
    have log := Real.strictMonoOn_log.monotoneOn
      (by change 0 < (43/25:ℝ)^21; positivity)
      (by change 0 < (10:ℝ)^5; positivity) real
    rw [Real.log_pow,Real.log_pow] at log
    norm_num at log
    linarith
  have h1 := mul_le_mul_of_nonneg_left yy rPos.le
  have h2 := mul_le_mul_of_nonneg_right rateLe (by norm_num : (0:ℝ) ≤ 21/5)
  have all : rate p*(z L*p) ≤ Real.log 10 := by linarith
  simpa only [Real.exp_log (by norm_num : (0:ℝ) < 10)] using Real.exp_le_exp.mpr all

theorem rho_pos : 0 < rho := zero_lt_one.trans (SparseBallot.growth_gt_one p_pos p_lt_one)

theorem rho_le_two : rho ≤ 2 := by
  have q0 := sub_pos.mpr p_lt_one
  have bound {x : ℝ} (hx : 0 < x) :
      x*(-(Real.log 2+Real.log x)) ≤ 1/2-x := by
    have a : 0 < 1/(2*x) := by positivity
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos a) hx.le
    have e : Real.log (1/(2*x))=-(Real.log 2+Real.log x) := by
      rw [one_div,Real.log_inv,Real.log_mul (by norm_num : (2:ℝ)≠0) hx.ne']
    have ex : x*(1/(2*x)-1)=1/2-x := by field_simp
    rwa [e,ex] at b
  have f := bound p_pos
  have g := bound q0
  have last : -(p*Real.log p+(1-p)*Real.log (1-p)) ≤ Real.log 2 := by linarith only [f,g]
  change Real.exp (-(p*Real.log p+(1-p)*Real.log (1-p))) ≤ 2
  simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using Real.exp_le_exp.mpr last

theorem rho_eq_entropy_power : rho=Real.rpow 2 binaryEntropy := by
  change rho=(2:ℝ)^binaryEntropy
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  change Real.exp (-(p*Real.log p+(1-p)*Real.log (1-p))) =
    Real.exp (Real.log 2 * binaryEntropy)
  unfold SparseBallot.binaryEntropy
  congr 1
  have h : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  field_simp

private def rowZeroCRT (h : ℕ) :=
  Nat.chineseRemainder ((by decide : Nat.Coprime 2 243).pow_left (h-4)) 0 153

def rowZeroParameter (h : ℕ) : ℕ := ((rowZeroCRT h:ℕ)-153)/243

def rowZeroClass (h : ℕ) : ℕ := (10+16*rowZeroParameter h)%2^h

theorem rowZeroParameter_spec (h : ℕ) :
    rowZeroParameter h < 2^(h-4) ∧ 2^(h-4) ∣ 243*rowZeroParameter h+153 := by
  let M := (2:ℕ)^(h-4)
  let w := rowZeroCRT h
  have wp : (w:ℕ) < M*243 :=
    Nat.chineseRemainder_lt_mul _ _ _ (by dsimp [M]; positivity) (by decide)
  have wzero : (w:ℕ)≡0 [MOD M] := w.property.1
  have wcon : (w:ℕ)%243=153 := w.property.2
  have form : (w:ℕ)=243*((w:ℕ)/243)+153 := by
    have e := Nat.div_add_mod (w:ℕ) 243
    omega
  have eq : rowZeroParameter h=(w:ℕ)/243 := by
    change ((w:ℕ)-153)/243=(w:ℕ)/243
    omega
  have spec : 243*rowZeroParameter h+153=(w:ℕ) := by omega
  constructor
  · change rowZeroParameter h < M
    omega
  · change M ∣ 243*rowZeroParameter h+153
    rw [spec]
    exact Nat.modEq_zero_iff_dvd.mp wzero

/-- The chosen parameter is the unique residue in the stipulated interval. -/
theorem rowZeroParameter_unique (h u : ℕ) (hu : u < 2^(h-4)) (hd : 2^(h-4) ∣ 243*u+153) :
    u=rowZeroParameter h := by
  have a := Nat.modEq_zero_iff_dvd.mpr hd
  have b := Nat.modEq_zero_iff_dvd.mpr (rowZeroParameter_spec h).2
  have diff := Nat.ModEq.add_right_cancel' 153 (a.trans b.symm)
  have cop : Nat.Coprime (2^(h-4)) 243 := (by decide : Nat.Coprime 2 243).pow_left _
  exact (Nat.ModEq.cancel_left_of_coprime cop diff).eq_of_lt_of_lt hu (rowZeroParameter_spec h).1

#print axioms rowZeroParameter_spec
#print axioms endpoint_weight

end CollatzConjecture.RowZeroSharpConcentration


/-! The sharp row-zero lower estimate for an explicit original sparse residue. -/
namespace CollatzConjecture.RowZeroSharpConcentration

open Finset
open RowZeroReserveLift (r z H A)
open SparseBallot (rate originalWalk)

set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
attribute [local irreducible] TriplingMersenneSupport.paperRequests

open Classical in
noncomputable def rowZeroBandClass (h L : ℕ) : Finset ℕ :=
  (Ico (2^L) (2^(L+1))).filter
    (fun B => B%2^h=rowZeroClass h ∧ TriplingMersenneSupport.S B)

private theorem total_weight (n a : ℕ) (ha : a ≤ n) :
    p^a*(1-p)^(n-a)*rho^n=Real.exp (rate p*((a:ℝ)-p*n)) := by
  let s := List.replicate a true++List.replicate (n-a) false
  have len : s.length=n := by simp [s,Nat.add_sub_of_le ha]
  have cnt : s.count true=a := by simp [s,List.count_replicate]
  have eq := SparseBallot.weight_times_growth p p_pos p_lt_one s
  change originalWalk.weight s*rho^s.length=Real.exp (rate p*originalWalk.displacement s) at eq
  rw [SparseBallot.Walk.weight_count,SparseBallot.original_displacement,cnt,len] at eq
  exact eq

/-- The prescribed residue contains the stated number of original sparse parents in every eligible band. -/
theorem sharp_row_zero_lower (h L : ℕ) (hh : 32 ≤ h) (hL : 100*(h+10)^2+h+4 ≤ L) :
    (h:ℝ)*p^h*rho^L/(1250*Real.rpow (L:ℝ) (3/2)) ≤ (rowZeroBandClass h L).card := by
  classical
  let m := L-h-4
  let n := L-2
  let k := A L-(h+1)
  let D := H h-z L
  let P := p^(h+1)*(1-p)
  let tail := p^k*(1-p)^(m-k)
  let B := (rowZeroBandClass h L).card
  have pp := p_pos
  have rp := rho_pos
  have qpos : 0 < 1-p := sub_pos.mpr p_lt_one
  have Ppos : 0 < P := by dsimp [P]; positivity
  have tpos : 0 < tail := by dsimp [tail]; positivity
  have hsmall : h+4 ≤ L := by omega
  have mLarge : 100*(h+10)^2 ≤ m := by dsimp [m]; omega
  have mf : m+h+4=L := by dsimp [m]; omega
  have np : n=m+(h+2) := by dsimp [n]; omega
  have Lp : 0 < L := by omega
  have mpos : 0 < m := (by positivity : 0 < 100*(h+10)^2).trans_le mLarge
  have mRpos : 0 < (m:ℝ) := by exact_mod_cast mpos
  have DL : (h:ℝ)/3 ≤ D := (gap_bounds h L hh).1
  have DU : D ≤ h := (gap_bounds h L hh).2
  have Dpos : 0 < D := by
    have ph : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
    exact (div_pos ph (by norm_num)).trans_le DL
  have kA : h+1 ≤ A L := by
    have poly : h+1 ≤ (h+10)^2 := by
      rw [pow_two]
      exact (show h+1 ≤ h+10 by omega).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < h+10))
    have mlo : h+1 ≤ m := poly.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans mLarge)
    have capacity : 2*(h+1) ≤ L := by omega
    have cast : (2:ℝ)*((h:ℝ)+1) ≤ L := by exact_mod_cast capacity
    have rhs := mul_le_mul_of_nonneg_left SparseBallot.oddsBias_half.le (by positivity : 0 ≤ (L:ℝ)+3)
    have compatible : (h:ℝ)+1 ≤ (A L:ℝ) := by linarith [cast,rhs,(ceil_bounds L).1]
    exact_mod_cast compatible
  have Aform : A L=k+(h+1) := (Nat.sub_add_cancel kA).symm
  have shift : z L-H h=r*(k:ℝ)-(m:ℝ) := by
    have eq₁ : (A L:ℝ)=(k:ℝ)+(h:ℝ)+1 := by exact_mod_cast Aform
    have eq₂ : (m:ℝ)+(h:ℝ)+4=L := by exact_mod_cast mf
    unfold RowZeroReserveLift.z RowZeroReserveLift.H
    rw [eq₁,←eq₂]
    ring
  have kNearEq : (k:ℝ)-(m:ℝ)*p=(z L-H h)*p := by
    rw [shift,sub_mul,show r*(k:ℝ)*p=(k:ℝ)*(r*p) by ring,r_p,mul_one]
  have kp_lt : (k:ℝ) < (m:ℝ)*p := by
    have e : (z L-H h)*p < 0 := mul_neg_of_neg_of_pos (by dsimp [D] at Dpos; linarith) p_pos
    linarith only [kNearEq,e]
  have km : k < m := by
    have lt := kp_lt.trans (by simpa only [mul_one] using mul_lt_mul_of_pos_left p_lt_one mRpos)
    exact_mod_cast lt
  have near : |(k:ℝ)-(m:ℝ)*p| ≤ (h:ℝ)+10 := by
    rw [abs_of_neg (sub_neg.mpr kp_lt),kNearEq]
    have size : D*p ≤ h := (mul_le_mul_of_nonneg_right DU p_pos.le).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left p_lt_one.le (show 0 ≤ (h:ℝ) by positivity))
    dsimp [D] at size
    nlinarith only [size]
  have exactBinomial : 1/(2*Real.sqrt (m:ℝ)) ≤ (m.choose k:ℝ)*tail := by
    have b := RowZeroBinomialPoint.binomial_point h m k mLarge near
    simpa only [tail,p,SparseBallot.oddsBias,mul_assoc] using b
  have invariant : tail*P*rho^n ≤ 10 := by
    have totalle : A L ≤ n := by omega
    have rem : n-A L=(m-k)+1 := by omega
    have expForm : ((A L:ℝ)-p*n)=z L*p := by
      have v : (n:ℝ)=(L:ℝ)-2 := by
        have cast : (n:ℝ)+2=L := by exact_mod_cast (show n+2=L by dsimp [n]; omega)
        linarith
      unfold RowZeroReserveLift.z
      rw [v,sub_mul,show r*(A L:ℝ)*p=(A L:ℝ)*(r*p) by ring,r_p,mul_one]
      ring
    calc
      tail*P*rho^n=p^(A L)*(1-p)^(n-A L)*rho^n := by
        rw [rem,Aform,pow_add,pow_succ]
        dsimp [tail,P]
        ring
      _ = Real.exp (rate p*(z L*p)) := by rw [total_weight n (A L) totalle,expForm]
      _ ≤ _ := endpoint_weight L
  have par : rowZeroParameter h < 2^(h-4) ∧ 2^(h-4)∣243*rowZeroParameter h+153 :=
    rowZeroParameter_spec h
  have lift : (reserveWords h L m).card ≤ B := by
    have bound := RowZeroReserveLift.reserve_lift_card (h:=h) (L:=L)
      (u:=rowZeroParameter h) (by omega) hsmall par.2 par.1
    unfold B m
    convert bound using 2 <;> ext x <;>
      simp only [rowZeroBandClass,rowZeroClass,reserveWords,Finset.mem_filter] <;>
      first
      | exact @Finset.mem_filter _ _ _ _ _
      | exact (@Finset.mem_filter _ _ _ _ _).symm
      | exact (@Finset.mem_filter _ _ _ _ _).trans (@Finset.mem_filter _ _ _ _ _).symm
  have count : D*(m.choose k:ℝ) ≤ (m:ℝ)*(B:ℝ) := by
    obtain ⟨s,ms⟩ := Nat.exists_eq_succ_of_ne_zero mpos.ne'
    change m = s+1 at ms
    have ints : k ≤ s+1 := by rw [←ms]; exact km.le
    have form : z L-H h=r*(k:ℝ)-((s+1:ℕ):ℝ) := by rwa [←ms]
    have first := reserveWordCount h L s k ints form rfl
    rw [←ms] at first
    exact first.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lift) mRpos.le)
  let K := Real.sqrt (m:ℝ)
  have Kp : 0 < K := Real.sqrt_pos.mpr mRpos
  have bound₀ : D/(2*K) ≤ (m:ℝ)*(B:ℝ)*tail := by
    have one := mul_le_mul_of_nonneg_left exactBinomial Dpos.le
    have two := mul_le_mul_of_nonneg_right count tpos.le
    rw [←mul_div_assoc,mul_one,←mul_assoc] at one
    exact one.trans two
  have bound₁ := (div_le_iff₀ (by positivity : 0 < 2*K)).mp bound₀
  have bound₂ := mul_le_mul_of_nonneg_right bound₁ (show 0 ≤ P*rho^n by positivity)
  have Bnn : 0 ≤ (B:ℝ) := Nat.cast_nonneg B
  have bound₃ := mul_le_mul_of_nonneg_left invariant
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Kp.le) (mul_nonneg mRpos.le Bnn))
  have core : D*P*rho^n ≤ 20*K*(m:ℝ)*(B:ℝ) := by
    linarith only [bound₂,bound₃]
  have lowH : (h:ℝ) ≤ 3*D := by linarith only [DL]
  have lowP : p^h ≤ 5*P := by
    have prod := mul_le_mul_of_nonneg_right p_q_bound (show 0 ≤ p^h by positivity)
    dsimp [P]
    rw [pow_succ]
    linarith only [prod]
  have lowR : rho^L ≤ 4*rho^n := by
    have Ln : L=n+2 := by dsimp [n]; omega
    rw [Ln,pow_add]
    have s : rho^2 ≤ 4 := by
      simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ rho_pos.le rho_le_two 2
    exact (mul_le_mul_of_nonneg_left s (by positivity)).trans_eq (mul_comm _ _)
  have first := mul_le_mul lowH lowP (by positivity) (by positivity)
  have second := mul_le_mul first lowR (by positivity) (by positivity)
  have out : (h:ℝ)*p^h*rho^L ≤ 1200*K*(m:ℝ)*(B:ℝ) := by
    have scaled := mul_le_mul_of_nonneg_left core (by norm_num : (0:ℝ) ≤ 60)
    linarith only [second,scaled]
  have mLe : (m:ℝ) ≤ L := by exact_mod_cast (show m ≤ L by omega)
  have KLe : K ≤ Real.sqrt (L:ℝ) := Real.sqrt_le_sqrt mLe
  have widen : K*(m:ℝ) ≤ Real.sqrt (L:ℝ)*(L:ℝ) :=
    mul_le_mul KLe mLe mRpos.le (Real.sqrt_nonneg _)
  have widen' := mul_le_mul_of_nonneg_right widen (mul_nonneg (by norm_num : (0:ℝ) ≤ 1200) Bnn)
  have ep : (L:ℝ)^(3/2:ℝ)=Real.sqrt (L:ℝ)*(L:ℝ) := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add (by exact_mod_cast Lp),Real.rpow_one,
      ←Real.sqrt_eq_rpow]
  change (h:ℝ)*p^h*rho^L/(1250*((L:ℝ)^(3/2:ℝ))) ≤ (B:ℝ)
  have LP : 0 < (L:ℝ) := by exact_mod_cast Lp
  rw [ep,div_le_iff₀ (by positivity)]
  have residue : 0 ≤ Real.sqrt (L:ℝ)*(L:ℝ)*(B:ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) LP.le) Bnn
  linarith only [out,widen',residue]

#print axioms sharp_row_zero_lower

end CollatzConjecture.RowZeroSharpConcentration
