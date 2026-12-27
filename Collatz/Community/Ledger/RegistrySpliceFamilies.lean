import Collatz.Community.Ledger.RegistrySpliceCounting
import Collatz.Community.Ledger.RegistryHeightWordBridge

/-! Word families realizing the numerical input and output counts. -/
namespace CollatzConjecture.RegistrySpliceFamilies
open RegistryHeightWordBridge RegistryTransferNumerics RegistryEndpointCounts
open RegistryBallotWords RegistrySplicePrice Finset

noncomputable def all (m : ℕ) := family (fun _ _ => true) m

theorem mem_all {w : List Bool} {m : ℕ} : w ∈ all m ↔ w.length=m := by
  rw [all,mem_family]
  exact ⟨And.left,fun h => ⟨h,fun _ _ _ => rfl⟩⟩

private theorem all_card (m : ℕ) : (all m).card=2^m := by
  classical
  unfold all family
  rw [Finset.card_image_of_injOn]
  · have same : ((shell m).filter fun n => FullHorizonOccupancy.prefixPass (fun _ _ => true) m n=true)=shell m := by
      apply Finset.filter_true_of_mem
      intro n _
      exact FullHorizonOccupancy.prefixPass_of_all _ _ _ (by simp)
    rw [same,shell,Nat.card_Ico,pow_succ];omega
  · intro n hn v hv e
    exact shell_injective m (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hv).1 e

noncomputable def inputs (R i : ℕ) : Finset (List Bool) :=
  if i < 2 then selected (weakGate (low (i+1):ℚ)) R (fun _ => true) else all R

theorem inputs_card (R i : ℕ) : (inputs R i).card=inputCount R i := by
  unfold inputs inputCount
  split
  · exact card_selected ..
  · exact all_card ..

noncomputable def heads (a b o : ℕ) : Finset (List Bool) := by
  classical
  exact ((family headPart (b-8)).filter (fun v => sourceStart a o < slope (fixed++v))).image (fixed++·)

noncomputable def tails (a o R lo : ℕ) (h : List Bool) : Finset (List Bool) :=
  let s := (lo:ℚ)*(slope h/sourceStart a o)
  selected (strictGate s) R (endGate s R)

theorem head_mem {a b o : ℕ} {h : List Bool} (hit : h ∈ heads a b o) :
    ∃ v ∈ family headPart (b-8), sourceStart a o < slope (fixed++v) ∧ h=fixed++v := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨mem,pass⟩ := Finset.mem_filter.mp hv
  exact ⟨v,mem,pass,rfl⟩

theorem head_shape {a b o : ℕ} {h : List Bool} (hit : h ∈ heads a b o) :
    h.length=6+(b-8) ∧ h.take 6=fixed ∧ Strict 1 h ∧ sourceStart a o < slope h := by
  obtain ⟨v,mem,pass,rfl⟩ := head_mem hit
  obtain ⟨len,strict⟩ := mem_family.mp mem
  refine ⟨by simp [len],?_,?_,pass⟩
  · change (fixed++v).take fixed.length=fixed
    exact List.take_left
  · apply strict_join fixed_strict
    rw [one_mul,fixed_slope]
    exact (strict_pass ..).mpr strict

theorem tail_shape {a o R lo : ℕ} {h t : List Bool} (hit : t ∈ tails a o R lo h) :
    t.length=R ∧ Strict ((lo:ℚ)*(slope h/sourceStart a o)) t ∧
      32 ≤ ((lo:ℚ)*(slope h/sourceStart a o))*slope t := by
  obtain ⟨len,pass,ep⟩ := mem_selected.mp hit
  refine ⟨len,(strict_pass ..).mpr pass,?_⟩
  simpa only [slope_eq_height,len] using of_decide_eq_true ep

private theorem sum_counts (F : Finset (List Bool)) (d : ℕ) (f : ℕ → ℕ)
    (bound : ∀ w ∈ F, w.count true ≤ d) : ∑ w ∈ F, f (w.count true)=
      ∑ j ∈ Finset.range (d+1), (F.filter fun w => w.count true=j).card*f j := by
  classical
  calc
    _ = ∑ w ∈ F, ∑ j ∈ Finset.range (d+1), if w.count true=j then f j else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      have good : w.count true ∈ Finset.range (d+1) := Finset.mem_range.mpr (by have h:=bound w hw;omega)
      simp [good]
    _ = ∑ j ∈ Finset.range (d+1), ∑ w ∈ F, if w.count true=j then f j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_filter]
      simp

theorem outputs_card (a b o R lo : ℕ) :
    ∑ h ∈ heads a b o, (tails a o R lo h).card=outputCount a b o R lo := by
  classical
  let d:=b-8
  let s:=sourceStart a o
  let F:=family headPart d
  let val := fun j : ℕ => 
    let h:=height (6+d) (5+j)
    let scale:=(lo:ℚ)*(h/s)
    if s < h then count (strictGate scale) R (endGate scale R) else 0
  have weight (w : List Bool) (mem : w ∈ F) : slope (fixed++w)=height (6+d) (5+w.count true) := by
    have len := (mem_family.mp mem).1
    rw [slope_eq_height,List.length_append,List.count_append,fixed_length,fixed_ones,len]
  have exactHead (j : ℕ) : (F.filter fun v => v.count true=j).card=headCount d j := by
    have eq : (F.filter fun v => v.count true=j)=selected headPart d (fun k => decide (k=j)) := by
      ext v
      simp [selected,F]
    rw [eq,card_selected];rfl
  calc
    _ = ∑ v ∈ F, val (v.count true) := by
      unfold heads
      rw [Finset.sum_image (by intro x _ y _ e;exact List.append_cancel_left e),Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      dsimp only [val]
      rw [weight v hv]
      by_cases h : s < height (6+d) (5+v.count true)
      · simp only [s] at h
        simp only [s,h,if_true,tails,card_selected,weight v hv]
      · simp only [s] at h
        simp only [s,h,if_false]
    _ = ∑ j ∈ Finset.range (d+1), (F.filter (fun w => w.count true=j)).card*val j := by
      apply sum_counts
      intro w mem
      exact (List.count_le_length ..).trans_eq (mem_family.mp mem).1
    _ = _ := by
      simp_rw [exactHead]
      unfold outputCount
      rw [←List.sum_toFinset _ List.nodup_range]
      have finite (k : ℕ) : (List.range k).toFinset = Finset.range k := by ext x;simp
      rw [finite]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [val,d,s]
      split <;> simp
/-- The short-range denominator in the published integer ballot DP is
a verified lower bound on the literal dyadic row-zero count. -/
theorem middle_denominator (d : ℕ) :
    count headPart d (endGate headStart d) ≤ (RegistryRowZeroWordCount.rowZeroBand (d+8)).card := by
  classical
  let W:=selected headPart d (endGate headStart d)
  let out:=W.image (fixed++·)
  have inj : out.card=W.card := by
    apply Finset.card_image_of_injective
    intro x y e
    exact List.append_cancel_left e
  have allgood (w : List Bool) (hw : w ∈ out) :
      RegistryRowZeroWordCount.Denominator (6+d) w := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨len,pass,ep⟩ := mem_selected.mp hv
    have endp : 32 ≤ headStart*slope v := by
      simpa only [slope_eq_height,len] using of_decide_eq_true ep
    apply den_of_price (by simp [len]) (show (fixed++v).take fixed.length=fixed from List.take_left)
    · apply strict_join fixed_strict
      rw [one_mul,fixed_slope]
      exact (strict_pass ..).mpr pass
    · rwa [slope_append,fixed_slope]
  have estimate := RegistryRowZeroWordCount.denominator_count (by omega : 6 ≤ 6+d) out allgood
  rwa [inj,show W.card=count headPart d (endGate headStart d) from card_selected ..,
    show 6+d+2=d+8 by omega] at estimate

end CollatzConjecture.RegistrySpliceFamilies


/-! A checked three-bin row price is enough at every arbitrary middle
length. It applies to the actual dyadic row-zero band. -/
namespace CollatzConjecture.RegistryAllLengthTransfer
open RegistrySpliceFamilies RegistrySpliceCounting RegistrySplicePrice
open RegistryHeightWordBridge RegistryTransferNumerics RegistryEndpointCounts
open RegistryBallotWords RegistryRowZeroWordCount

private theorem bin_of {x : ℚ} (one : 1 ≤ x) :
    ∃ i < 3, (low i:ℚ) ≤ x ∧ (i < 2 → x ≤ (low (i+1):ℚ)) := by
  by_cases h : x < 2
  · exact ⟨0,by decide,one,fun _ => h.le⟩
  by_cases h8 : x < 8
  · exact ⟨1,by decide,by exact le_of_not_gt h,fun _ => h8.le⟩
  exact ⟨2,by decide,by exact le_of_not_gt h8,by omega⟩

private theorem suffix_in_inputs {R bin : ℕ} {s : ℚ} {m t : List Bool}
    (len : t.length=R) (row : Weak s (m++t)) (small : bin < 3)
    (hi : bin < 2 → s*slope m ≤ (low (bin+1):ℚ)) : t ∈ inputs R bin := by
  unfold inputs
  split
  · rename_i early
    have base : (1:ℚ) ≤ (low (bin+1):ℚ) := by interval_cases bin <;> norm_num [low]
    exact mem_selected.mpr ⟨len,(weak_pass _ _ base).mp (weak_tail row (hi early)),rfl⟩
  · exact mem_all.mpr len

noncomputable def target (n : ℕ) : Finset (List Bool) := by
  classical
  exact (all n).filter (Denominator n)

theorem target_count (m : ℕ) (big : 6 ≤ m) : (target m).card ≤ (rowZeroBand (m+2)).card :=
  by
    classical
    exact denominator_count big _ (fun _ hw => (Finset.mem_filter.mp hw).2)

theorem row_word_bound (a b o R q price : ℕ) (approved : checkPrice a b o R price=true)
    (S : Finset (List Bool)) (size : ∀ w ∈ S, w.length=q+R)
    (pass : ∀ w ∈ S, Weak (sourceStart a o) w) :
    (S.card:ℚ) ≤ ((price:ℚ)/1000000)*(rowZeroBand (6+(b-8)+q+R+2)).card := by
  classical
  let s:=sourceStart a o
  let P:=6+(b-8)
  let n:=P+q+R
  let D:=target n
  have spos : 0 < s := by dsimp [s,sourceStart,height];positivity
  have factor : (0:ℚ) ≤ (price:ℚ)/1000000 := by positivity
  have bound : (S.card:ℚ) ≤ ((price:ℚ)/1000000)*D.card := by
    apply transfer S D P q _ factor
    intro m hm
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp hm
    have full := size w hw
    have mq : m.length=q := by rw [←eq,List.length_take,full,Nat.min_eq_left (by omega)]
    have weak : Weak s m := eq ▸ weak_take (pass w hw) q
    have one : 1 ≤ s*slope m := by simpa using weak m.length le_rfl
    obtain ⟨i,ir,lo,hi⟩ := bin_of one
    refine ⟨inputs R i,heads a b o,tails a o R (low i),?_,mq,?_,?_,?_⟩
    · intro v hv vm
      have form : m++v.drop q=v := by rw [←vm,List.take_append_drop]
      have h := pass v hv
      apply suffix_in_inputs (m:=m) (s:=s) (by simp [size v hv]) (by rwa [form]) ir hi
    · intro h hh
      exact (head_shape hh).1
    · intro h hh t ht
      obtain ⟨hlen,hpre,hst,hmargin⟩ := head_shape hh
      obtain ⟨tlen,tst,tend⟩ := tail_shape ht
      obtain ⟨strict,last⟩ := splice weak hst hmargin spos lo tst tend
      have len : (h++m++t).length=n := by simp [n,P,hlen,mq,tlen,Nat.add_assoc]
      have head : (h++m++t).take 6=fixed := by
        rw [List.append_assoc,List.take_append_of_le_length (by omega : 6 ≤ h.length),hpre]
      exact Finset.mem_filter.mpr ⟨mem_all.mpr len,den_of_price len head strict last⟩
    · rw [inputs_card]
      have v := bin_price approved ir
      rw [←outputs_card] at v
      simpa only [Nat.cast_sum] using v
  have small := target_count n (by dsimp [n,P];omega)
  exact bound.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast small) factor)

end CollatzConjecture.RegistryAllLengthTransfer
