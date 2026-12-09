import Collatz.Community.Ledger.ForwardEditObstruction
import Collatz.Community.Ledger.HV06MixedClockBands
import Collatz.Ledger.OddMergerObstruction

/-! Actual ordinary edit scripts and their clock/odd-count column data for
the existing HV06 Last Exit part. No typical-source or witness-mass theorem
is assumed or claimed by this adapter. -/

namespace CollatzConjecture.HV06ScriptColumns

open ForwardWordScripts Finset

def Reduced {w v : List ℕ} : EditScript w v → Prop
  | .done => True
  | .keep _ s => Reduced s
  | .substitute a b s => a ≠ b ∧ Reduced s
  | .delete _ s => Reduced s
  | .insert _ s => Reduced s

theorem distance_nil_left (v : List ℕ) :
    ZeroCreditCounterexample.editDistance [] v=v.length := by
  rw [ZeroCreditCounterexample.editDistance]

theorem distance_nil_right (w : List ℕ) :
    ZeroCreditCounterexample.editDistance w []=w.length := by
  cases w <;> simp [ZeroCreditCounterexample.editDistance]

/-- The given ordinary Levenshtein distance is realized by an actual script;
equal substitutions are free matches, and all trailing edits are retained. -/
theorem exists_reduced_optimal (w v : List ℕ) :
    ∃ s : EditScript w v, Reduced s ∧ s.cost=ZeroCreditCounterexample.editDistance w v := by
  cases w with
  | nil =>
    cases v with
    | nil => exact ⟨.done, trivial, by simp [EditScript.cost,distance_nil_left]⟩
    | cons b v =>
      obtain ⟨s,hs,hc⟩ := exists_reduced_optimal [] v
      refine ⟨.insert b s,hs,?_⟩
      simpa only [EditScript.cost,distance_nil_left,List.length_cons] using congrArg (fun k => k+1) hc
  | cons a w =>
    cases v with
    | nil =>
      obtain ⟨s,hs,hc⟩ := exists_reduced_optimal w []
      refine ⟨.delete a s,hs,?_⟩
      simpa only [EditScript.cost,distance_nil_right,List.length_cons] using congrArg (fun k => k+1) hc
    | cons b v =>
      by_cases h0 : (if a=b then 0 else 1)+ZeroCreditCounterexample.editDistance w v ≤
          min (1+ZeroCreditCounterexample.editDistance w (b::v)) (1+ZeroCreditCounterexample.editDistance (a::w) v)
      · obtain ⟨s,hs,hc⟩ := exists_reduced_optimal w v
        by_cases hab : a=b
        · subst b
          refine ⟨.keep a s,hs,?_⟩
          change s.cost=ZeroCreditCounterexample.editDistance (a::w) (a::v)
          rw [ZeroCreditCounterexample.editDistance,min_eq_left h0]
          simpa using hc
        · refine ⟨.substitute a b s,⟨hab,hs⟩,?_⟩
          rw [EditScript.cost,ZeroCreditCounterexample.editDistance,min_eq_left h0,ite_eq_right hab]
          omega
      · have hmin : min (1+ZeroCreditCounterexample.editDistance w (b::v))
            (1+ZeroCreditCounterexample.editDistance (a::w) v) ≤
            (if a=b then 0 else 1)+ZeroCreditCounterexample.editDistance w v :=
          le_of_lt (lt_of_not_ge h0)
        by_cases hd : 1+ZeroCreditCounterexample.editDistance w (b::v) ≤
            1+ZeroCreditCounterexample.editDistance (a::w) v
        · obtain ⟨s,hs,hc⟩ := exists_reduced_optimal w (b::v)
          refine ⟨.delete a s,hs,?_⟩
          rw [EditScript.cost,ZeroCreditCounterexample.editDistance,min_eq_right hmin,min_eq_left hd]
          omega
        · obtain ⟨s,hs,hc⟩ := exists_reduced_optimal (a::w) v
          refine ⟨.insert b s,hs,?_⟩
          rw [EditScript.cost,ZeroCreditCounterexample.editDistance,min_eq_right hmin,
            min_eq_right (le_of_lt (lt_of_not_ge hd))]
          omega
termination_by w.length+v.length
decreasing_by
  all_goals simp_wf
  omega

structure Column where
  leftGap : Option ℕ
  rightGap : Option ℕ
  paid : Bool
  deriving DecidableEq

def Column.empty : Column := ⟨none,none,false⟩
def Column.leftWord (c : Column) : List ℕ := c.leftGap.toList
def Column.rightWord (c : Column) : List ℕ := c.rightGap.toList
def Column.cost (c : Column) : ℕ := if c.paid then 1 else 0
def Column.leftClock (c : Column) : ℕ := c.leftWord.sum
def Column.rightClock (c : Column) : ℕ := c.rightWord.sum
def Column.leftOdds (c : Column) : ℕ := c.leftWord.length
def Column.rightOdds (c : Column) : ℕ := c.rightWord.length

def columns {w v : List ℕ} : EditScript w v → List Column
  | .done => []
  | .keep a s => ⟨some a,some a,false⟩::columns s
  | .substitute a b s => ⟨some a,some b,true⟩::columns s
  | .delete a s => ⟨some a,none,true⟩::columns s
  | .insert b s => ⟨none,some b,true⟩::columns s

theorem columns_left_word {w v : List ℕ} (s : EditScript w v) :
    (columns s).flatMap Column.leftWord = w := by
  induction s <;> simp_all [columns,Column.leftWord]

theorem columns_right_word {w v : List ℕ} (s : EditScript w v) :
    (columns s).flatMap Column.rightWord = v := by
  induction s <;> simp_all [columns,Column.rightWord]

theorem columns_cost {w v : List ℕ} (s : EditScript w v) :
    ((columns s).map Column.cost).sum=s.cost := by
  induction s <;> simp_all [columns,Column.cost,EditScript.cost,Nat.add_comm]

def leftPrefix (c : List Column) (n : ℕ) : List ℕ :=
  (c.take n).flatMap Column.leftWord
def rightPrefix (c : List Column) (n : ℕ) : List ℕ :=
  (c.take n).flatMap Column.rightWord
def leftClock (c : List Column) (n : ℕ) : ℕ := (leftPrefix c n).sum
def rightClock (c : List Column) (n : ℕ) : ℕ := (rightPrefix c n).sum
def leftOdds (c : List Column) (n : ℕ) : ℕ := (leftPrefix c n).length
def rightOdds (c : List Column) (n : ℕ) : ℕ := (rightPrefix c n).length

def columnAt (cols : List Column) (n : ℕ) : Column := (cols[n]?).getD Column.empty

theorem leftPrefix_succ (cols : List Column) (n : ℕ) :
    leftPrefix cols (n+1)=leftPrefix cols n++(columnAt cols n).leftWord := by
  simp only [leftPrefix,List.take_add_one,List.flatMap_append]
  cases h : cols[n]? with
  | none => simp [h,columnAt,Column.empty,Column.leftWord]
  | some x => simp [h,columnAt]

theorem rightPrefix_succ (cols : List Column) (n : ℕ) :
    rightPrefix cols (n+1)=rightPrefix cols n++(columnAt cols n).rightWord := by
  simp only [rightPrefix,List.take_add_one,List.flatMap_append]
  cases h : cols[n]? with
  | none => simp [h,columnAt,Column.empty,Column.rightWord]
  | some x => simp [h,columnAt]

theorem leftClock_succ (c : List Column) (n : ℕ) :
    leftClock c (n+1)=leftClock c n+(columnAt c n).leftClock := by
  simp only [leftClock,leftPrefix_succ,List.sum_append,Column.leftClock]

theorem leftOdds_succ (c : List Column) (n : ℕ) :
    leftOdds c (n+1)=leftOdds c n+(columnAt c n).leftOdds := by
  simp only [leftOdds,leftPrefix_succ,List.length_append,Column.leftOdds]

theorem rightClock_succ (c : List Column) (n : ℕ) :
    rightClock c (n+1)=rightClock c n+(columnAt c n).rightClock := by
  simp only [rightClock,rightPrefix_succ,List.sum_append,Column.rightClock]

theorem rightOdds_succ (c : List Column) (n : ℕ) :
    rightOdds c (n+1)=rightOdds c n+(columnAt c n).rightOdds := by
  simp only [rightOdds,rightPrefix_succ,List.length_append,Column.rightOdds]

theorem leftClock_mono (c : List Column) : Monotone (leftClock c) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [leftClock_succ]
  omega

theorem leftOdds_mono (c : List Column) : Monotone (leftOdds c) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [leftOdds_succ]
  omega

theorem prefix_is_word_take {w v : List ℕ} (s : EditScript w v) (n : ℕ) :
    leftPrefix (columns s) n = w.take (leftOdds (columns s) n) ∧
    rightPrefix (columns s) n = v.take (rightOdds (columns s) n) := by
  have hl : leftPrefix (columns s) n++((columns s).drop n).flatMap Column.leftWord=w := by
    rw [leftPrefix,←List.flatMap_append,List.take_append_drop,columns_left_word]
  have hr : rightPrefix (columns s) n++((columns s).drop n).flatMap Column.rightWord=v := by
    rw [rightPrefix,←List.flatMap_append,List.take_append_drop,columns_right_word]
  constructor
  · calc
      _ = (leftPrefix (columns s) n++((columns s).drop n).flatMap Column.leftWord).take
          (leftOdds (columns s) n) := by simp only [leftOdds,List.take_left]
      _ = _ := congrArg (fun z => z.take (leftOdds (columns s) n)) hl
  · calc
      _ = (rightPrefix (columns s) n++((columns s).drop n).flatMap Column.rightWord).take
          (rightOdds (columns s) n) := by simp only [rightOdds,List.take_left]
      _ = _ := congrArg (fun z => z.take (rightOdds (columns s) n)) hr

def paidList : ℕ → List Column → List ℕ
  | _,[] => []
  | i,c::cs => if c.paid then i::paidList (i+1) cs else paidList (i+1) cs

def paidPositions (c : List Column) : Finset ℕ := (paidList 0 c).toFinset

theorem paidList_length (i : ℕ) (c : List Column) :
    (paidList i c).length=(c.map Column.cost).sum := by
  induction c generalizing i with
  | nil => rfl
  | cons x c ih => cases hp : x.paid <;> simp [paidList,Column.cost,hp,ih,Nat.add_comm]

theorem paid_card_le_cost {w v : List ℕ} (s : EditScript w v) :
    (paidPositions (columns s)).card ≤ s.cost := by
  calc
    _ ≤ (paidList 0 (columns s)).length := List.toFinset_card_le _
    _ = ((columns s).map Column.cost).sum := paidList_length _ _
    _ = _ := columns_cost s

/-- The residual and clock of the FIRST word, at actual alignment columns. -/
def residual (c : List Column) (L α : ℝ) (n : ℕ) : ℝ :=
  L-(leftClock c n:ℝ)+α*(leftOdds c n:ℝ)

def clock (c : List Column) (n : ℕ) : ℝ := (leftClock c n:ℝ)

def CountBand (c : List Column) (B : ℝ) : Prop :=
  ∀ m n : ℕ, m ≤ n →
    (99/200:ℝ)*(clock c n-clock c m)-B ≤ (leftOdds c n:ℝ)-leftOdds c m ∧
    (leftOdds c n:ℝ)-leftOdds c m ≤ (101/200:ℝ)*(clock c n-clock c m)+B

theorem residual_step (c : List Column) (L α G : ℝ) (hα : 0 ≤ α)
    (hG : ∀ n, ((columnAt c n).leftClock:ℝ) ≤ G) (n : ℕ) :
    residual c L α n-residual c L α (n+1) ≤ G := by
  simp only [residual,leftClock_succ,leftOdds_succ,Nat.cast_add]
  have ho : 0 ≤ ((columnAt c n).leftOdds:ℝ) := Nat.cast_nonneg _
  nlinarith [hG n,mul_nonneg hα ho]

/-- The rational drift constants needed by the accepted sparse-band
theorem follow from the actual column odd-count band. -/
theorem residual_drift (c : List Column) (L α B E : ℝ)
    (hα0 : (19/12:ℝ) ≤ α) (hα1 : α ≤ 8/5)
    (hB : 0 ≤ B) (hE : (8/5:ℝ)*B ≤ E) (hc : CountBand c B)
    (m n : ℕ) (hmn : m ≤ n) :
    (19/100:ℝ)*(clock c n-clock c m)-E ≤ residual c L α m-residual c L α n ∧
    residual c L α m-residual c L α n ≤ (224/1000:ℝ)*(clock c n-clock c m)+E := by
  have ht : 0 ≤ clock c n-clock c m := by
    have hh : (leftClock c m:ℝ) ≤ leftClock c n := by exact_mod_cast leftClock_mono c hmn
    exact sub_nonneg.mpr hh
  obtain ⟨hlo,hhi⟩ := hc m n hmn
  have hα : 0 ≤ α := by linarith
  have hlow := mul_le_mul_of_nonneg_left hlo hα
  have hhigh := mul_le_mul_of_nonneg_left hhi hα
  have hAB : α*B ≤ E := (mul_le_mul_of_nonneg_right hα1 hB).trans hE
  have hcoeflo : (19/100:ℝ) ≤ 1-α*(101/200) := by linarith
  have hcoefhi : 1-α*(99/200) ≤ (224/1000:ℝ) := by linarith
  have hl := mul_le_mul_of_nonneg_right hcoeflo ht
  have hu := mul_le_mul_of_nonneg_right hcoefhi ht
  unfold residual clock at *
  constructor <;> nlinarith

/-- Concrete script specialization of the existing all-C band's finite
selection theorem. All event counts refer to original alignment columns. -/
theorem actual_sparse_band {w v : List ℕ} (s : EditScript w v)
    {q Q : ℕ} (hq : 0 < q) (b : ℕ → ℝ) (L α B E : ℝ)
    (hcost : s.cost ≤ q*Q) (hE : 0 ≤ E)
    (hα0 : (19/12:ℝ) ≤ α) (hα1 : α ≤ 8/5) (hB : 0 ≤ B)
    (hBE : (8/5:ℝ)*B ≤ E) (hgap : ∀ n, ((columnAt (columns s) n).leftClock:ℝ) ≤ E)
    (hband : CountBand (columns s) B)
    (hhalf : ∀ i < q, b (i+1)=b i/2)
    (hstart : ∀ i ≤ q, b i ≤ L)
    (hscale : ∀ i < q, E ≤ b i/1000)
    (hcross : ∀ i ≤ q, ∃ n, residual (columns s) L α n ≤ b i) :
    ∃ i < q, ∃ m n : ℕ,
      m=MixedGeometricBands.firstBelow (residual (columns s) L α) (b i) ∧
      n=MixedGeometricBands.firstBelow (residual (columns s) L α) (b (i+1)) ∧ m ≤ n ∧
      b i-E ≤ residual (columns s) L α m ∧ residual (columns s) L α m ≤ b i ∧
      b i/2-E ≤ residual (columns s) L α n ∧ residual (columns s) L α n ≤ b i/2 ∧
      (22/10:ℝ)*b i ≤ clock (columns s) n-clock (columns s) m ∧
      clock (columns s) n-clock (columns s) m ≤ (27/10:ℝ)*b i ∧
      ((paidPositions (columns s)).filter (fun a => m ≤ a ∧ a < n)).card ≤ Q := by
  apply MixedGeometricBands.exists_sparse_band hq b (residual (columns s) L α)
    (clock (columns s)) (paidPositions (columns s))
    ((paid_card_le_cost s).trans hcost) hE hhalf
  · simpa [residual,leftClock,leftOdds,leftPrefix] using hstart
  · exact hscale
  · exact hcross
  · exact residual_step (columns s) L α E (by linarith) hgap
  · exact residual_drift (columns s) L α B E hα0 hα1 hB hBE hband

theorem left_clock_prefix {w v : List ℕ} (s : EditScript w v) (n : ℕ) :
    leftClock (columns s) n=(w.take (leftOdds (columns s) n)).sum := by
  unfold leftClock
  rw [(prefix_is_word_take s n).1]

theorem right_clock_prefix {w v : List ℕ} (s : EditScript w v) (n : ℕ) :
    rightClock (columns s) n=(v.take (rightOdds (columns s) n)).sum := by
  unfold rightClock
  rw [(prefix_is_word_take s n).2]

theorem left_clock_le_word {w v : List ℕ} (s : EditScript w v) (n : ℕ) :
    leftClock (columns s) n ≤ w.sum := by
  rw [left_clock_prefix]
  have hh : (w.take (leftOdds (columns s) n)).sum+
      (w.drop (leftOdds (columns s) n)).sum=w.sum := by
    rw [←List.sum_append,List.take_append_drop]
  omega

/-- Column odd counts are the ACTUAL shortcut odd counts, including a
column that consumes only the other word and every terminal/trailing edit. -/
theorem actual_left_odd_count {z u : ℕ} {w v : List ℕ}
    (s : EditScript w v) (hw : AffineWord w u z)
    (hpositive : ∀ a ∈ w, 0 < a) (n : ℕ) :
    shortcutOddCount (leftClock (columns s) n) u=leftOdds (columns s) n := by
  have hp := ForwardWordPhases.prefix_affineWord hw (leftOdds (columns s) n)
  have hpos : ∀ a ∈ w.take (leftOdds (columns s) n), 0 < a :=
    fun a ha => hpositive a (List.mem_of_mem_take ha)
  have hs := ForwardWordSlope.shortcutSlope_affineWord hp hpos
  have hlen : (w.take (leftOdds (columns s) n)).length=leftOdds (columns s) n :=
    congrArg List.length (prefix_is_word_take s n).1.symm
  rw [shortcutSlope_eq_three_pow,←left_clock_prefix s n,hlen] at hs
  exact Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ)) hs

theorem actual_right_odd_count {z u : ℕ} {w v : List ℕ}
    (s : EditScript w v) (hv : AffineWord v u z)
    (hpositive : ∀ a ∈ v, 0 < a) (n : ℕ) :
    shortcutOddCount (rightClock (columns s) n) u=rightOdds (columns s) n := by
  have hp := ForwardWordPhases.prefix_affineWord hv (rightOdds (columns s) n)
  have hpos : ∀ a ∈ v.take (rightOdds (columns s) n), 0 < a :=
    fun a ha => hpositive a (List.mem_of_mem_take ha)
  have hs := ForwardWordSlope.shortcutSlope_affineWord hp hpos
  have hlen : (v.take (rightOdds (columns s) n)).length=rightOdds (columns s) n :=
    congrArg List.length (prefix_is_word_take s n).2.symm
  rw [shortcutSlope_eq_three_pow,←right_clock_prefix s n,hlen] at hs
  exact Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ)) hs

def TrajectoryBand (u T : ℕ) (B : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ T →
    (99/200:ℝ)*((b:ℝ)-a)-B ≤ (shortcutOddCount b u:ℝ)-shortcutOddCount a u ∧
    (shortcutOddCount b u:ℝ)-shortcutOddCount a u ≤ (101/200:ℝ)*((b:ℝ)-a)+B

theorem countBand_of_trajectory {z u : ℕ} {w v : List ℕ} (s : EditScript w v)
    (hw : AffineWord w u z) (hpositive : ∀ a ∈ w, 0 < a) {B : ℝ}
    (hband : TrajectoryBand u w.sum B) : CountBand (columns s) B := by
  intro m n hmn
  have hh := hband (leftClock (columns s) m) (leftClock (columns s) n)
    (leftClock_mono _ hmn) (left_clock_le_word s n)
  rw [actual_left_odd_count s hw hpositive m,actual_left_odd_count s hw hpositive n] at hh
  exact hh

theorem binary_log_three_bounds :
    (19/12:ℝ) ≤ Real.logb 2 3 ∧ Real.logb 2 3 ≤ 8/5 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := Real.log_le_log (by positivity : (0:ℝ) < 2^19)
    (by norm_num : (2:ℝ)^19 ≤ 3^12)
  have hhi := Real.log_le_log (by positivity : (0:ℝ) < 3^5)
    (by norm_num : (3:ℝ)^5 ≤ 2^8)
  rw [Real.log_pow,Real.log_pow] at hlo hhi
  unfold Real.logb
  constructor
  · apply (le_div_iff₀ h2).mpr
    norm_num at hlo
    nlinarith
  · apply (div_le_iff₀ h2).mpr
    norm_num at hhi
    nlinarith

theorem firstBelow_le_of {h : ℕ → ℝ} {b : ℝ} {n : ℕ} (hn : h n ≤ b) :
    MixedGeometricBands.firstBelow h b ≤ n := by
  classical
  unfold MixedGeometricBands.firstBelow
  split_ifs with he
  · exact Nat.find_min' he hn
  · exact Nat.zero_le n

theorem crossing_inside_script {w v : List ℕ} (s : EditScript w v)
    (L α b : ℝ) (hend : residual (columns s) L α (columns s).length ≤ b) :
    MixedGeometricBands.firstBelow (residual (columns s) L α) b ≤ (columns s).length :=
  firstBelow_le_of hend

theorem paidList_bounds {i a : ℕ} {c : List Column} (ha : a ∈ paidList i c) :
    i ≤ a ∧ a < i+c.length := by
  induction c generalizing i with
  | nil => simp [paidList] at ha
  | cons x c ih =>
    cases hp : x.paid
    · simp only [paidList,hp,Bool.false_eq_true,ite_false] at ha
      have hh := ih ha
      simp only [List.length_cons]
      omega
    · simp only [paidList,hp,ite_true,List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp
      · have hh := ih ha
        simp only [List.length_cons]
        omega

theorem paidPositions_subset_range (c : List Column) : paidPositions c ⊆ range c.length := by
  intro a ha
  have hh := paidList_bounds (by simpa only [paidPositions,List.mem_toFinset] using ha)
  exact mem_range.mpr (by simpa only [zero_add] using hh.2)

/-- Every column prefix is itself a concrete ordinary script with its
original budget. This is the bridge from full first-hit words to an early
cut; no hypothesis about the unresolved remainder of either word is used. -/
theorem prefix_script {w v : List ℕ} (s : EditScript w v) (n : ℕ) :
    ∃ t : EditScript (leftPrefix (columns s) n) (rightPrefix (columns s) n),
      t.cost ≤ s.cost ∧ (Reduced s → Reduced t) ∧ columns t=(columns s).take n := by
  induction s generalizing n with
  | done => cases n <;> exact ⟨.done,le_refl _,fun _ => trivial,rfl⟩
  | keep a s ih =>
    cases n with
    | zero => exact ⟨.done,Nat.zero_le _,fun _ => trivial,rfl⟩
    | succ n =>
      obtain ⟨t,hc,hr,hcols⟩ := ih n
      refine ⟨.keep a t,hc,hr,?_⟩
      exact congrArg (List.cons (⟨some a,some a,false⟩:Column)) hcols
  | substitute a b s ih =>
    cases n with
    | zero => exact ⟨.done,Nat.zero_le _,fun _ => trivial,rfl⟩
    | succ n =>
      obtain ⟨t,hc,hr,hcols⟩ := ih n
      refine ⟨.substitute a b t,Nat.add_le_add_right hc 1,?_,?_⟩
      · exact fun h => ⟨h.1,hr h.2⟩
      · exact congrArg (List.cons (⟨some a,some b,true⟩:Column)) hcols
  | delete a s ih =>
    cases n with
    | zero => exact ⟨.done,Nat.zero_le _,fun _ => trivial,rfl⟩
    | succ n =>
      obtain ⟨t,hc,hr,hcols⟩ := ih n
      refine ⟨.delete a t,Nat.add_le_add_right hc 1,hr,?_⟩
      exact congrArg (List.cons (⟨some a,none,true⟩:Column)) hcols
  | insert b s ih =>
    cases n with
    | zero => exact ⟨.done,Nat.zero_le _,fun _ => trivial,rfl⟩
    | succ n =>
      obtain ⟨t,hc,hr,hcols⟩ := ih n
      refine ⟨.insert b t,Nat.add_le_add_right hc 1,hr,?_⟩
      exact congrArg (List.cons (⟨none,some b,true⟩:Column)) hcols

theorem actual_left_state {z u : ℕ} {w v : List ℕ} (s : EditScript w v)
    (hw : AffineWord w u z) (hpositive : ∀ a ∈ w, 0 < a) (n : ℕ) :
    shortcutStep^[leftClock (columns s) n] u =
      ForwardWordPhases.phase w u (leftOdds (columns s) n) := by
  have hp := ForwardWordPhases.prefix_affineWord hw (leftOdds (columns s) n)
  have hs := InitialSiblingMerger.shortcut_of_affineWord hp
    (fun a ha => hpositive a (List.mem_of_mem_take ha))
  simpa only [←left_clock_prefix s n] using hs

theorem actual_right_state {z u : ℕ} {w v : List ℕ} (s : EditScript w v)
    (hv : AffineWord v u z) (hpositive : ∀ a ∈ v, 0 < a) (n : ℕ) :
    shortcutStep^[rightClock (columns s) n] u =
      ForwardWordPhases.phase v u (rightOdds (columns s) n) := by
  have hp := ForwardWordPhases.prefix_affineWord hv (rightOdds (columns s) n)
  have hs := InitialSiblingMerger.shortcut_of_affineWord hp
    (fun a ha => hpositive a (List.mem_of_mem_take ha))
  simpa only [←right_clock_prefix s n] using hs

theorem columns_word_gap_cap {w v : List ℕ} (s : EditScript w v) {G : ℝ}
    (hG : 0 ≤ G) (hw : ∀ a ∈ w, (a:ℝ) ≤ G) (hv : ∀ a ∈ v, (a:ℝ) ≤ G) :
    ∀ c ∈ columns s, (c.leftClock:ℝ) ≤ G ∧ (c.rightClock:ℝ) ≤ G := by
  induction s <;>
    simp_all [columns,Column.leftClock,Column.rightClock,Column.leftWord,Column.rightWord]

theorem columnAt_gap_cap {w v : List ℕ} (s : EditScript w v) {G : ℝ}
    (hG : 0 ≤ G) (hw : ∀ a ∈ w, (a:ℝ) ≤ G) (hv : ∀ a ∈ v, (a:ℝ) ≤ G) (n : ℕ) :
    ((columnAt (columns s) n).leftClock:ℝ) ≤ G ∧
      ((columnAt (columns s) n).rightClock:ℝ) ≤ G := by
  cases hn : (columns s)[n]? with
  | none => simpa [columnAt,hn,Column.empty,Column.leftClock,Column.rightClock,
      Column.leftWord,Column.rightWord] using And.intro hG hG
  | some c =>
    simpa only [columnAt,hn,Option.getD_some] using
      columns_word_gap_cap s hG hw hv c (List.mem_of_getElem? hn)

/-- An optimal reduced script has genuinely unequal slope profiles at
every paid column. Insertions and deletions differ in odd count; a paid
substitution differs in its actual division clock. -/
theorem columns_paid_unequal {w v : List ℕ} (s : EditScript w v) (hs : Reduced s) :
    ∀ c ∈ columns s, c.paid=true →
      (c.leftClock,c.leftOdds) ≠ (c.rightClock,c.rightOdds) := by
  induction s <;>
    simp_all [columns,Reduced,Column.leftClock,Column.rightClock,
      Column.leftOdds,Column.rightOdds,Column.leftWord,Column.rightWord]
  omega

/-! The restarted global band in the all-C paper is one percent, wider
than the half-percent within each local test. Keep both interfaces explicit. -/

def GlobalColumnBand (c : List Column) (B : ℝ) : Prop :=
  ∀ m n : ℕ, m ≤ n →
    (49/100:ℝ)*(clock c n-clock c m)-B ≤ (leftOdds c n:ℝ)-leftOdds c m ∧
    (leftOdds c n:ℝ)-leftOdds c m ≤ (51/100:ℝ)*(clock c n-clock c m)+B

def GlobalTrajectoryBand (u T : ℕ) (B : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ T →
    (49/100:ℝ)*((b:ℝ)-a)-B ≤ (shortcutOddCount b u:ℝ)-shortcutOddCount a u ∧
    (shortcutOddCount b u:ℝ)-shortcutOddCount a u ≤ (51/100:ℝ)*((b:ℝ)-a)+B

theorem globalBand_of_trajectory {z u : ℕ} {w v : List ℕ} (s : EditScript w v)
    (hw : AffineWord w u z) (hpositive : ∀ a ∈ w, 0 < a) {B : ℝ}
    (hband : GlobalTrajectoryBand u w.sum B) : GlobalColumnBand (columns s) B := by
  intro m n hmn
  have hh := hband (leftClock (columns s) m) (leftClock (columns s) n)
    (leftClock_mono _ hmn) (left_clock_le_word s n)
  rw [actual_left_odd_count s hw hpositive m,actual_left_odd_count s hw hpositive n] at hh
  exact hh

theorem binary_log_three_global_bounds :
    (84/53:ℝ) ≤ Real.logb 2 3 ∧ Real.logb 2 3 ≤ 65/41 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := Real.log_le_log (by positivity : (0:ℝ) < 2^84)
    (by norm_num : (2:ℝ)^84 ≤ 3^53)
  have hhi := Real.log_le_log (by positivity : (0:ℝ) < 3^41)
    (by norm_num : (3:ℝ)^41 ≤ 2^65)
  rw [Real.log_pow,Real.log_pow] at hlo hhi
  unfold Real.logb
  constructor
  · apply (le_div_iff₀ h2).mpr
    norm_num at hlo
    nlinarith
  · apply (div_le_iff₀ h2).mpr
    norm_num at hhi
    nlinarith

theorem residual_drift_global (c : List Column) (L α B E : ℝ)
    (hα0 : (84/53:ℝ) ≤ α) (hα1 : α ≤ 65/41)
    (hB : 0 ≤ B) (hE : (8/5:ℝ)*B ≤ E) (hc : GlobalColumnBand c B)
    (m n : ℕ) (hmn : m ≤ n) :
    (19/100:ℝ)*(clock c n-clock c m)-E ≤ residual c L α m-residual c L α n ∧
    residual c L α m-residual c L α n ≤ (224/1000:ℝ)*(clock c n-clock c m)+E := by
  have ht : 0 ≤ clock c n-clock c m := by
    have hh : (leftClock c m:ℝ) ≤ leftClock c n := by exact_mod_cast leftClock_mono c hmn
    exact sub_nonneg.mpr hh
  obtain ⟨hlo,hhi⟩ := hc m n hmn
  have hα : 0 ≤ α := by linarith
  have hlow := mul_le_mul_of_nonneg_left hlo hα
  have hhigh := mul_le_mul_of_nonneg_left hhi hα
  have hαupper : α ≤ (8/5:ℝ) := by linarith
  have hAB : α*B ≤ E := (mul_le_mul_of_nonneg_right hαupper hB).trans hE
  have hcoeflo : (19/100:ℝ) ≤ 1-α*(51/100) := by linarith
  have hcoefhi : 1-α*(49/100) ≤ (224/1000:ℝ) := by linarith
  have hl := mul_le_mul_of_nonneg_right hcoeflo ht
  have hu := mul_le_mul_of_nonneg_right hcoefhi ht
  unfold residual clock at *
  constructor <;> nlinarith

/-- The actual script specialization using exactly the one-percent global
band of the written all-C argument. Other hypotheses remain explicit. -/
theorem actual_sparse_band_global {w v : List ℕ} (s : EditScript w v)
    {q Q : ℕ} (hq : 0 < q) (b : ℕ → ℝ) (L α B E : ℝ)
    (hcost : s.cost ≤ q*Q) (hE : 0 ≤ E)
    (hα0 : (84/53:ℝ) ≤ α) (hα1 : α ≤ 65/41) (hB : 0 ≤ B)
    (hBE : (8/5:ℝ)*B ≤ E) (hgap : ∀ n, ((columnAt (columns s) n).leftClock:ℝ) ≤ E)
    (hband : GlobalColumnBand (columns s) B)
    (hhalf : ∀ i < q, b (i+1)=b i/2)
    (hstart : ∀ i ≤ q, b i ≤ L)
    (hscale : ∀ i < q, E ≤ b i/1000)
    (hcross : ∀ i ≤ q, ∃ n, residual (columns s) L α n ≤ b i) :
    ∃ i < q, ∃ m n : ℕ,
      m=MixedGeometricBands.firstBelow (residual (columns s) L α) (b i) ∧
      n=MixedGeometricBands.firstBelow (residual (columns s) L α) (b (i+1)) ∧ m ≤ n ∧
      b i-E ≤ residual (columns s) L α m ∧ residual (columns s) L α m ≤ b i ∧
      b i/2-E ≤ residual (columns s) L α n ∧ residual (columns s) L α n ≤ b i/2 ∧
      (22/10:ℝ)*b i ≤ clock (columns s) n-clock (columns s) m ∧
      clock (columns s) n-clock (columns s) m ≤ (27/10:ℝ)*b i ∧
      ((paidPositions (columns s)).filter (fun a => m ≤ a ∧ a < n)).card ≤ Q := by
  apply MixedGeometricBands.exists_sparse_band hq b (residual (columns s) L α)
    (clock (columns s)) (paidPositions (columns s))
    ((paid_card_le_cost s).trans hcost) hE hhalf
  · simpa [residual,leftClock,leftOdds,leftPrefix] using hstart
  · exact hscale
  · exact hcross
  · exact residual_step (columns s) L α E (by linarith) hgap
  · exact residual_drift_global (columns s) L α B E hα0 hα1 hB hBE hband

end CollatzConjecture.HV06ScriptColumns
