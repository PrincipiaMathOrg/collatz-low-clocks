import Collatz.Community.Ledger.HV06GenealogyScripts
import Collatz.Community.Ledger.HV06ScriptWitnessCuts

/-!
# Literal sparse-band extraction and affordable-witness localization

Supporting the existing HV06 task m-4d5251f32f34. No parent ownership is
changed. Full original word remainders and paid costs are retained.
-/

namespace CollatzConjecture.HV06SparseBandLocalization

open Finset Function FirstHitOddWords ForwardWordScripts HV06ScriptColumns
open HV06ScriptWitnessCuts HV06GenealogyScripts HV06ActualPackets

set_option maxHeartbeats 2500000

def concatScript {u v p q : List ℕ} (s : EditScript u v) (t : EditScript p q) :
    EditScript (u++p) (v++q) :=
  match s with
  | .done => t
  | .keep a s => .keep a (concatScript s t)
  | .substitute a b s => .substitute a b (concatScript s t)
  | .delete a s => .delete a (concatScript s t)
  | .insert b s => .insert b (concatScript s t)

theorem concatScript_cost {u v p q : List ℕ} (s : EditScript u v) (t : EditScript p q) :
    (concatScript s t).cost = s.cost+t.cost := by
  induction s <;> simp_all [concatScript,EditScript.cost,Nat.add_comm,Nat.add_left_comm]

/-- Every affordable local replacement remains affordable globally when the
actual outside scripts are restored. No unbudgeted word split is assumed. -/
theorem ordinary_witness_localization {p p' w v t t' : List ℕ} {K k : ℕ} {H : ℝ}
    (sp : EditScript p p') (st : EditScript t t')
    (hcost : sp.cost+k+st.cost ≤ K)
    (h : OrdinaryNoShortWitness K H (p++w++t) (p'++v++t')) :
    OrdinaryNoShortWitness k H w v := by
  intro a a' A U V B q q' sa sU sq hc hl hr hA hB hshort
  apply h (p++a) (p'++a') A U V B (q++t) (q'++t')
    (concatScript sp sa) sU (concatScript sq st)
  · simp only [concatScript_cost]
    omega
  · simp only [hl,List.append_assoc]
  · simp only [hr,List.append_assoc]
  · exact hA
  · exact hB
  · exact hshort

theorem paidList_nodup (i : ℕ) (cs : List Column) : (paidList i cs).Nodup := by
  induction cs generalizing i with
  | nil => simp [paidList]
  | cons c cs ih =>
    cases hp : c.paid
    · simpa only [paidList,hp,Bool.false_eq_true,ite_false] using ih (i+1)
    · simp only [paidList,hp,ite_true,List.nodup_cons]
      refine ⟨?_,ih (i+1)⟩
      intro hi
      have hb := paidList_bounds hi
      omega

theorem paidList_append (i : ℕ) (a b : List Column) :
    paidList i (a++b) = paidList i a++paidList (i+a.length) b := by
  induction a generalizing i with
  | nil => simp [paidList]
  | cons c a ih =>
    cases hp : c.paid <;>
      simp [paidList,hp,ih,Nat.add_comm,Nat.add_left_comm]

/-- The exact global paid indices inside three literal column blocks. -/
theorem paidList_middle (a b c : List Column) :
    (paidList 0 (a++b++c)).filter
      (fun i => decide (a.length ≤ i ∧ i < a.length+b.length)) = paidList a.length b := by
  rw [paidList_append,paidList_append]
  simp only [zero_add,List.filter_append,List.length_append]
  have hA : (paidList 0 a).filter
      (fun i => decide (a.length ≤ i ∧ i < a.length+b.length)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hb := paidList_bounds hi
    intro hk
    have hh := of_decide_eq_true hk
    omega
  have hB : (paidList a.length b).filter
      (fun i => decide (a.length ≤ i ∧ i < a.length+b.length)) = paidList a.length b := by
    apply List.filter_eq_self.mpr
    intro i hi
    have hb := paidList_bounds hi
    simpa only [decide_eq_true_eq] using hb
  have hC : (paidList (a.length+b.length) c).filter
      (fun i => decide (a.length ≤ i ∧ i < a.length+b.length)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hb := paidList_bounds hi
    intro hk
    have hh := of_decide_eq_true hk
    omega
  rw [hA,hB,hC]
  simp

theorem paid_middle_card (a b c : List Column) :
    ((paidPositions (a++b++c)).filter
      (fun i => a.length ≤ i ∧ i < a.length+b.length)).card = (b.map Column.cost).sum := by
  have hd := (paidList_nodup 0 (a++b++c)).filter
    (fun i => decide (a.length ≤ i ∧ i < a.length+b.length))
  have he := paidList_middle a b c
  have hf : ((paidPositions (a++b++c)).filter
      (fun i => a.length ≤ i ∧ i < a.length+b.length)) =
      ((paidList 0 (a++b++c)).filter
        (fun i => decide (a.length ≤ i ∧ i < a.length+b.length))).toFinset := by
    ext i
    simp [paidPositions]
  rw [hf,List.toFinset_card_of_nodup hd,he,paidList_length]

/-- A literal three-piece cut at completed columns m and n. -/
structure BandCut {w v : List ℕ} (s : EditScript w v) (m n : ℕ) where
  before : Piece
  middle : Piece
  after : Piece
  left_eq : w=before.left++middle.left++after.left
  right_eq : v=before.right++middle.right++after.right
  before_columns : columns before.script=(columns s).take m
  middle_columns : columns middle.script=((columns s).drop m).take (n-m)
  after_columns : columns after.script=(columns s).drop n
  cost_eq : before.script.cost+middle.script.cost+after.script.cost=s.cost

theorem exists_bandCut {w v : List ℕ} (s : EditScript w v) {m n : ℕ} (hmn : m ≤ n) :
    Nonempty (BandCut s m n) := by
  obtain ⟨p,r,hl,hr,hp,hR,hc⟩ := split_script s m
  obtain ⟨a,q,hl',hr',ha,hq,hc'⟩ := split_script r.script (n-m)
  refine ⟨{
    before := p
    middle := a
    after := q
    left_eq := ?_
    right_eq := ?_
    before_columns := hp
    middle_columns := by simpa only [hR] using ha
    after_columns := ?_
    cost_eq := by omega
  }⟩
  · simpa only [hl',List.append_assoc] using hl
  · simpa only [hr',List.append_assoc] using hr
  · rw [hq,hR,List.drop_drop]
    congr 1
    omega


namespace BandCut

variable {w v : List ℕ} {s : EditScript w v} {m n : ℕ} (c : BandCut s m n)

theorem through_columns (hmn : m ≤ n) :
    columns c.before.script++columns c.middle.script=(columns s).take n := by
  rw [c.before_columns,c.middle_columns,←List.take_add]
  congr 1
  omega

theorem all_columns (hmn : m ≤ n) :
    columns s=columns c.before.script++columns c.middle.script++columns c.after.script := by
  rw [c.through_columns hmn,c.after_columns,List.take_append_drop]

theorem before_left : c.before.left=leftPrefix (columns s) m := by
  rw [←columns_left_word c.before.script,c.before_columns]
  rfl

theorem before_right : c.before.right=rightPrefix (columns s) m := by
  rw [←columns_right_word c.before.script,c.before_columns]
  rfl

theorem through_left (hmn : m ≤ n) :
    leftPrefix (columns s) n=c.before.left++c.middle.left := by
  rw [leftPrefix,←c.through_columns hmn,List.flatMap_append,
    columns_left_word,columns_left_word]

theorem through_right (hmn : m ≤ n) :
    rightPrefix (columns s) n=c.before.right++c.middle.right := by
  rw [rightPrefix,←c.through_columns hmn,List.flatMap_append,
    columns_right_word,columns_right_word]

theorem middle_clock (hmn : m ≤ n) :
    (c.middle.left.sum:ℝ)=clock (columns s) n-clock (columns s) m := by
  simp only [clock,leftClock,c.through_left hmn,←c.before_left,List.sum_append,Nat.cast_add]
  ring

/-- The middle script cost equals the original paid-column count, with
no additive error and including a possible unmatched right tail. -/
theorem middle_cost (hmn : m ≤ n) (hn : n ≤ (columns s).length) :
    c.middle.script.cost=
      ((paidPositions (columns s)).filter (fun i => m ≤ i ∧ i < n)).card := by
  have hb : (columns c.before.script).length=m := by
    rw [c.before_columns,List.length_take]
    omega
  have hm : (columns c.middle.script).length=n-m := by
    rw [c.middle_columns,List.length_take,List.length_drop]
    omega
  have hp := paid_middle_card (columns c.before.script) (columns c.middle.script)
    (columns c.after.script)
  rw [←c.all_columns hmn,hb,hm,columns_cost] at hp
  have he : m+(n-m)=n := by omega
  simpa only [he] using hp.symm

theorem middle_gap {G : ℕ} (hg : ∀ a ∈ w++v, a ≤ G) :
    ∀ a ∈ c.middle.left++c.middle.right, a ≤ G := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · apply hg a
    apply List.mem_append_left
    simpa only [c.left_eq,List.mem_append] using (Or.inl (Or.inr ha) :
      (a ∈ c.before.left ∨ a ∈ c.middle.left) ∨ a ∈ c.after.left)
  · apply hg a
    apply List.mem_append_right
    simpa only [c.right_eq,List.mem_append] using (Or.inl (Or.inr ha) :
      (a ∈ c.before.right ∨ a ∈ c.middle.right) ∨ a ∈ c.after.right)

theorem left_suffix {z x : ℕ} {tl : List ℕ}
    (h : FirstHitWord z x (w++tl)) :
    FirstHitWord z (endpoint c.before.left x) (c.middle.left++(c.after.left++tl)) := by
  apply firstHit_suffix (u:=c.before.left)
  simpa only [c.left_eq,List.append_assoc] using h

theorem right_suffix {z y : ℕ} {tr : List ℕ}
    (h : FirstHitWord z y (v++tr)) :
    FirstHitWord z (endpoint c.before.right y) (c.middle.right++(c.after.right++tr)) := by
  apply firstHit_suffix (u:=c.before.right)
  simpa only [c.right_eq,List.append_assoc] using h

theorem left_prefix_affine {z x : ℕ} {tl : List ℕ}
    (h : FirstHitWord z x (w++tl)) :
    AffineWord c.before.left x (endpoint c.before.left x) := by
  have hh : FirstHitWord z x (c.before.left++(c.middle.left++(c.after.left++tl))) := by
    simpa only [c.left_eq,List.append_assoc] using h
  exact (affine_prefix hh.2.2.2.1
    (fun a ha => hh.2.2.1 a (List.mem_append_left _ ha))).1

theorem right_prefix_affine {z y : ℕ} {tr : List ℕ}
    (h : FirstHitWord z y (v++tr)) :
    AffineWord c.before.right y (endpoint c.before.right y) := by
  have hh : FirstHitWord z y (c.before.right++(c.middle.right++(c.after.right++tr))) := by
    simpa only [c.right_eq,List.append_assoc] using h
  exact (affine_prefix hh.2.2.2.1
    (fun a ha => hh.2.2.1 a (List.mem_append_left _ ha))).1

theorem noWitness {H : ℝ} (h : OrdinaryNoShortWitness s.cost H w v) :
    OrdinaryNoShortWitness c.middle.script.cost H c.middle.left c.middle.right := by
  apply ordinary_witness_localization c.before.script c.after.script (le_of_eq c.cost_eq)
  simpa only [←c.left_eq,←c.right_eq] using h

end BandCut


/-- The right residual uses its own actual division and odd-count clocks. -/
def rightResidual (cs : List Column) (L α : ℝ) (n : ℕ) : ℝ :=
  L-(rightClock cs n:ℝ)+α*(rightOdds cs n:ℝ)

theorem scale_source_exp (S J : ℕ) (L : ℝ) :
    AdaptiveRestart.scale S J*Real.exp (L*Real.log 2)=
      Real.exp ((L-(S:ℝ)+Real.logb 2 3*(J:ℝ))*Real.log 2) := by
  have h2 : Real.log (2:ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have ha : Real.logb 2 3*Real.log 2=Real.log 3 := by
    unfold Real.logb
    field_simp
  unfold AdaptiveRestart.scale
  rw [show (3:ℝ)^J=Real.exp ((J:ℝ)*Real.log 3) from
    HV06Subspace.pow_eq_exp 3 J (by decide)]
  rw [show (2:ℝ)^S=Real.exp ((S:ℝ)*Real.log 2) from
    HV06Subspace.pow_eq_exp 2 S (by decide)]
  rw [←Real.exp_sub,←Real.exp_add]
  congr 1
  nlinarith [congrArg (fun a : ℝ => a*(J:ℝ)) ha]

/-- An actual affine prefix supplies its entrance height from the initial
source bound and its genuine affine offset. -/
theorem affine_entrance_bound {p : List ℕ} {x y : ℕ} {L R : ℝ}
    (hp : AffineWord p x y) (hx : (x:ℝ) ≤ Real.exp (L*Real.log 2))
    (hoff : HV06PhysicalWitness.wordOffset p ≤ R) :
    (y:ℝ) ≤ Real.exp ((L-(p.sum:ℝ)+Real.logb 2 3*(p.length:ℝ))*Real.log 2)+R := by
  rw [HV06PhysicalWitness.word_affine_real hp rfl rfl]
  calc
    _ ≤ AdaptiveRestart.scale p.sum p.length*Real.exp (L*Real.log 2)+R :=
      add_le_add (mul_le_mul_of_nonneg_left hx (by unfold AdaptiveRestart.scale; positivity)) hoff
    _ = _ := by rw [scale_source_exp]

theorem exponential_entrance_bound {x : ℕ} {r b Λ R : ℝ}
    (hx : (x:ℝ) ≤ Real.exp (r*Real.log 2)+R) (hr : r ≤ b+Λ)
    (hR : R ≤ Real.exp ((b+Λ)*Real.log 2)) :
    (x:ℝ) ≤ Real.exp (b*Real.log 2+(Λ+1)*Real.log 2) := by
  have hh : Real.exp (r*Real.log 2) ≤ Real.exp ((b+Λ)*Real.log 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hr (le_of_lt (Real.log_pos (by norm_num)))
  calc
    _ ≤ 2*Real.exp ((b+Λ)*Real.log 2) := by linarith
    _ = Real.exp (Real.log 2+(b+Λ)*Real.log 2) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ = _ := by congr 1; ring

namespace BandCut

variable {w v : List ℕ} {s : EditScript w v} {m n : ℕ} (c : BandCut s m n)

/-- Both source heights are derived at their own entrance clocks. A lag
bound compares only their residuals; it never synchronizes their times. -/
theorem entrance_bounds {x y : ℕ} {tl tr : List ℕ} {L R b Λ : ℝ}
    (hl : FirstHitWord 13 x (w++tl)) (hr : FirstHitWord 53 y (v++tr))
    (hx : (x:ℝ) ≤ Real.exp (L*Real.log 2)) (hy : (y:ℝ) ≤ Real.exp (L*Real.log 2))
    (hRl : HV06WitnessFrames.RunBudgets R w) (hRr : HV06WitnessFrames.RunBudgets R v)
    (hb : residual (columns s) L (Real.logb 2 3) m ≤ b)
    (hlag : rightResidual (columns s) L (Real.logb 2 3) m ≤
      residual (columns s) L (Real.logb 2 3) m+Λ)
    (hΛ : 0 ≤ Λ) (hR : R ≤ Real.exp ((b+Λ)*Real.log 2)) :
    (endpoint c.before.left x:ℝ) ≤ Real.exp (b*Real.log 2+(Λ+1)*Real.log 2) ∧
    (endpoint c.before.right y:ℝ) ≤ Real.exp (b*Real.log 2+(Λ+1)*Real.log 2) := by
  have hpl := (hRl [] c.before.left (c.middle.left++c.after.left)
    (by simpa only [List.nil_append,List.append_assoc] using c.left_eq)).1
  have hpr := (hRr [] c.before.right (c.middle.right++c.after.right)
    (by simpa only [List.nil_append,List.append_assoc] using c.right_eq)).1
  have hleft := affine_entrance_bound (c.left_prefix_affine hl) hx hpl
  have hright := affine_entrance_bound (c.right_prefix_affine hr) hy hpr
  have hbleft : L-(c.before.left.sum:ℝ)+Real.logb 2 3*(c.before.left.length:ℝ) ≤ b := by
    simpa only [c.before_left,HV06ScriptColumns.residual,leftClock,leftOdds] using hb
  have hbright : L-(c.before.right.sum:ℝ)+Real.logb 2 3*(c.before.right.length:ℝ) ≤ b+Λ := by
    have hh : rightResidual (columns s) L (Real.logb 2 3) m ≤ b+Λ := by linarith
    simpa only [rightResidual,rightClock,rightOdds,←c.before_right] using hh
  exact ⟨exponential_entrance_bound hleft (hbleft.trans (by linarith)) hR,
    exponential_entrance_bound hright hbright hR⟩

end BandCut


/-- The full-prefix adapter: the sparse band, its literal scripts, actual
first-hit suffixes, affordable witness localization and entrance heights
are all constructed. Only primitive whole-prefix budgets are supplied.
The rational Subspace Theorem remains an explicit hypothesis. -/
theorem uniform_full_prefix_exclusion (hST : HV06Subspace.RationalSubspaceInput) (Q : ℕ) :
    ∃ B₀ η : ℝ, 0 < B₀ ∧ 0 < η ∧
    ∀ {w v : List ℕ} (s : EditScript w v) (x y G : ℕ) (tl tr : List ℕ)
      (q : ℕ) (b : ℕ → ℝ) (L B E bmin Λ R H : ℝ),
    0 < q → s.cost ≤ q*Q →
    FirstHitWord 13 x (w++tl) → FirstHitWord 53 y (v++tr) →
    (x:ℝ) ≤ Real.exp (L*Real.log 2) → (y:ℝ) ≤ Real.exp (L*Real.log 2) →
    HV06WitnessFrames.RunBudgets R w → HV06WitnessFrames.RunBudgets R v →
    (∀ a ∈ w++v, a ≤ G) → (G:ℝ) ≤ E → 0 ≤ E → 0 ≤ B → (8/5:ℝ)*B ≤ E →
    GlobalColumnBand (columns s) B →
    (∀ i < q, b (i+1)=b i/2) → (∀ i ≤ q, b i ≤ L) →
    (∀ i < q, bmin ≤ b i) → B₀ ≤ bmin → E ≤ bmin/1000 →
    (∀ i ≤ q, residual (columns s) L (Real.logb 2 3) (columns s).length ≤ b i) →
    0 ≤ Λ →
    (∀ j, rightResidual (columns s) L (Real.logb 2 3) j ≤
      residual (columns s) L (Real.logb 2 3) j+Λ) →
    R ≤ Real.exp ((bmin+Λ)*Real.log 2) →
    (Λ+1)*Real.log 2 ≤ η*bmin → 0 ≤ H → H ≤ η*bmin →
    2*(Q:ℝ)*G ≤ η*bmin → OrdinaryNoShortWitness s.cost H w v → False := by
  obtain ⟨B₀,η,hB₀,hη,hex⟩ := uniform_ordinary_script_exclusion hST Q
  refine ⟨B₀,η,hB₀,hη,?_⟩
  intro w v s x y G tl tr q b L B E bmin Λ R H hq hcost hl hr hx hy hRl hRr
    hg hGE hE hB hBE hband hhalf hstart hfloor hbase hsmall hterminal hΛ hlag hR
    he hH0 hH hpaid hno
  have ha := binary_log_three_global_bounds
  have hgl : ∀ a ∈ w, (a:ℝ) ≤ G := by
    intro a ha
    exact_mod_cast hg a (List.mem_append_left _ ha)
  have hgr : ∀ a ∈ v, (a:ℝ) ≤ G := by
    intro a ha
    exact_mod_cast hg a (List.mem_append_right _ ha)
  have hgap : ∀ j, ((columnAt (columns s) j).leftClock:ℝ) ≤ E := by
    intro j
    exact ((columnAt_gap_cap s (Nat.cast_nonneg G) hgl hgr j).1).trans hGE
  obtain ⟨i,hi,m,n,hm,hn,hmn,hm0,hm1,hn0,hn1,ht0,ht1,hpc⟩ :=
    actual_sparse_band_global s hq b L (Real.logb 2 3) B E hcost hE ha.1 ha.2 hB hBE
      hgap hband hhalf hstart
      (fun i hi => hsmall.trans (by linarith [hfloor i hi]))
      (fun i hi => ⟨(columns s).length,hterminal i hi⟩)
  have hnlen : n ≤ (columns s).length := by
    rw [hn]
    exact firstBelow_le_of (hterminal (i+1) (by omega))
  obtain ⟨c⟩ := exists_bandCut s hmn
  have hQ : c.middle.script.cost ≤ Q := by
    rw [c.middle_cost hmn hnlen]
    exact hpc
  have hbi : bmin ≤ b i := hfloor i hi
  have hR' : R ≤ Real.exp ((b i+Λ)*Real.log 2) :=
    hR.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show bmin+Λ ≤ b i+Λ by linarith) (le_of_lt (Real.log_pos (by norm_num)))))
  obtain ⟨hxl,hyr⟩ := c.entrance_bounds hl hr hx hy hRl hRr hm1 (hlag m) hΛ hR'
  apply hex c.middle.left c.middle.right c.middle.script
    (endpoint c.before.left x) (endpoint c.before.right y) G
    (c.after.left++tl) (c.after.right++tr) (b i) ((Λ+1)*Real.log 2) H hQ
    (c.left_suffix hl) (c.right_suffix hr)
  · exact lt_of_lt_of_le hB₀ (hbase.trans hbi)
  · exact hbase.trans hbi
  · positivity
  · exact hH0
  · rw [c.middle_clock hmn]
    exact ht0
  · rw [c.middle_clock hmn]
    exact ht1
  · exact hxl
  · exact hyr
  · exact he.trans (mul_le_mul_of_nonneg_left hbi hη.le)
  · exact hH.trans (mul_le_mul_of_nonneg_left hbi hη.le)
  · exact hpaid.trans (mul_le_mul_of_nonneg_left hbi hη.le)
  · exact c.middle_gap hg
  · exact c.noWitness hno

/-- A fixed local budget for a logarithmically growing full edit budget.
The number of geometric bands is ell/2; Q=4c is independent of ell. -/
theorem fixed_band_budget {ell c J : ℕ} (hell : 2 ≤ ell) (hJ : J ≤ c*ell) :
    J ≤ (ell/2)*(4*c) := by
  have he : ell ≤ (ell/2)*4 := by omega
  calc
    J ≤ c*ell := hJ
    _ ≤ c*((ell/2)*4) := Nat.mul_le_mul_left c he
    _ = _ := by ring


/-- Validation at columns 4 and 6 includes the unmatched final insertion. -/
def certifiedCut : BandCut certifiedScript 4 6 where
  before := ⟨[3,3,2,11],[2,4,2],
    .substitute 3 2 (.substitute 3 4 (.keep 2 (.delete 11 .done)))⟩
  middle := ⟨[2],[2,11],.keep 2 (.insert 11 .done)⟩
  after := ⟨[],[],.done⟩
  left_eq := rfl
  right_eq := rfl
  before_columns := rfl
  middle_columns := rfl
  after_columns := rfl
  cost_eq := rfl

theorem certified_unequal_clocks_and_cost :
    certifiedCut.before.left.sum=19 ∧ certifiedCut.before.right.sum=8 ∧
    certifiedCut.before.script.cost=3 ∧ certifiedCut.middle.script.cost=1 ∧
    certifiedCut.after.script.cost=0 ∧
    ((paidPositions (columns certifiedScript)).filter (fun i => 4 ≤ i ∧ i < 6)).card=1 := by
  have hc := certifiedCut.middle_cost (by decide) (by decide)
  exact ⟨rfl,rfl,rfl,rfl,rfl,hc.symm⟩

theorem certified_actual_entrances :
    endpoint certifiedCut.before.left 110029=17 ∧
    endpoint certifiedCut.before.right 457393=48241 := by decide

theorem certified_actual_suffixes :
    FirstHitWord 13 17 [2] ∧ FirstHitWord 53 48241 [2,11] := by
  have hl : FirstHitWord 13 110029 ([3,3,2,11,2]++[]) := by
    simpa [HV06ActualPackets.certifiedPrefix] using HV06ActualPackets.certifiedPrefix.leftHit
  have hr : FirstHitWord 53 457393 ([2,4,2,2,11]++[]) := by
    simpa [HV06ActualPackets.certifiedPrefix] using HV06ActualPackets.certifiedPrefix.rightHit
  have hl' := certifiedCut.left_suffix hl
  have hr' := certifiedCut.right_suffix hr
  rw [certified_actual_entrances.1] at hl'
  rw [certified_actual_entrances.2] at hr'
  exact ⟨hl',hr'⟩


/-- The accepted clock/odd-count lag bounds yield the exact residual slack
used above, with no comparison of the two actual entrance times. -/
theorem residual_slack_of_prefix_lags (cs : List Column) (L : ℝ) (J G n : ℕ)
    (ht : leftClock cs n ≤ rightClock cs n+J*G)
    (hj : rightOdds cs n ≤ leftOdds cs n+J) :
    rightResidual cs L (Real.logb 2 3) n ≤
      residual cs L (Real.logb 2 3) n+(J:ℝ)*(G+2) := by
  have ht' : (leftClock cs n:ℝ) ≤ rightClock cs n+(J:ℝ)*G := by exact_mod_cast ht
  have hj' : (rightOdds cs n:ℝ) ≤ leftOdds cs n+(J:ℝ) := by exact_mod_cast hj
  obtain ⟨ha0,ha1⟩ := binary_log_three_global_bounds
  have hα0 : 0 ≤ Real.logb 2 3 := by linarith
  have hα1 : Real.logb 2 3 ≤ 2 := by linarith
  have hh := mul_le_mul_of_nonneg_left hj' hα0
  have hJ := mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg J : (0:ℝ) ≤ J)
  unfold rightResidual HV06ScriptColumns.residual
  nlinarith

/-- The exclusion consumer supplies the actual original-word witness,
including all three affordable outside/bridge scripts. -/
theorem affordable_witness_of_not_noWitness {K : ℕ} {H : ℝ} {w v : List ℕ}
    (hn : ¬ OrdinaryNoShortWitness K H w v) :
    ∃ (p p' A U V B t t' : List ℕ)
      (sp : EditScript p p') (sm : EditScript U V) (st : EditScript t t'),
      sp.cost+sm.cost+st.cost ≤ K ∧
      w=p++A++U++B++t ∧ v=p'++A++V++B++t' ∧
      100*H ≤ (A.sum:ℝ) ∧ 100*H ≤ (B.sum:ℝ) ∧ (U.sum:ℝ) ≤ B.sum/10 ∧
      (U.sum,U.length) ≠ (V.sum,V.length) := by
  classical
  by_contra he
  apply hn
  intro p p' A U V B t t' sp sm st hc hl hr hA hB hs
  have hh : (U.sum,U.length)=(V.sum,V.length) := by
    by_contra hneq
    exact he ⟨p,p',A,U,V,B,t,t',sp,sm,st,hc,hl,hr,hA,hB,hs,hneq⟩
  exact Prod.mk.inj hh

end CollatzConjecture.HV06SparseBandLocalization
