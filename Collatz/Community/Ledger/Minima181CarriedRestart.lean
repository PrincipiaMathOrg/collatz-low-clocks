import Collatz.Community.Ledger.ActualTrueTroughBridge

/-! Original181-23: actual carried clocks, including an initial interior mark.
The181-22 all-high path conclusion remains explicit. Actual run, interior
descent and complete-edge bounds are imported unchanged, with original credit.
This is fixed-proof semantic integration, not a new growth estimate. GPT-6.1-Sol. -/
/- Canonical-publication repair of C7's original proof, source SHA256
9d8af0202de311437ce492614ee8941d52f53d907e3804d3f08dd013812f4903.
Arithmetic and negation tactics avoid unnecessary simplification below,
preventing lazy realization of an imported height congruence theorem.
All statements and hypotheses remain
unchanged; the original actual-cycle and chronology authors retain credit. -/
namespace CollatzConjecture.Minima181
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
variable (w : List ℕ) [NeZero (heavy w).card]

def pastTrue (s : Fin (heavy w).card) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (trough w s)

/-- Zero is a dummy until the first actual true trough. -/
def carryIndex (s : Fin (heavy w).card) (n : ℕ) : ℕ := by
  classical
  exact (insert 0 (pastTrue w s n)).max' (by simp)

def carriedClock (s : Fin (heavy w).card) (n : ℕ) : ℝ :=
  height w s (carryIndex w s n)

theorem mem_pastTrue (s : Fin (heavy w).card) (n k : ℕ) :
    k ∈ pastTrue w s n ↔ k ≤ n ∧ trough w s k := by
  classical
  simp [pastTrue]

theorem carryIndex_le (s : Fin (heavy w).card) (n : ℕ) : carryIndex w s n ≤ n := by
  classical
  have h := max'_mem (insert 0 (pastTrue w s n)) (by simp)
  change carryIndex w s n ∈ insert 0 (pastTrue w s n) at h
  rcases mem_insert.mp h with h | h
  · omega
  · exact ((mem_pastTrue w s n _).mp h).1

theorem carryIndex_zero_or_true (s : Fin (heavy w).card) (n : ℕ) :
    carryIndex w s n = 0 ∨ trough w s (carryIndex w s n) := by
  classical
  have h := max'_mem (insert 0 (pastTrue w s n)) (by simp)
  change carryIndex w s n ∈ insert 0 (pastTrue w s n) at h
  exact (mem_insert.mp h).imp_right (fun h => ((mem_pastTrue w s n _).mp h).2)

theorem true_le_carryIndex (s : Fin (heavy w).card) {n k : ℕ}
    (hkn : k ≤ n) (ht : trough w s k) : k ≤ carryIndex w s n := by
  classical
  exact le_max' _ _ (mem_insert_of_mem ((mem_pastTrue w s n k).mpr ⟨hkn,ht⟩))

theorem carryIndex_mono (s : Fin (heavy w).card) {a b : ℕ} (hab : a ≤ b) :
    carryIndex w s a ≤ carryIndex w s b := by
  rcases carryIndex_zero_or_true w s a with he | ht
  · omega
  · exact true_le_carryIndex w s ((carryIndex_le w s a).trans hab) ht

theorem no_true_after_carryIndex (s : Fin (heavy w).card) {n k : ℕ}
    (hk : carryIndex w s n < k) (hkn : k ≤ n) : ¬trough w s k := by
  intro ht
  have hh := true_le_carryIndex w s hkn ht
  omega

theorem carryIndex_true (s : Fin (heavy w).card) {n k : ℕ}
    (hkn : k ≤ n) (ht : trough w s k) : trough w s (carryIndex w s n) := by
  rcases carryIndex_zero_or_true w s n with he | hh
  · have hk := true_le_carryIndex w s hkn ht
    have hk0 : k=0 := by omega
    simpa only [he,hk0] using ht
  · exact hh

theorem dummy_has_no_true (s : Fin (heavy w).card) {n : ℕ}
    (hdummy : ¬trough w s (carryIndex w s n)) :
    carryIndex w s n=0 ∧ ∀ k,k ≤ n → ¬trough w s k := by
  refine ⟨(carryIndex_zero_or_true w s n).resolve_right hdummy,?_⟩
  intro k hk ht
  exact hdummy (carryIndex_true w s hk ht)

/-- Targets of complete true edges. Each element has a unique preceding
true trough, proved below, without assuming a true initial mark. -/
def trueEvents (s : Fin (heavy w).card) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Ioc a b).filter (trough w s)

theorem mem_trueEvents (s : Fin (heavy w).card) (a b k : ℕ) :
    k ∈ trueEvents w s a b ↔ a < k ∧ k ≤ b ∧ trough w s k := by
  classical
  simp only [trueEvents,mem_filter,mem_Ioc,and_assoc]

theorem new_edges_le (s : Fin (heavy w).card) {b q t j : ℕ}
    (hq : q ≤ j) (hno : ∀ k,b < k → k ≤ t → ¬trough w s k) :
    (trueEvents w s b q).card ≤ j-t := by
  classical
  have hs : trueEvents w s b q ⊆ Ioc t j := by
    intro k hk
    obtain ⟨hb,hkq,ht⟩ := (mem_trueEvents w s b q k).mp hk
    exact mem_Ioc.mpr ⟨by by_contra! hh;exact hno k hb hh ht,hkq.trans hq⟩
  simpa using card_le_card hs

theorem events_are_complete_edges (s : Fin (heavy w).card) {b q : ℕ}
    (hb : trough w s b) : ∀ k ∈ trueEvents w s b q,
    ∃! p,b ≤ p ∧ edge w s p k := by
  classical
  intro k hk
  obtain ⟨hbk,_,hkt⟩ := (mem_trueEvents w s b q k).mp hk
  let p := carryIndex w s (k-1)
  have hbp : b ≤ p := true_le_carryIndex w s (by omega) hb
  have hp : p < k := by have hh := carryIndex_le w s (k-1);dsimp [p];omega
  have hpt : trough w s p := carryIndex_true w s (by omega) hb
  have he : edge w s p k := by
    refine ⟨hp,hpt,hkt,?_⟩
    intro l hpl hlk
    exact interior_rise w s l (no_true_after_carryIndex w s hpl (by omega))
  refine ⟨p,⟨hbp,he⟩,?_⟩
  intro r hr
  have hrp : r ≤ p := true_le_carryIndex w s (by have hh := hr.2.1;omega) hr.2.2.1
  by_contra! hne
  have hrlt : r < p := by omega
  have hunit := hr.2.2.2.2 p hrlt hp
  unfold trough at hpt
  omega

/-- Exact all-high actual path conclusion requested from181-22. Its
exponent counts actual complete edges; no low restart is assumed. -/
def HighTroughGrowth (s : Fin (heavy w).card) (C mu H : ℝ) : Prop :=
  ∀ b q,b ≤ q → trough w s b → trough w s q →
    (∀ k,b ≤ k → k ≤ q → trough w s k → H ≤ height w s k) →
    height w s q ≤ C*mu^(trueEvents w s b q).card*height w s b

/-- The181-22 output in its ordinary form: every finite all-high path of
actual complete edges, with arbitrary length and both end edges included. -/
def CompletePathGrowth (s : Fin (heavy w).card) (C mu H : ℝ) : Prop :=
  ∀ r (a : Fin (r+1) → ℕ),
    (∀ i,trough w s (a i)) →
    (∀ i : Fin r,edge w s (a i.castSucc) (a i.succ)) →
    (∀ i,H ≤ height w s (a i)) →
    height w s (a (Fin.last r)) ≤ C*mu^r*height w s (a 0)

/-- Enumerating ALL actual true events produces a complete path with
exactly the counted number of edges. No selected path/segmentation premise. -/
theorem high_growth_of_complete_paths (s : Fin (heavy w).card) (C mu H : ℝ)
    (hg : CompletePathGrowth w s C mu H) : HighTroughGrowth w s C mu H := by
  classical
  intro b q hbq hb hq hhigh
  let S := (Icc b q).filter (trough w s)
  let r := (trueEvents w s b q).card
  have hset : S=insert b (trueEvents w s b q) := by
    ext k
    simp only [S,mem_filter,mem_Icc,mem_insert,mem_trueEvents]
    constructor
    · rintro ⟨⟨hbk,hkq⟩,hkt⟩
      by_cases he : k=b
      · exact Or.inl he
      · exact Or.inr ⟨by omega,hkq,hkt⟩
    · rintro (rfl | ⟨hbk,hkq,hkt⟩)
      · exact ⟨⟨le_rfl,hbq⟩,hb⟩
      · exact ⟨⟨by omega,hkq⟩,hkt⟩
  have hbnot : b∉trueEvents w s b q := by simp [mem_trueEvents]
  have hcard : S.card=r+1 := by rw [hset,card_insert_of_notMem hbnot]
  let f := S.orderIsoOfFin hcard
  let a : Fin (r+1) → ℕ := fun i => (f i).val
  have hmem (i : Fin (r+1)) : a i∈S := (f i).property
  have hS (k : ℕ) : k∈S ↔ b ≤ k ∧ k ≤ q ∧ trough w s k := by
    simp only [S,mem_filter,mem_Icc,and_assoc]
  have hbS : b∈S := (hS b).mpr ⟨le_rfl,hbq,hb⟩
  have hqS : q∈S := (hS q).mpr ⟨hbq,le_rfl,hq⟩
  have hzero : a 0=b := by
    have h0 : (0:Fin (r+1)) ≤ f.symm ⟨b,hbS⟩ := Fin.zero_le _
    have hh := f.monotone h0
    have h0b : a 0 ≤ b := by
      change (f 0).val ≤ (f (f.symm ⟨b,hbS⟩)).val at hh
      simpa only [OrderIso.apply_symm_apply] using hh
    exact le_antisymm h0b ((hS _).mp (hmem 0)).1
  have hlast : a (Fin.last r)=q := by
    have hh := f.monotone (Fin.le_last (f.symm ⟨q,hqS⟩))
    have hq0 : q ≤ a (Fin.last r) := by
      change (f (f.symm ⟨q,hqS⟩)).val ≤ (f (Fin.last r)).val at hh
      simpa only [OrderIso.apply_symm_apply] using hh
    exact le_antisymm ((hS _).mp (hmem _)).2.1 hq0
  have htr : ∀ i,trough w s (a i) := fun i => ((hS _).mp (hmem i)).2.2
  have hedge : ∀ i : Fin r,edge w s (a i.castSucc) (a i.succ) := by
    intro i
    have hlt : a i.castSucc < a i.succ :=
      f.strictMono (by simp)
    refine ⟨hlt,htr _,htr _,?_⟩
    intro k hik hki
    apply interior_rise w s k
    intro hkt
    have hkS : k∈S := (hS k).mpr
      ⟨by have hh := ((hS _).mp (hmem i.castSucc)).1;omega,
       by have hh := ((hS _).mp (hmem i.succ)).2.1;omega,hkt⟩
    have hleft : i.castSucc < f.symm ⟨k,hkS⟩ := by
      apply f.lt_iff_lt.mp
      change (f i.castSucc).val < (f (f.symm ⟨k,hkS⟩)).val
      simpa only [OrderIso.apply_symm_apply] using hik
    have hright : f.symm ⟨k,hkS⟩ < i.succ := by
      apply f.lt_iff_lt.mp
      change (f (f.symm ⟨k,hkS⟩)).val < (f i.succ).val
      simpa only [OrderIso.apply_symm_apply] using hki
    have hl : (i:ℕ) < (f.symm ⟨k,hkS⟩:ℕ) := hleft
    have hr : (f.symm ⟨k,hkS⟩:ℕ) < (i:ℕ)+1 := hright
    omega
  have hh := hg r a htr hedge (fun i =>
    hhigh _ ((hS _).mp (hmem i)).1 ((hS _).mp (hmem i)).2.1 (htr i))
  rw [hzero,hlast] at hh
  exact hh

variable (ha : ∀ a∈w,0<a) (hd : 0 < cycleDenominator w)
  (hi : (cycleRoot w).den=1)
include ha hd hi

omit [NeZero (heavy w).card] in
private theorem endpoint_floor (hne : cycleRoot w≠1) (i : Fin (heavy w).card) :
    2 ≤ endpoint w i := by
  have hp : 0 < endpoint w i := BinaryAlphabet.phaseHeight_pos w hd _
  by_contra! hh
  have he : endpoint w i=1 := by omega
  exact endpoint_not_reachesOne w ha hd hi hne i ⟨0,by simpa using he⟩

/-- Before the first true trough, every actual unit-rise episode decreases
the endpoint. No monotonicity is postulated for other endpoints. -/
theorem first_true_clock_le_start (s : Fin (heavy w).card)
    (hfloor : ∀ i,2 ≤ endpoint w i) (j : ℕ)
    (hnone : ∀ k,k < j → ¬trough w s k) : height w s j ≤ height w s 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hh := interior_height_drop w ha hd hi s j
      (interior_rise w s j (hnone j (by omega))) (hfloor _)
    exact hh.trans (ih (fun k hk => hnone k (by omega)))

private theorem restart_from_true (s : Fin (heavy w).card)
    (hfloor : ∀ i,2 ≤ endpoint w i)
    (C mu H E : ℝ) (hC : 1 ≤ C) (hmu : 1 ≤ mu) (hH : 0 ≤ H)
    (hgrowth : HighTroughGrowth w s C mu H)
    (b q t j : ℕ) (hb : trough w s b) (hqtr : trough w s q)
    (hbq : b ≤ q) (hq : q ≤ j)
    (hno : ∀ k,b < k → k ≤ t → ¬trough w s k)
    (hstart : height w s b ≤ E) :
    height w s q ≤ C*mu^(j-t)*max E (delta*H) := by
  classical
  have hdelta : 1 ≤ delta := by linarith only [delta_crude.1]
  have hd0 : 0 ≤ delta := zero_le_one.trans hdelta
  have hm0 : 0 ≤ mu := zero_le_one.trans hmu
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hbase0 : 0 ≤ max E (delta*H) :=
    (mul_nonneg hd0 hH).trans (le_max_right _ _)
  have hfactor : 1 ≤ C*mu^(j-t) := by
    have hh := one_le_pow₀ (n:=j-t) hmu
    nlinarith only [hC,hh]
  have hbase : max E (delta*H) ≤ C*mu^(j-t)*max E (delta*H) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor hbase0
  have lift (x y : ℝ) (r : ℕ) (hx : x ≤ C*mu^r*y)
      (hy0 : 0 ≤ y) (hy : y ≤ max E (delta*H)) (hr : r ≤ j-t) :
      x ≤ C*mu^(j-t)*max E (delta*H) := by
    have hp : mu^r ≤ mu^(j-t) := pow_le_pow_right₀ hmu hr
    have hh := mul_le_mul_of_nonneg_left hp hC0
    exact hx.trans ((mul_le_mul_of_nonneg_right hh hy0).trans
      (mul_le_mul_of_nonneg_left hy (mul_nonneg hC0 (pow_nonneg hm0 _))))
  let lows := (Icc b q).filter (fun k => trough w s k ∧ height w s k < H)
  by_cases hlows : lows.Nonempty
  · let l := lows.max' hlows
    have hlmem : l ∈ lows := max'_mem lows hlows
    obtain ⟨hlrange,hlt,hllow⟩ := mem_filter.mp hlmem
    obtain ⟨hbl,hlq⟩ := mem_Icc.mp hlrange
    by_cases hlend : l=q
    · have hh : height w s q ≤ max E (delta*H) := by
        rw [hlend] at hllow
        exact hllow.le.trans ((by nlinarith only [hdelta,hH] : H ≤ delta*H).trans (le_max_right _ _))
      exact hh.trans hbase
    · have hnon : (trueEvents w s l q).Nonempty :=
        ⟨q,(mem_trueEvents w s l q q).mpr ⟨by omega,le_rfl,hqtr⟩⟩
      let v := (trueEvents w s l q).min' hnon
      have hvmem : v ∈ trueEvents w s l q := min'_mem _ hnon
      obtain ⟨hlv,hvq,hvt⟩ := (mem_trueEvents w s l q v).mp hvmem
      have he : edge w s l v := by
        refine ⟨hlv,hlt,hvt,?_⟩
        intro k hlk hkv
        apply interior_rise w s k
        intro hkt
        have hkmem : k ∈ trueEvents w s l q :=
          (mem_trueEvents w s l q k).mpr ⟨hlk,by omega,hkt⟩
        have hvk : v ≤ k := min'_le _ k hkmem
        omega
      have hvheight : height w s v ≤ delta*H :=
        (edge_height_bound w ha hd hi s hfloor he).trans
          (mul_le_mul_of_nonneg_left hllow.le hd0)
      have hhigh : ∀ k,v ≤ k → k ≤ q → trough w s k → H ≤ height w s k := by
        intro k hvk hkq hkt
        by_contra hnot
        have hlow : height w s k < H := lt_of_not_ge hnot
        have hkmem : k ∈ lows := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega,hkq⟩,hkt,hlow⟩
        have hkl : k ≤ l := le_max' lows k hkmem
        omega
      have hh := hgrowth v q hvq hvt hqtr hhigh
      have hcount := new_edges_le w s hq
        (show ∀ k,v < k → k ≤ t → ¬trough w s k from
          fun k hvk hkt => hno k (by omega) hkt)
      exact lift _ _ _ hh (actualClock_pos w hd _).le
        (hvheight.trans (le_max_right _ _)) hcount
  · have hhigh : ∀ k,b ≤ k → k ≤ q → trough w s k → H ≤ height w s k := by
      intro k hbk hkq hkt
      by_contra hnot
      have hlow : height w s k < H := lt_of_not_ge hnot
      exact hlows ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hbk,hkq⟩,hkt,hlow⟩⟩
    have hh := hgrowth b q hbq hb hqtr hhigh
    exact lift _ _ _ hh (actualClock_pos w hd _).le
      (hstart.trans (le_max_left _ _)) (new_edges_le w s hq hno)

/-- All actual restart cases, including no new true edge and an interior
initial mark. The current endpoint is not used as a monotone carrier. -/
theorem carried_restart (s : Fin (heavy w).card) (hne : cycleRoot w≠1)
    (C mu H : ℝ) (hC : 1 ≤ C) (hmu : 1 ≤ mu) (hH : 0 ≤ H)
    (hgrowth : HighTroughGrowth w s C mu H)
    (t j : ℕ) (htj : t < j) (E : ℝ) (hE : carriedClock w s t ≤ E) :
    carriedClock w s j ≤ C*mu^(j-t)*max E (delta*H) := by
  classical
  let b := carryIndex w s t
  let q := carryIndex w s j
  have hbq : b ≤ q := carryIndex_mono w s htj.le
  have hq : q ≤ j := carryIndex_le w s j
  have hno : ∀ k,b < k → k ≤ t → ¬trough w s k :=
    fun k hk hkt => no_true_after_carryIndex w s hk hkt
  have hfloor := endpoint_floor w ha hd hi hne
  have hE' : height w s b ≤ E := hE
  change height w s q ≤ _
  by_cases hqt : q ≤ t
  · have hqb : q ≤ b := by
      rcases carryIndex_zero_or_true w s j with he | hh
      · dsimp only [q];omega
      · exact true_le_carryIndex w s hqt hh
    have hqb' : q=b := by omega
    have hh0 : 0 ≤ max E (delta*H) := by
      have hd0 : 0 ≤ delta := by linarith only [delta_crude.1]
      exact (mul_nonneg hd0 hH).trans (le_max_right _ _)
    have hf : 1 ≤ C*mu^(j-t) := by
      have hp := one_le_pow₀ (n:=j-t) hmu
      nlinarith only [hC,hp]
    rw [hqb']
    exact hE'.trans ((le_max_left _ _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hf hh0))
  · have htq : t < q := by omega
    have hqtr : trough w s q := by
      rcases carryIndex_zero_or_true w s j with he | hh
      · dsimp only [q] at htq;omega
      · exact hh
    by_cases hbtr : trough w s b
    · exact restart_from_true w ha hd hi s hfloor C mu H E hC hmu hH hgrowth
        b q t j hbtr hqtr hbq hq hno hE'
    · have hdummy := dummy_has_no_true w s hbtr
      have hnon : (trueEvents w s t q).Nonempty :=
        ⟨q,(mem_trueEvents w s t q q).mpr ⟨htq,le_rfl,hqtr⟩⟩
      let v := (trueEvents w s t q).min' hnon
      have hvmem : v ∈ trueEvents w s t q := min'_mem _ hnon
      obtain ⟨htv,hvq,hvt⟩ := (mem_trueEvents w s t q v).mp hvmem
      have hpre : ∀ k,k < v → ¬trough w s k := by
        intro k hkv hkt
        by_cases hkt' : k ≤ t
        · exact hdummy.2 k hkt' hkt
        · have hkmem : k ∈ trueEvents w s t q :=
            (mem_trueEvents w s t q k).mpr ⟨by omega,by omega,hkt⟩
          have hvk : v ≤ k := min'_le _ k hkmem
          omega
      have hvheight := first_true_clock_le_start w ha hd hi s hfloor v hpre
      have hb0 : b=0 := hdummy.1
      rw [hb0] at hE'
      exact restart_from_true w ha hd hi s hfloor C mu H E hC hmu hH hgrowth
        v q t j hvt hqtr hvq hq
        (fun k hvk hkt => by omega) (hvheight.trans hE')

/-- Exact fixed181 carried-clock restart with its181-22 high-path input
exposed. Establishing that growth input remains a separate task. -/
theorem carriedRestart (s : Fin (heavy w).card) (hne : cycleRoot w≠1)
    (hgrowth : CompletePathGrowth w s (23313/20000) (140117/100000) 500000000)
    (t j : ℕ) (htj : t < j) (E : ℝ) (hE : carriedClock w s t ≤ E) :
    carriedClock w s j ≤ (23313/20000:ℝ)*(140117/100000:ℝ)^(j-t)*
      max E (delta*500000000) :=
  carried_restart w ha hd hi s hne _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (high_growth_of_complete_paths w s _ _ _ hgrowth) t j htj E hE

#print axioms events_are_complete_edges
#print axioms new_edges_le
#print axioms first_true_clock_le_start
#print axioms high_growth_of_complete_paths
#print axioms carried_restart
#print axioms carriedRestart

end
end CollatzConjecture.Minima181
