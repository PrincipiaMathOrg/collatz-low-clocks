import Mathlib
import Collatz.Community.Ledger.DescentDensityOne
import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn

/-! The proof uses the exact dyadic odd-input count of DescentDensityOne (the classical Terras–Everett estimate). The new step is the common, original-budget clock-13 landing with an odd coefficient in the physical cofactor index. -/
namespace CollatzConjecture.TriplingOriginalOrbitCoverage
open Function Finset

/-- A common time at which both ordinary orbits are inside the original parent's
factor-38 interval. This property is independent of the predicate and weight. -/
def Paid (B : ℕ) : Prop := ∃ h : ℕ,
    38 * shortcutStep^[h] B < B ∧ 38 * shortcutStep^[h] (9*B-1) < B

private theorem toIter {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem iterPos (h x : ℕ) (hx : 0 < x) : 0 < shortcutStep^[h] x := by
  have stepPos (y : ℕ) (hy : 0 < y) : 0 < shortcutStep y := by
    unfold shortcutStep
    split
    next he => obtain ⟨t,ht⟩ := he; omega
    next => omega
  induction h with
  | zero => exact hx
  | succ j ih => rw [iterate_succ_apply']; exact stepPos _ ih

/-- The same ordinary witnesses pay for every shortcut-invariant predicate and
every original compatible rank at this parent. -/
theorem originalComparison {B : ℕ} (good : Paid B) {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  obtain ⟨h,l,r⟩ := good
  have Bpos : 0 < B := by omega
  have funded := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have left := TriplingInitialInterval38.initial_interval hp hw below (iterPos h B Bpos) (l.trans_le funded)
  have right := TriplingInitialInterval38.initial_interval hp hw below
    (iterPos h (9*B-1) (by omega)) (r.trans_le funded)
  exact ((toIter hp h B).trans left).trans (((toIter hp h (9*B-1)).trans right).symm)

theorem lowOddAt {K m B n : ℕ} (coef : 76*K*27^m < 32^m)
    (size : 76*27^m ≤ B) (le9 : n ≤ K*B)
    (count : shortcutOddCount (5*m) n ≤ 3*m) :
    38 * shortcutStep^[5*m] n < B := by
  have num := DescentDensity.two_pow_mul_shortcutIterate_le (5*m) n
  rw [shortcutSlope_eq_three_pow, pow_mul,show (2:ℕ)^5=32 by decide] at num
  have p : 3^shortcutOddCount (5*m) n ≤ 27^m := by
    calc 3^shortcutOddCount (5*m) n ≤ 3^(3*m) := Nat.pow_le_pow_right (by decide) count
         _ = 27^m := by rw [pow_mul]; norm_num
  have upper := num.trans (Nat.mul_le_mul_right _ p)
  have Bpos : 0 < B := (show 0 < 76*27^m by positivity).trans_le size
  have left := Nat.mul_le_mul_left (76*27^m) le9
  have right := Nat.mul_le_mul_right (32^m) size
  have strict := Nat.mul_lt_mul_of_pos_right coef Bpos
  have double : (2*32^m)*(38*shortcutStep^[5*m] n) < (2*32^m)*B := by
    have both := Nat.mul_le_mul_left 76 upper
    nlinarith only [both,left,right,strict]
  exact Nat.lt_of_mul_lt_mul_left double

theorem paidOfCounts {m B : ℕ} (coef : 684*27^m < 32^m) (size : 76*27^m ≤ B)
    (l : shortcutOddCount (5*m) B ≤ 3*m)
    (r : shortcutOddCount (5*m) (9*B-1) ≤ 3*m) : Paid B :=
  ⟨5*m,lowOddAt (K:=9) coef size (by omega) l,lowOddAt (K:=9) coef size (by omega) r⟩

private noncomputable def exceptions (A S N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun k => ¬Paid (A+S*k))

noncomputable def unpaidCount (A S N : ℕ) : ℕ := (exceptions A S N).card

/-- A finite bound for the number of remaining original-budget parents on any
positive affine family. Both endpoints use the very same fixed orbit clock 5m. -/
theorem countBound (A S : ℕ) (ha : 0 < A) (hs : 0 < S) (m N : ℕ)
    (coef : 684*27^m < 32^m) :
    (unpaidCount A S N : ℝ) ≤ 76*27^m +
      2*((9*(A+S*N)+1 : ℕ)+ (32:ℝ)^m) * (3125/3456 : ℝ)^m := by
  classical
  let b (k : ℕ) := A+S*k
  let q (k : ℕ) := 9*b k-1
  let bad (f : ℕ→ℕ) := (range N).filter (fun k => 3*m < shortcutOddCount (5*m) (f k))
  let M := 9*(A+S*N)+1
  have binj : Injective b := by
    intro x y xy
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel xy)
  have qinj : Injective q := by
    intro x y xy
    have lo (k : ℕ) : 0 < b k := by dsimp [b];omega
    apply binj
    have hx := lo x
    have hy := lo y
    unfold q at xy
    omega
  have upper {k : ℕ} (hk : k < N) : b k ≤ A+S*N := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_left S hk.le) A
  let high := (range M).filter (fun n => 3*m < shortcutOddCount (5*m) n)
  have imageBound (f : ℕ→ℕ) (inj : Injective f) (bounded : ∀ k,k < N → f k < M) :
      (bad f).card ≤ high.card := by
    apply card_le_card_of_injOn f
    · intro k h
      obtain ⟨inN,odd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (bounded k (mem_range.mp inN)),odd⟩
    · intro _ _ _ _ h
      exact inj h
  have bl := imageBound b binj (fun k hk => by have e:=upper hk; dsimp [M];omega)
  have br := imageBound q qinj (fun k hk => by have e:=upper hk; dsimp [q,M];omega)
  have sub : exceptions A S N ⊆ range (76*27^m) ∪ (bad b ∪ bad q) := by
    intro k h
    obtain ⟨inN,miss⟩ := mem_filter.mp h
    by_cases small : b k < 76*27^m
    · apply mem_union_left
      have : k ≤ S*k := Nat.le_mul_of_pos_left k hs
      exact mem_range.mpr (by dsimp [b] at small;omega)
    · apply mem_union_right
      by_cases lo : 3*m < shortcutOddCount (5*m) (b k)
      · exact mem_union_left _ (mem_filter.mpr ⟨inN,lo⟩)
      · apply mem_union_right
        apply mem_filter.mpr
        refine ⟨inN,?_⟩
        by_contra! even
        apply miss
        apply paidOfCounts (B:=b k) coef (Nat.le_of_not_gt small) (Nat.le_of_not_gt lo)
        exact even
  have cards := (card_le_card sub).trans (card_union_le _ _)
  have both := card_union_le (bad b) (bad q)
  rw [card_range] at cards
  have natBound : unpaidCount A S N ≤ 76*27^m+2*high.card := by unfold unpaidCount; omega
  have realBound : (unpaidCount A S N : ℝ) ≤ 76*27^m+2*(high.card : ℝ) := by exact_mod_cast natBound
  have moment := DescentDensity.card_high_oddCount_le m M
  rw [pow_mul,show (2:ℝ)^5=32 by norm_num] at moment
  change (high.card : ℝ) ≤ _ at moment
  change (unpaidCount A S N : ℝ) ≤ 76*27^m+2*((M:ℝ)+32^m)*(3125/3456:ℝ)^m
  linarith [realBound,moment]

private theorem coef40 (m : ℕ) (hm : 40 ≤ m) : 684*27^m < 32^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ,pow_succ]; omega

/-- The remaining parents have density zero in the parameter of each positive
progression, including a progression selected inside one fixed physical profile. -/
theorem densityZero (A S : ℕ) (ha : 0 < A) (hs : 0 < S) :
    Filter.Tendsto (fun N : ℕ => (unpaidCount A S N : ℝ)/N) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε pos
  let L : ℝ := 18*S+1
  have Lpos : 0 < L := by dsimp [L]; positivity
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos pos) Lpos)
      (by norm_num : (3125/3456 : ℝ) < 1)
  let m := j+40
  let ρ : ℝ := (3125/3456 : ℝ)^m
  have nonneg : 0 ≤ ρ := by dsimp [ρ]; positivity
  have rate : ρ ≤ (3125/3456 : ℝ)^j := by
    dsimp [ρ,m]
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have coeff : 18*(S:ℝ)*ρ < ε/2 := by
    have e := (lt_div_iff₀ Lpos).mp (lt_of_le_of_lt rate hj)
    dsimp [L] at e
    nlinarith only [e,nonneg]
  let C : ℝ := 76*27^m+2*(9*A+1+32^m)*ρ
  refine ⟨⌈2*C/ε⌉₊+1,fun N hN => ?_⟩
  have Npos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ceil : 2*C/ε ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2*C/ε⌉₊ ≤ N))
  have budget := (div_le_iff₀ pos).mp ceil
  have count := countBound A S ha hs m N (coef40 _ (by dsimp [m]; omega))
  push_cast at count
  change (unpaidCount A S N : ℝ) ≤ 76*27^m + 2*(9*((A:ℝ)+S*N)+1+32^m)*ρ at count
  have split : (unpaidCount A S N : ℝ) ≤ C + (18*(S:ℝ)*ρ)*N := by
    dsimp [C]; convert count using 1; ring
  have head := mul_lt_mul_of_pos_right coeff Npos
  have positive : 0 ≤ (unpaidCount A S N : ℝ)/N := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg positive]
  apply (div_lt_iff₀ Npos).mpr
  nlinarith only [budget,split,head]


/-- The binary cofactor residues whose common orbit certificate exceeds its odd-step limit. -/
def mask (m A S : ℕ) : Finset ℕ :=
  (range (2^(10*m))).filter (fun k => 3*m < shortcutOddCount (5*m) (A+S*k))

private theorem period (m x : ℕ) :
    shortcutOddCount (5*m) (x%(2^(10*m)))=shortcutOddCount (5*m) x := by
  have dv : 2^(5*m)∣2^(10*m) := pow_dvd_pow 2 (by omega)
  rw [←shortcutOddCount_mod_pow (5*m) (x%2^(10*m)),Nat.mod_mod_of_dvd _ dv,
    shortcutOddCount_mod_pow]

/-- The upper-cofactor class count is uniform in the row, offset, and odd stride. -/
theorem maskBound (m A S : ℕ) (odd : Odd S) :
    ((mask m A S).card : ℝ) ≤ (2:ℝ)^(10*m)*(3125/3456:ℝ)^m := by
  let M := 2^(10*m)
  let high := (range M).filter (fun n => 3*m < shortcutOddCount (5*m) n)
  have inj : (mask m A S).card ≤ high.card := by
    apply card_le_card_of_injOn (fun j => (A+S*j)%M)
    · intro k h
      obtain ⟨_,bad⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by dsimp [M]; positivity)),(period m _).symm ▸ bad⟩
    · intro i hi j hj eq
      have ii := mem_range.mp (mem_filter.mp hi).1
      have jj := mem_range.mp (mem_filter.mp hj).1
      have cop : M.Coprime S := (odd.coprime_two_left).pow_left _
      have e : A+S*i ≡ A+S*j [MOD M] := eq
      have e' := (Nat.ModEq.add_left_cancel' A e).cancel_left_of_coprime cop
      change i < M at ii
      change j < M at jj
      change i%M=j%M at e'
      rwa [Nat.mod_eq_of_lt ii,Nat.mod_eq_of_lt jj] at e'
  have bound := shortcutOddCount_high_card_le m
  exact (by exact_mod_cast inj : ((mask m A S).card:ℝ) ≤ (high.card:ℝ)).trans bound

theorem outsideCount {m A S j : ℕ} (good : j%(2^(10*m))∉mask m A S) :
    shortcutOddCount (5*m) (A+S*j) ≤ 3*m := by
  let M := 2^(10*m)
  have jin : j%M∈range M := mem_range.mpr (Nat.mod_lt _ (by dsimp [M]; positivity))
  have ok : shortcutOddCount (5*m) (A+S*(j%M)) ≤ 3*m := by
    by_contra! h
    exact good (mem_filter.mpr ⟨jin,h⟩)
  have equal : A+S*(j%M) ≡ A+S*j [MOD M] :=
    ((Nat.mod_modEq j M).mul_left S).add_left A
  have one := period m (A+S*(j%M))
  have two := period m (A+S*j)
  have eq : (A+S*(j%M))%M=(A+S*j)%M := equal
  change shortcutOddCount (5*m) ((A+S*(j%M))%M)=_ at one
  rw [eq] at one
  exact (one.symm.trans two) ▸ ok


/-- Full physical cofactor progressions use u=u₀+147456j. Their common upper
landing has odd stride 27·3^(t+7), independently of the nine physical depths. -/
def cofactor (u₀ j : ℕ) := u₀+147456*j
def upperCofactor (t v₀ j : ℕ) := v₀+18*3^(t+7)*j

private theorem physicalAt {t u₀ v₀ : ℕ} (h : 3^(t+7)*u₀=1+8192*v₀) (j : ℕ) :
    3^(t+7)*cofactor u₀ j=1+8192*upperCofactor t v₀ j := by
  unfold cofactor upperCofactor
  rw [Nat.mul_add,h]
  ring

private theorem oddAt {v₀ : ℕ} (odd : Odd v₀) (t j : ℕ) : Odd (upperCofactor t v₀ j) := by
  obtain ⟨r,e⟩ := odd
  refine ⟨r+9*3^(t+7)*j,?_⟩
  unfold upperCofactor;rw [e];ring

private theorem orbitRoom (m : ℕ) (hm : 100 ≤ m) : 76*65536*27^m < 32^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ,pow_succ];omega

theorem deepLanding {t k u₀ v₀ m j : ℕ}
    (rowsize : 3^(t+8)+8192 ≤ 16384*65536*2^(t+k))
    (hu₀ : 0 < u₀) (h : 3^(t+7)*u₀=1+8192*v₀) (hm : 100 ≤ m)
    (size : 76*27^m ≤ 2^(t+k)*cofactor u₀ j)
    (good : j%2^(10*m)∉mask m ((3*v₀+1)/2) (27*3^(t+7))) :
    38*shortcutStep^[5*m] ((3*upperCofactor t v₀ j+1)/2) < 2^(t+k)*cofactor u₀ j := by
  let U := cofactor u₀ j
  let V := upperCofactor t v₀ j
  have Upos : 0 < U := by dsimp [U,cofactor];omega
  have prod := physicalAt h j
  change 3^(t+7)*U=1+8192*V at prod
  have form : (3*V+1)/2=(3*v₀+1)/2+27*3^(t+7)*j := by
    have ex : 3*V+1=(3*v₀+1)+2*(27*3^(t+7)*j) := by dsimp [V,upperCofactor];ring
    rw [ex];omega
  have count := outsideCount good
  apply lowOddAt (orbitRoom m hm) size ?_ (form ▸ count)
  change (3*V+1)/2 ≤ 65536*(2^(t+k)*U)
  have row := Nat.mul_le_mul_right U rowsize
  rw [show 3^(t+8)=3*3^(t+7) by rw [show t+8=t+7+1 by omega,pow_succ];ring] at row
  have pos : 8192 ≤ 8192*U := Nat.le_mul_of_pos_right _ Upos
  have div : 2*((3*V+1)/2) ≤ 3*V+1 := Nat.mul_div_le _ _
  nlinarith only [row,pos,prod,div]


/-- Taking the small initial indices into the residue mask makes the certificates
valid from the first member of each retained progression. -/
def fullMask (m A S : ℕ) : Finset ℕ := mask m A S ∪ range (76*27^m)

theorem fullMaskBound (m A S : ℕ) (odd : Odd S) :
    ((fullMask m A S).card : ℝ) ≤ (2:ℝ)^(10*m)*(3125/3456:ℝ)^m+76*27^m := by
  have union := card_union_le (mask m A S) (range (76*27^m))
  rw [card_range] at union
  have cast : ((fullMask m A S).card:ℝ) ≤ ((mask m A S).card:ℝ)+76*27^m := by
    exact_mod_cast union
  linarith [cast,maskBound m A S odd]


/- A concrete bound with no finite-prefix exceptions: at least 99.995 percent
of all classes in the shared period consist entirely of certified parents. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem fullMaskAtOneHundred (A S : ℕ) (odd : Odd S) :
    20000*(fullMask 100 A S).card < 2^1000 := by
  have bound := fullMaskBound 100 A S odd
  have strict : (20000:ℝ)*((2:ℝ)^1000*(3125/3456:ℝ)^100+76*27^100) < 2^1000 := by
    have natCheck : (20000:ℕ)*(2^1000*3125^100+76*27^100*3456^100) < 2^1000*3456^100 := by decide +kernel
    have realCheck : (20000:ℝ)*(2^1000*3125^100+76*27^100*3456^100) < 2^1000*3456^100 := by exact_mod_cast natCheck
    have denom : (0:ℝ) < 3456^100 := by positivity
    calc (20000:ℝ)*(2^1000*(3125/3456:ℝ)^100+76*27^100) =
         (20000*(2^1000*3125^100+76*27^100*3456^100))/3456^100 := by
           rw [div_pow]
           generalize (2:ℝ)^1000=a
           generalize (3125:ℝ)^100=b
           generalize (27:ℝ)^100=c
           generalize eq : (3456:ℝ)^100=d
           rw [eq] at denom
           field_simp
      _ < 2^1000 := (div_lt_iff₀ denom).mpr realCheck
  have hr : (20000:ℝ)*((fullMask 100 A S).card:ℝ) < 2^1000 :=
    (mul_le_mul_of_nonneg_left bound (by norm_num)).trans_lt strict
  exact_mod_cast hr

private theorem fullOutside {m A S j : ℕ} (hit : j%2^(10*m)∉fullMask m A S) :
    76*27^m ≤ j ∧ j%2^(10*m)∉mask m A S := by
  have low : ¬ j%2^(10*m) < 76*27^m := fun h =>
    hit (mem_union_right _ (mem_range.mpr h))
  exact ⟨(le_of_not_gt low).trans (Nat.mod_le _ _),fun h => hit (mem_union_left _ h)⟩

/-- Deep clock-13 indices whose two uppers normalize at phase t+7. -/
def Deep (t k : ℕ) : Prop := 6 ≤ t+k ∧ (k=4 ∨ k=5) ∧ t ≤ 35

private theorem rowBudget {t k : ℕ} (row : Deep t k) :
    3^(t+8)+8192 ≤ 16384*65536*2^(t+k) := by
  let i : Fin 36 := ⟨t,by obtain ⟨_,_,h⟩:=row;omega⟩
  have all : ∀ i : Fin 36, 3^(i.val+8)+8192 ≤ 16384*65536*2^(i.val+4) := by decide
  have smaller : 4 ≤ k := by rcases row.2.1 with rfl|rfl <;> decide
  apply (all i).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by dsimp [i];omega))

private theorem strip {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (e u : ℕ) :
    P (2^e*u) ↔ P u := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)


/-- On every one of the nine unresolved deep original rows, the single
exception mask suffices simultaneously for all compatible W and invariant P. -/
theorem deepOriginalOutside {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {t k u₀ v₀ m j : ℕ} (row : Deep t k)
    (hu : 0 < u₀) (ov : Odd v₀) (eq : 3^(t+7)*u₀=1+8192*v₀) (hm : 100 ≤ m)
    (size : 76*27^m ≤ 2^(t+k)*cofactor u₀ j)
    (hit : j%2^(10*m)∉mask m ((3*v₀+1)/2) (27*3^(t+7)))
    (below : TriplingAgreementBelowWith W P (2^(t+k)*cofactor u₀ j)) :
    P (2^(t+k)*cofactor u₀ j) ↔ P (9*(2^(t+k)*cofactor u₀ j)-1) := by
  have depth := row.1
  have kcase := row.2.1
  have coef := rowBudget row
  have Upos : 0 < cofactor u₀ j := by unfold cofactor;omega
  have Vodd := oddAt ov t j
  have phase : t+7=(t+k)+2 ∨ t+7=(t+k)+3 := by rcases kcase with rfl|rfl <;> omega
  have toV := triplingUpperHalving_upperLabel hp Upos (by decide : 2 ≤ 13) phase (physicalAt eq j)
  have hn : ¬Even (upperCofactor t v₀ j) := Nat.not_even_iff_odd.mpr Vodd
  have upper := toV.trans (by simpa [shortcutStep,hn] using hp (upperCofactor t v₀ j) :
    P (upperCofactor t v₀ j) ↔ P ((3*upperCofactor t v₀ j+1)/2))
  have floor := (extendedTriplingWeight_ge _).trans (hw.1 (2^(t+k)*cofactor u₀ j))
  have lt : 38 < 2^(t+k) := (by decide : 38 < 2^6).trans_le (Nat.pow_le_pow_right (by decide) depth)
  have low := (strip hp (t+k) (cofactor u₀ j)).trans (TriplingInitialInterval38.initial_interval hp hw
    below Upos ((Nat.mul_lt_mul_of_pos_right lt Upos).trans_le floor))
  have landed := deepLanding coef hu eq hm size hit
  let y := (3*upperCofactor t v₀ j+1)/2
  have ypos : 0 < y := by have hv:=Vodd.pos; dsimp [y];omega
  have zpos := iterPos (5*m) y ypos
  have paid := TriplingInitialInterval38.initial_interval hp hw below zpos
    (landed.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  exact low.trans (upper.trans ((toIter hp (5*m) y).trans paid)).symm

theorem deepMaskBound (t v₀ m : ℕ) :
    ((mask m ((3*v₀+1)/2) (27*3^(t+7))).card : ℝ) ≤ (2:ℝ)^(10*m)*(3125/3456:ℝ)^m :=
  maskBound m _ _ ((by decide : Odd 27).mul ((by decide : Odd 3).pow))


/-- The one shallow holdout has the same mask bound. Its upper cofactor is
always in the original interval; the fourteenth lower iterate has odd stride 19683. -/
theorem shallowOutside {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {m j : ℕ} (hm : 100 ≤ m)
    (size : 76*27^m ≤ 96787+147456*j)
    (good : j%2^(10*m)∉mask m 12920 19683)
    (below : TriplingAgreementBelowWith W P (96787+147456*j)) :
    P (96787+147456*j) ↔ P (9*(96787+147456*j)-1) := by
  let B := 96787+147456*j
  let y := 12920+19683*j
  have cap := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have low : shortcutStep^[14] B=y := by
    rw [show B=96787+2^14*(9*j) by dsimp [B];omega, shortcutIterate_add_pow,
      show shortcutStep^[14] 96787=12920 by decide,show shortcutSlope 14 96787=2187 by decide]
    dsimp [y]; omega
  have hi : shortcutStep^[13] (9*B-1)=319+486*j := by
    rw [show 9*B-1=871082+2^13*(162*j) by dsimp [B];omega, shortcutIterate_add_pow,
      show shortcutStep^[13] 871082=319 by decide,show shortcutSlope 13 871082=3 by decide]
    omega
  have count : shortcutOddCount (5*m) y ≤ 3*m := outsideCount good
  have sz : y ≤ 65536*B := by dsimp [B,y];omega
  have room := lowOddAt (orbitRoom m hm) size sz count
  have pos : 0 < y := by dsimp [y];omega
  have first := TriplingInitialInterval38.initial_interval hp hw below (iterPos (5*m) y pos) (room.trans_le cap)
  have last := TriplingInitialInterval38.initial_interval hp hw below (by omega : 0 < 319+486*j)
    ((by dsimp [B];omega : 38*(319+486*j) < B).trans_le cap)
  have l := toIter hp 14 B
  have r := toIter hp 13 (9*B-1)
  rw [low] at l
  rw [hi] at r
  exact (l.trans ((toIter hp (5*m) y).trans first)).trans (r.trans last).symm

theorem shallowMaskBound (m : ℕ) :
    ((mask m 12920 19683).card : ℝ) ≤ (2:ℝ)^(10*m)*(3125/3456:ℝ)^m :=
  maskBound m _ _ (by decide)


/-- All members of each good class, including the least representative, satisfy the
true physical comparison at the original parent and for every compatible W. -/
theorem deepFullClasses {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {t k u₀ v₀ m j : ℕ} (row : Deep t k)
    (hu : 0 < u₀) (ov : Odd v₀) (eq : 3^(t+7)*u₀=1+8192*v₀) (hm : 100 ≤ m)
    (hit : j%2^(10*m)∉fullMask m ((3*v₀+1)/2) (27*3^(t+7)))
    (below : TriplingAgreementBelowWith W P (2^(t+k)*cofactor u₀ j)) :
    P (2^(t+k)*cofactor u₀ j) ↔ P (9*(2^(t+k)*cofactor u₀ j)-1) := by
  obtain ⟨h,g⟩ := fullOutside hit
  have jle : j ≤ cofactor u₀ j := by unfold cofactor;omega
  exact deepOriginalOutside hp hw row hu ov eq hm
    ((h.trans jle).trans (Nat.le_mul_of_pos_left _ (by positivity))) g below

theorem shallowFullClasses {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {m j : ℕ} (hm : 100 ≤ m)
    (hit : j%2^(10*m)∉fullMask m 12920 19683)
    (below : TriplingAgreementBelowWith W P (96787+147456*j)) :
    P (96787+147456*j) ↔ P (9*(96787+147456*j)-1) := by
  obtain ⟨h,g⟩ := fullOutside hit
  exact shallowOutside hp hw hm (by omega) g below

#print axioms deepFullClasses
#print axioms shallowFullClasses

#print axioms shallowOutside

#print axioms deepOriginalOutside
#print axioms deepMaskBound

#print axioms deepLanding
#print axioms maskBound
#print axioms outsideCount
#print axioms originalComparison
#print axioms countBound
#print axioms densityZero
end CollatzConjecture.TriplingOriginalOrbitCoverage
