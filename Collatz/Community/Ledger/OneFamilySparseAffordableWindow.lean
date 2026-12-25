import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Collatz.Community.Ledger.OneFamilySparsePositiveClock

namespace CollatzConjecture.OneFamilySparseAffordableWindow

open Function
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- An integer enclosure for the inverse slope on a segment above a floor. -/
private theorem window (h y M : ℕ) (large : ∀ i < h, M ≤ 3*(shortcutStep^[i] y)) :
    ∃ o ≤ h, 3^o*y ≤ 2^h*(shortcutStep^[h] y) ∧
      M*(2^h*(shortcutStep^[h] y)) ≤ M*(3^o*y)+o*(2^h*(shortcutStep^[h] y)) := by
  induction h with
  | zero => exact ⟨0,le_rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨o, oh, lower, upper⟩ := ih (fun i hi => large i (by omega))
    let x := shortcutStep^[n] y
    let e := 2^n
    have pos := large n (by omega)
    change M ≤ 3*x at pos
    change 3^o*y ≤ e*x at lower
    change M*(e*x) ≤ M*(3^o*y) + o*(e*x) at upper
    by_cases ev : Even x
    · have tick : 2*shortcutStep x = x := by
        rw [shortcutStep,ite_eq_left ev]
        rw [Nat.even_iff] at ev
        omega
      have scale : 2^(n+1)*(shortcutStep^[n+1] y) = e*x := by
        rw [pow_succ,iterate_succ_apply',Nat.mul_assoc]
        exact congrArg (e*·) tick
      refine ⟨o,by omega,?_,?_⟩ <;> rwa [scale]
    · have tick : 2*shortcutStep x = 3*x+1 := by
        rw [shortcutStep,ite_eq_right ev]
        rw [Nat.even_iff] at ev
        omega
      have scale : 2^(n+1)*(shortcutStep^[n+1] y) = 3*(e*x)+e := by
        rw [pow_succ,iterate_succ_apply',Nat.mul_assoc]
        change e*(2*shortcutStep x) = _
        rw [tick]
        ring
      refine ⟨o+1,by omega,?_,?_⟩
      · rw [scale,pow_succ]
        nlinarith only [Nat.mul_le_mul_left 3 lower,Nat.zero_le e]
      · rw [scale,pow_succ]
        nlinarith only [Nat.mul_le_mul_left 3 upper,Nat.mul_le_mul_left e pos,Nat.zero_le (o*e),Nat.zero_le e]

private def low (A U h o : ℕ) : ℕ :=
  max ((2*A-1)/3+1) ((2^h*U*(2*A-1-o))/((2*A-1)*3^o))

private def high (A U h o : ℕ) : ℕ := min A ((2^h*U)/3^o)

private def suffix (A U : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (y=U)
  | h+1, y => decide (A < shortcutStep y) && suffix A U h (shortcutStep y)

private theorem suffix_true {A U h y : ℕ} (reach : shortcutStep^[h] y=U)
    (stay : ∀ i, 0 < i → i≤h → A < shortcutStep^[i] y) : suffix A U h y=true := by
  induction h generalizing y with
  | zero => simpa [suffix] using reach
  | succ h ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (by simpa using stay 1 (by decide) (by omega)),?_⟩
    rw [iterate_succ_apply] at reach
    apply ih reach
    intro i ip ih'
    exact (iterate_succ_apply shortcutStep i y) ▸ stay (i+1) (by omega) (by omega)

private def atDepth (A U h : ℕ) : Bool :=
  (List.range (h+1)).any fun o =>
      let l := low A U h o
      (List.range (high A U h o + 1-l)).any fun r =>
        decide ((l+r)%2=1) && suffix A U h (l+r)

private def scan (A U H : ℕ) : Bool := (List.range (H+1)).any (atDepth A U)

private theorem lastBlock {A U H : ℕ} («over» : A<U)
    (hit : ∃ j≤H, ∃ y≤A, shortcutStep^[j] y=U) :
    ∃ y h, h≤H ∧ y≤A ∧ shortcutStep^[h] y=U ∧ y%2=1 ∧
      2*A-1 < 3*y ∧ (∀ i, 0 < i → i≤h → A < shortcutStep^[i] y) ∧ ∀ i<h, 2*A-1 ≤ 3*(shortcutStep^[i] y) := by
  classical
  obtain ⟨j,jH,hy⟩ := hit
  let P : ℕ → Prop := fun i => ∃ y≤A, shortcutStep^[i] y=U
  have ex : ∃ i, P i := ⟨j,hy⟩
  let h := Nat.find ex
  have hj : h≤j := Nat.find_min' ex hy
  obtain ⟨y, yA, reach⟩ := Nat.find_spec ex
  change shortcutStep^[h] y=U at reach
  have hh : 0<h := by
    by_contra! hz
    have hzero : h=0 := by omega
    simpa [hzero] using («over».not_ge (reach ▸ (show shortcutStep^[h] y≤A by simpa [hzero] using yA)))
  have stay : ∀ i, 0 < i → i≤h → A < shortcutStep^[i] y := by
    intro i ip ih
    by_contra! small
    have w : P (h-i) := ⟨_,small,by rw [←iterate_add_apply,Nat.sub_add_cancel ih]; exact reach⟩
    exact Nat.find_min ex (by change h-i<h; omega) w
  have first : A < shortcutStep y := by simpa using stay 1 (by decide) hh
  have odd : y%2=1 := by
    by_contra! ne
    have ev : Even y := Nat.even_iff.mpr (by omega)
    rw [shortcutStep,ite_eq_left ev] at first
    omega
  have ne : ¬Even y := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right ne] at first
  refine ⟨y,h,hj.trans jH,yA,reach,odd,by omega,stay,?_⟩
  intro i il
  by_cases iz : i=0
  · simp [iz]; omega
  · have := stay i (by omega) il.le
    omega

theorem scan_of_hit {A U H : ℕ} («over» : A<U)
    (hit : ∃ j≤H, ∃ y≤A, shortcutStep^[j] y=U) : scan A U H=true := by
  obtain ⟨y,h,hH,yA,reach,odd,cheap,stay,large⟩ := lastBlock «over» hit
  obtain ⟨o,oh,lower,upper⟩ := window h y (2*A-1) large
  rw [reach] at lower upper
  have lowY : low A U h o ≤ y := by
    apply max_le (by omega)
    apply Nat.div_le_of_le_mul
    by_cases op : o≤2*A-1
    · have de := Nat.sub_add_cancel op
      nlinarith only [upper,congrArg ((2^h*U)*·) de]
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge op)]
  have hiY : y ≤ high A U h o := by
    apply le_min yA
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    simpa [Nat.mul_comm] using lower
  simp only [scan,atDepth,List.any_eq_true,List.mem_range,Bool.and_eq_true_iff,decide_eq_true_eq]
  refine ⟨h,by omega,o,by omega,y-low A U h o,by omega,?_⟩
  simpa [Nat.add_sub_of_le lowY] using And.intro odd (suffix_true reach stay)

private abbrev B : ℕ := 12763666160888146216791924173879551285436077748364373167418

private def block (g : ℕ) : Bool :=
  (List.range 4).any fun k => atDepth (B/196609) (9*B-1) (4*g+k)

private theorem atDepth_of_block {h g : ℕ} (eq : h/4=g) (no : block g=false) :
    atDepth (B/196609) (9*B-1) h=false := by
  cases ok : atDepth (B/196609) (9*B-1) h with
  | false => rfl
  | true =>
    have yes : block g=true := by
      apply List.any_eq_true.mpr
      refine ⟨h%4,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
      simpa only [show 4*g+h%4=h by omega] using ok
    simp [no] at yes

private theorem block0 : block 0=false := by decide +kernel
private theorem block1 : block 1=false := by decide +kernel
private theorem block2 : block 2=false := by decide +kernel
private theorem block3 : block 3=false := by decide +kernel
private theorem block4 : block 4=false := by decide +kernel
private theorem block5 : block 5=false := by decide +kernel
private theorem block6 : block 6=false := by decide +kernel
private theorem block7 : block 7=false := by decide +kernel
private theorem block8 : block 8=false := by decide +kernel
private theorem block9 : block 9=false := by decide +kernel
private theorem block10 : block 10=false := by decide +kernel
private theorem block11 : block 11=false := by decide +kernel
private theorem block12 : block 12=false := by decide +kernel
private theorem block13 : block 13=false := by decide +kernel
private theorem block14 : block 14=false := by decide +kernel
private theorem block15 : block 15=false := by decide +kernel
private theorem block16 : block 16=false := by decide +kernel
private theorem block17 : block 17=false := by decide +kernel
private theorem block18 : block 18=false := by decide +kernel
private theorem block19 : block 19=false := by decide +kernel
private theorem block20 : block 20=false := by decide +kernel
private theorem block21 : block 21=false := by decide +kernel
private theorem block22 : block 22=false := by decide +kernel
private theorem block23 : block 23=false := by decide +kernel
private theorem block24 : block 24=false := by decide +kernel
private theorem block25 : block 25=false := by decide +kernel
private theorem block26 : block 26=false := by decide +kernel
private theorem block27 : block 27=false := by decide +kernel
private theorem block28 : block 28=false := by decide +kernel
private theorem block29 : block 29=false := by decide +kernel
private theorem block30 : block 30=false := by decide +kernel
private theorem block31 : block 31=false := by decide +kernel
private theorem block32 : block 32=false := by decide +kernel
private theorem block33 : block 33=false := by decide +kernel
private theorem block34 : block 34=false := by decide +kernel
private theorem block35 : block 35=false := by decide +kernel
private theorem block36 : block 36=false := by decide +kernel
private theorem block37 : block 37=false := by decide +kernel
private theorem block38 : block 38=false := by decide +kernel
private theorem block39 : block 39=false := by decide +kernel
private theorem block40 : block 40=false := by decide +kernel
private theorem block41 : block 41=false := by decide +kernel
private theorem block42 : block 42=false := by decide +kernel
private theorem block43 : block 43=false := by decide +kernel
private theorem block44 : block 44=false := by decide +kernel
private theorem block45 : block 45=false := by decide +kernel
private theorem block46 : block 46=false := by decide +kernel
private theorem block47 : block 47=false := by decide +kernel
private theorem block48 : block 48=false := by decide +kernel

private theorem excluded : scan (B/196609) (9*B-1) 194=false := by
  cases yes : scan (B/196609) (9*B-1) 194 with
  | false => rfl
  | true =>
    obtain ⟨h,mem,live⟩ := List.any_eq_true.mp yes
    have cap := List.mem_range.mp mem
    have ranges : h/4=0 ∨ h/4=1 ∨ h/4=2 ∨ h/4=3 ∨ h/4=4 ∨ h/4=5 ∨ h/4=6 ∨ h/4=7 ∨ h/4=8 ∨ h/4=9 ∨ h/4=10 ∨ h/4=11 ∨ h/4=12 ∨ h/4=13 ∨ h/4=14 ∨ h/4=15 ∨ h/4=16 ∨ h/4=17 ∨ h/4=18 ∨ h/4=19 ∨ h/4=20 ∨ h/4=21 ∨ h/4=22 ∨ h/4=23 ∨ h/4=24 ∨ h/4=25 ∨ h/4=26 ∨ h/4=27 ∨ h/4=28 ∨ h/4=29 ∨ h/4=30 ∨ h/4=31 ∨ h/4=32 ∨ h/4=33 ∨ h/4=34 ∨ h/4=35 ∨ h/4=36 ∨ h/4=37 ∨ h/4=38 ∨ h/4=39 ∨ h/4=40 ∨ h/4=41 ∨ h/4=42 ∨ h/4=43 ∨ h/4=44 ∨ h/4=45 ∨ h/4=46 ∨ h/4=47 ∨ h/4=48 := by omega
    rcases ranges with r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
    · simp [atDepth_of_block r block0] at live
    · simp [atDepth_of_block r block1] at live
    · simp [atDepth_of_block r block2] at live
    · simp [atDepth_of_block r block3] at live
    · simp [atDepth_of_block r block4] at live
    · simp [atDepth_of_block r block5] at live
    · simp [atDepth_of_block r block6] at live
    · simp [atDepth_of_block r block7] at live
    · simp [atDepth_of_block r block8] at live
    · simp [atDepth_of_block r block9] at live
    · simp [atDepth_of_block r block10] at live
    · simp [atDepth_of_block r block11] at live
    · simp [atDepth_of_block r block12] at live
    · simp [atDepth_of_block r block13] at live
    · simp [atDepth_of_block r block14] at live
    · simp [atDepth_of_block r block15] at live
    · simp [atDepth_of_block r block16] at live
    · simp [atDepth_of_block r block17] at live
    · simp [atDepth_of_block r block18] at live
    · simp [atDepth_of_block r block19] at live
    · simp [atDepth_of_block r block20] at live
    · simp [atDepth_of_block r block21] at live
    · simp [atDepth_of_block r block22] at live
    · simp [atDepth_of_block r block23] at live
    · simp [atDepth_of_block r block24] at live
    · simp [atDepth_of_block r block25] at live
    · simp [atDepth_of_block r block26] at live
    · simp [atDepth_of_block r block27] at live
    · simp [atDepth_of_block r block28] at live
    · simp [atDepth_of_block r block29] at live
    · simp [atDepth_of_block r block30] at live
    · simp [atDepth_of_block r block31] at live
    · simp [atDepth_of_block r block32] at live
    · simp [atDepth_of_block r block33] at live
    · simp [atDepth_of_block r block34] at live
    · simp [atDepth_of_block r block35] at live
    · simp [atDepth_of_block r block36] at live
    · simp [atDepth_of_block r block37] at live
    · simp [atDepth_of_block r block38] at live
    · simp [atDepth_of_block r block39] at live
    · simp [atDepth_of_block r block40] at live
    · simp [atDepth_of_block r block41] at live
    · simp [atDepth_of_block r block42] at live
    · simp [atDepth_of_block r block43] at live
    · simp [atDepth_of_block r block44] at live
    · simp [atDepth_of_block r block45] at live
    · simp [atDepth_of_block r block46] at live
    · simp [atDepth_of_block r block47] at live
    · simp [atDepth_of_block r block48] at live

theorem ancestor_miss : TriplingShortAncestorResidual.search B 194 (9*B-1)=false := by
  cases flag : TriplingShortAncestorResidual.search B 194 (9*B-1) with
  | false => rfl
  | true =>
    obtain ⟨y,j,_,pay,jH,reach⟩ := (TriplingShortAncestorResidual.search_iff ..).mp flag
    have «over» : B/196609 < 9*B-1 := by decide
    have pass := scan_of_hit «over» ⟨j,jH,y,
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm] using pay),reach⟩
    simp [excluded] at pass

private theorem forward_miss : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false := by
  decide +kernel

private theorem bank_miss : TriplingExactWordDecision.bank B (6*B-1)=false := by
  decide +kernel

theorem residual : TriplingFullHorizonResidual.Residual4 (OneFamilySparsePositiveClock.buyer 26213) := by
  change TriplingFullHorizonResidual.test4 (B/144)=false
  have coord : 10+144*(B/144)=B := by decide
  have full : B.log2+1=194 := by decide
  have short : TriplingSymmetricResidual.clock B=194 := by decide
  have other : TriplingShortAncestorResidual.shortAncestor B (9*B-1)=false := by
    rw [←TriplingShortAncestorResidual.reverse_search_eq,full,ancestor_miss]
  unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  simp only [coord,full,short,ancestor_miss,forward_miss,bank_miss,other,
    Bool.or_false,Bool.and_false]

#print axioms ancestor_miss
#print axioms residual
end CollatzConjecture.OneFamilySparseAffordableWindow
