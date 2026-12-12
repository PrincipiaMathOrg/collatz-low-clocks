import Collatz.Community.Ledger.WholeParentSaving
import Collatz.Community.Ledger.TranslatedParityVisits

namespace CollatzConjecture.TranslatedParentSaving
open Finset WholeParentPowerBlocks EvenCoverParentDensity TriplingNineStackedThree
open TranslatedParityVisits

def row (a d A Y : ℕ) : Finset ℕ :=
  (Ioc A (A+Y)).filter fun k => Bottom (a+d*k) ∧ Accepted (a+d*k) ≠ true

def callers (A Y : ℕ) : Finset ℕ :=
  (Ioc A (A+Y)).filter fun b => Bottom b ∧ Accepted b ≠ true

private theorem identity (A Y : ℕ) : row 0 1 A Y=callers A Y := by simp [row,callers]

/-- Only the odd factor of the stride must permute residues. Arbitrary intercepts
do not change the number of bad visits to a full period. -/
theorem translated_block {n a H u A Y : ℕ} (depth : 2420≤n) (hp : 0<H) (odd : Odd u)
    (size : 2^(680*n)≤a+H*u*(A+1)) :
    gain^n*(row a (H*u) A Y).card ≤ 2*(H*Y+2^(680*n)) := by
  let b:=a+H*u*(A+1)
  have bp : 0<b := (Nat.two_pow_pos _).trans_le size
  let lo:=visits n Y H u b
  let hi:=visits n Y H (9*u) (9*b-1)
  have union : (row a (H*u) A Y).card ≤ (lo ∪ hi).card := by
    apply card_le_card_of_injOn (fun k => k-(A+1)) _
    · intro i hi' j hj same
      change i-(A+1)=j-(A+1) at same
      have iok:=(mem_Ioc.mp (mem_filter.mp hi').1).1
      have jok:=(mem_Ioc.mp (mem_filter.mp hj).1).1
      omega
    intro k hk
    obtain ⟨within,bot,unpaid⟩:=mem_filter.mp hk
    obtain ⟨p,len⟩:=mem_Ioc.mp within
    let t:=k-(A+1)
    have rt : t∈range Y := mem_range.mpr (by dsimp [t];omega)
    have orig : a+H*u*k=u*(H*t)+b := by
      have index : k=t+(A+1) := by dsimp [t];omega
      rw [index];dsimp [b];ring
    have top : 9*(a+H*u*k)-1=(9*u)*(H*t)+(9*b-1) := by
      rw [orig,Nat.mul_add,Nat.mul_assoc]
      omega
    have big : 2^(680*n)≤a+H*u*k := by rw [orig];exact size.trans (Nat.le_add_left ..)
    have bad : 429*n<shortcutOddCount (680*n) (a+H*u*k) ∨ 429*n<shortcutOddCount (680*n) (9*(a+H*u*k)-1) := by
      by_contra! good
      exact unpaid (accepts_of (WholeParentSaving.parent680 depth big good.1 good.2))
    change t ∈ lo ∪ hi
    rcases bad with l|r
    · apply mem_union_left
      exact mem_filter.mpr ⟨rt,orig ▸ l⟩
    · apply mem_union_right
      exact mem_filter.mpr ⟨rt,top ▸ r⟩
  have l:=visit_bound n Y b hp odd
  have r:=visit_bound n Y (9*b-1) hp ((by decide : Odd (9:ℕ)).mul odd)
  have count:=Nat.mul_le_mul_left (gain^n) (union.trans (card_union_le ..))
  rw [Nat.mul_add] at count
  dsimp only [lo,hi] at count
  omega

/-- On an interval whose first physical parent is at least its length,
the constant depends only on the dyadic factor H of the stride. -/
theorem late_row {a H u A Y : ℕ} (large : period^2420≤Y) (hp : 0<H) (odd : Odd u)
    (first : Y≤a+H*u*(A+1)) :
    (row a (H*u) A Y).card^20 ≤ ((2*(H+1))*gain)^20*Y^19 := by
  let n:=Nat.log period Y
  have pp : 0<period := Nat.two_pow_pos _
  have pgt : 1<period := by decide +kernel
  have yp : 0<Y := (Nat.pow_pos pp (n:=2420)).trans_le large
  have depth : 2420≤n := Nat.le_log_of_pow_le pgt large
  have low : 2^(680*n)≤Y := by rw [pow_mul];exact Nat.pow_log_le_self period yp.ne'
  have upper : Y≤period^(n+1) := (Nat.lt_pow_succ_log_self pgt Y).le
  have bound:=translated_block (a:=a) (A:=A) (Y:=Y) depth hp odd (low.trans first)
  apply raise _ upper
  nlinarith only [bound,low]

theorem late_interval {A Y : ℕ} (large : period^2420≤Y) (offset : Y≤A) :
    (callers A Y).card^20 ≤ (4*gain)^20*Y^19 := by
  have h:=late_row (a:=0) (H:=1) (u:=1) (A:=A) large (by decide) (by decide) (by omega)
  simpa only [one_mul,identity] using h

/-- Uniform in the starting position A, including intervals starting below their length. -/
theorem every_interval {A Y : ℕ} (large : cutoff≤Y) :
    (callers A Y).card^20 ≤ (2^19*constant)*Y^19 := by
  by_cases late : Y≤A
  · have small : period^2420≤cutoff := by
      unfold cutoff
      exact Nat.pow_le_pow_right (show 0<period from Nat.two_pow_pos _) (by decide)
    have h:=late_interval (small.trans large) late
    have cf : (4*gain)^20≤constant := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 4≤26)) 20
    have widen : constant≤2^19*constant := Nat.le_mul_of_pos_left _ (by decide +kernel)
    exact h.trans (Nat.mul_le_mul_right _ (cf.trans widen))
  have sub : callers A Y ⊆ exceptional (2*Y) := by
    intro B hb
    obtain ⟨within,rest⟩:=mem_filter.mp hb
    obtain ⟨pos,limit⟩:=mem_Ioc.mp within
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,rest⟩
  have hi:=(Nat.pow_le_pow_left (card_le_card sub) 20).trans (WholeParentSaving.power_saving (by omega))
  calc _ ≤ _ := hi
       _ = _ := by rw [mul_pow];ring

/-- On every translated physical callback row, measured in original row indices. -/
theorem every_row {a d A Y : ℕ} (pd : 0<d) (large : cutoff≤Y) :
    (row a d A Y).card^20 ≤ (2^19*constant*d^19)*Y^19 := by
  have inj : (row a d A Y).card ≤ (callers (a+d*A) (d*Y)).card := by
    apply card_le_card_of_injOn (fun k=>a+d*k) _ (by
      intro i _ j _ same;exact Nat.eq_of_mul_eq_mul_left pd (Nat.add_left_cancel same))
    intro k hk
    obtain ⟨within,flags⟩:=mem_filter.mp hk
    obtain ⟨p,q⟩:=mem_Ioc.mp within
    have left:=Nat.mul_lt_mul_of_pos_left p pd
    have right:=Nat.mul_le_mul_left d q
    rw [Nat.mul_add] at right
    change a+d*k ∈ callers (a+d*A) (d*Y)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,flags⟩
  have room := Nat.le_mul_of_pos_left Y pd
  have h:=(Nat.pow_le_pow_left inj 20).trans (every_interval (large.trans room))
  calc _ ≤ _ := h
       _ = _ := by rw [mul_pow];ring

/-- Splitting at the boundary measured from the left edge makes the error
independent of the translate, even when its first parent is small. -/
theorem translated_step (a H u A n Y : ℕ) (hp : 0<H) (odd : Odd u)
    (depth : 2420≤n) (room : period^n≤Y) :
    let f:=fun K => (row a (H*u) A K).card
    gain^n*f Y ≤ gain^n*f (period^n)+2*H*Y := by
  let M:=period^n
  have Mle : M≤Y := room
  have hpU : 0<u := by obtain ⟨j,eq⟩:=odd;omega
  have positive := Nat.mul_pos hp hpU
  have first:=Nat.le_mul_of_pos_left (A+M+1) positive
  have size : 2^(680*n)≤a+H*u*(A+M+1) := by rw [pow_mul];change M≤_;omega
  have sub : row a (H*u) A Y ⊆ row a (H*u) A M ∪ row a (H*u) (A+M) (Y-M) := by
    intro k hk
    obtain ⟨interval,flags⟩:=mem_filter.mp hk
    obtain ⟨left,right⟩:=mem_Ioc.mp interval
    by_cases early : k≤A+M
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,early⟩,flags⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,flags⟩)
  have count:=Nat.mul_le_mul_left (gain^n) ((card_le_card sub).trans (card_union_le ..))
  rw [Nat.mul_add] at count
  have suffix:=translated_block (a:=a) (A:=A+M) (Y:=Y-M) depth hp odd size
  have width : 2^(680*n)=M := by dsimp [M,period];rw [pow_mul]
  rw [width] at suffix
  have eq : H*(Y-M)+H*M=H*Y := by rw [←Nat.mul_add,Nat.sub_add_cancel Mle]
  have guard:=Nat.le_mul_of_pos_left M hp
  dsimp only
  nlinarith only [count,suffix,eq,guard]

/-- An odd stride has the same uniform constant as a consecutive interval. -/
theorem odd_row {a u A Y : ℕ} (odd : Odd u) (large : cutoff≤Y) :
    (row a u A Y).card^20 ≤ constant*Y^19 := by
  apply power (fun K => (row a u A K).card) _ _ large
  · intro K
    exact (card_filter_le ..).trans (by simp)
  · intro n depth K room
    have h:=translated_step a 1 u A n K (by decide) odd depth room
    simp only [one_mul,Nat.mul_one] at h
    omega

/-- Sampling the odd-stride parent progression at every H-th index shows
that only the dyadic factor H enters the constant, with exponent nineteen. -/
theorem dyadic_row {a H u A Y : ℕ} (hp : 0<H) (odd : Odd u) (large : cutoff≤Y) :
    (row a (H*u) A Y).card^20 ≤ (constant*H^19)*Y^19 := by
  have inject : (row a (H*u) A Y).card ≤ (row a u (H*A) (H*Y)).card := by
    apply card_le_card_of_injOn (fun k=>H*k) _ (by
      intro i _ j _ same;exact Nat.eq_of_mul_eq_mul_left hp same)
    intro k hk
    obtain ⟨within,flags⟩:=mem_filter.mp hk
    obtain ⟨p,q⟩:=mem_Ioc.mp within
    have left:=Nat.mul_lt_mul_of_pos_left p hp
    have right:=Nat.mul_le_mul_left H q
    rw [Nat.mul_add] at right
    change H*k ∈ row a u (H*A) (H*Y)
    have eq : a+(H*u)*k=a+u*(H*k) := by ring
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,right⟩,eq ▸ flags⟩
  have width:=large.trans (Nat.le_mul_of_pos_left Y hp)
  have bound:=(Nat.pow_le_pow_left inject 20).trans (odd_row odd width)
  calc _ ≤ _ := bound
       _ = _ := by rw [mul_pow];ring

theorem uniform_interval {A Y : ℕ} (large : cutoff≤Y) :
    (callers A Y).card^20 ≤ constant*Y^19 := by
  have h:=odd_row (a:=0) (A:=A) (u:=1) (by decide) large
  simpa only [identity] using h

theorem original_rows {A Y : ℕ} (large : cutoff≤Y) :
    (row 91 144 A Y).card^20 ≤ (constant*16^19)*Y^19 ∧
    (row 244 288 A Y).card^20 ≤ (constant*32^19)*Y^19 ∧
    (row 82 288 A Y).card^20 ≤ (constant*32^19)*Y^19 :=
  ⟨dyadic_row (H:=16) (u:=9) (by decide) (by decide) large,
   dyadic_row (H:=32) (u:=9) (by decide) (by decide) large,
   dyadic_row (H:=32) (u:=9) (by decide) (by decide) large⟩

/-- Any same-rank test retaining all previously accepted parents inherits the
translated estimate, including classifiers which add independent clocks. -/
theorem strengthened_row (paid : ℕ→Bool) (preserves : ∀ B, Accepted B=true → paid B=true)
    {a H u A Y : ℕ} (hp : 0<H) (odd : Odd u) (large : cutoff≤Y) :
    ((Ioc A (A+Y)).filter (fun k => Bottom (a+H*u*k) ∧ paid (a+H*u*k) ≠ true)).card^20 ≤
      (constant*H^19)*Y^19 := by
  apply (Nat.pow_le_pow_left (card_le_card ?_) 20).trans (dyadic_row (a:=a) (A:=A) (Y:=Y) hp odd large)
  intro k hk
  obtain ⟨rng,bot,off⟩:=mem_filter.mp hk
  exact mem_filter.mpr ⟨rng,bot,fun old => off (preserves _ old)⟩

/-- Uniform in the ternary refinement depth and address, including depths
larger than the length of the tested index interval. -/
theorem ternary_refinements (r b A Y : ℕ) (large : cutoff≤Y) :
    (row (91+144*b) (144*3^r) A Y).card^20 ≤ (constant*16^19)*Y^19 ∧
    (row (244+288*b) (288*3^r) A Y).card^20 ≤ (constant*32^19)*Y^19 ∧
    (row (82+288*b) (288*3^r) A Y).card^20 ≤ (constant*32^19)*Y^19 := by
  have odd : Odd (9*3^r) := (by decide : Odd (9:ℕ)).mul ((by decide : Odd (3:ℕ)).pow)
  have e1 : 144*3^r=16*(9*3^r) := by ring
  have e2 : 288*3^r=32*(9*3^r) := by ring
  rw [e1,e2]
  exact ⟨dyadic_row (by decide) odd large,dyadic_row (by decide) odd large,
    dyadic_row (by decide) odd large⟩

theorem uniform_zero {a H u A K Y : ℕ} (hp : 0<H) (odd : Odd u)
    (large : max cutoff (K^20*(constant*H^19)) ≤ Y) :
    K*(row a (H*u) A Y).card ≤ Y := by
  have measured:=dyadic_row (a:=a) (A:=A) hp odd ((le_max_left _ _).trans large)
  have scaled:=Nat.mul_le_mul_left (K^20) measured
  have zero:=(le_max_right _ _).trans large
  have price:=Nat.mul_le_mul_right (Y^19) zero
  have cap : (K*(row a (H*u) A Y).card)^20 ≤ Y^20 := by
    calc _ = K^20*(row a (H*u) A Y).card^20 := mul_pow ..
         _ ≤ _ := scaled
         _ = (K^20*(constant*H^19))*Y^19 := by ring
         _ ≤ Y*Y^19 := price
         _ = _ := by ring
  by_contra! bad
  have too:=Nat.pow_lt_pow_left bad (by decide : 20≠0)
  omega

end CollatzConjecture.TranslatedParentSaving
