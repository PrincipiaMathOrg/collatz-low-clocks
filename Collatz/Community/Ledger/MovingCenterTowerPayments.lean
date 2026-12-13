import Collatz.Community.Ledger.AdjacentTowerPayments
import Collatz.Ledger.OddMergerObstruction

/-!
# A second positive family at every original parent

Ordinary convergence of the two tower endpoints at a positive center gives
moving dyadic neighborhoods at every grade. Choosing the center five puts
the following named prices in the complementary nonfree crest 5 modulo 8.
Here the upper odd part has the smallest possible dyadic valuation and is
larger than the entire original parent. The numerical tests alone still
ask for these comparisons; the two explicit ordinary clocks pay them.
-/

namespace CollatzConjecture.MovingCenterTowerPayments

open Function
open PhysicalBinaryRank (Tower)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V label_iterate)
open private drop_bound from Collatz.Community.Ledger.AdjacentTowerPayments

/-- The two center clocks may differ. -/
def depth (s l h : ℕ) := 4*s+5*max l h+120

/-- Actual ordinary clock for an arm whose center reaches one at time m. -/
def armClock (s l h m : ℕ) := 4*(s+max l h)+120+m

private theorem coefficient (g : ℕ) :
    2*196609*28*3^g*3^(2*g+60) < 2^g*4^(2*g+60) := by
  induction g with
  | zero => decide +kernel
  | succ g ih =>
    rw [show 2*(g+1)+60=(2*g+60)+2 by omega]
    calc 2*196609*28*3^(g+1)*3^(2*g+60+2)
        = 27*(2*196609*28*3^g*3^(2*g+60)) := by ring
      _ < 32*(2^g*4^(2*g+60)) := by omega
      _ = 2^(g+1)*4^(2*g+60+2) := by ring

private def donor (a r m L q t : ℕ) :=
  1+3^q*(shortcutSlope m (a*r-1)*a*2^(L-m)*t)

private theorem arrival {a r M m L q t : ℕ} (ap : 0<a) (rp : 0<r) (within : m ≤ L)
    (center : shortcutStep^[m] (a*r-1)=1) (form : M=r+2^(L+2*q)*t) :
    shortcutStep^[2*q+m] (a*M-1) = donor a r m L q t := by
  have split : 2^(L+2*q)=2^m*(4^q*2^(L-m)) := by
    have eqn : L+2*q=m+(2*q+(L-m)) := by omega
    rw [eqn,pow_add,pow_add,pow_mul];norm_num
  have den := Nat.mul_pos ap rp
  have start : a*M-1=(a*r-1)+2^m*(4^q*(a*2^(L-m)*t)) := by
    rw [form,Nat.mul_add,split]
    have rearr : a*(2^m*(4^q*2^(L-m))*t)=2^m*(4^q*(a*2^(L-m)*t)) := by ring
    omega
  rw [iterate_add_apply,start,shortcutIterate_add_pow,center,
    show shortcutSlope m (a*r-1)*(4^q*(a*2^(L-m)*t))=
      4^q*(shortcutSlope m (a*r-1)*a*2^(L-m)*t) by ring,
    TriplingOneFamilyMixedLowerArm.cycle_iterate]
  rfl

private theorem cost {s a r w m L q t : ℕ} (amax : a ≤ 27) (hm : m ≤ L) (tp : 0<t)
    (pairs : q=2*(s+L)+60) (form : 3^s*w=r+2^(L+2*q)*t) :
    2*196609*donor a r m L q t < 2^s*w := by
  have sig := shortcutSlope_le_three_pow m (a*r-1)
  have mixed : shortcutSlope m (a*r-1)*2^(L-m) ≤ 3^L := by
    calc
      _ ≤ 3^m*3^(L-m) := Nat.mul_le_mul sig (Nat.pow_le_pow_left (by decide) _)
      _ = 3^L := by rw [←pow_add, Nat.add_sub_of_le hm]
  let X := 3^(q+L)*t
  have xp : 0<X := Nat.mul_pos (by positivity) tp
  have heads : 3^q*(shortcutSlope m (a*r-1)*a*2^(L-m)*t) ≤ 27*X := by
    calc
      _ = (3^q*t)*((shortcutSlope m (a*r-1)*2^(L-m))*a) := by ring
      _ ≤ (3^q*t)*(3^L*27) := Nat.mul_le_mul_left _ (Nat.mul_le_mul mixed amax)
      _ = 27*X := by dsimp [X];ring
  have dd : donor a r m L q t ≤ 28*X := by unfold donor;omega
  have coef : 2*196609*28*3^(s+L)*3^q < 2^(s+L)*4^q := pairs ▸ coefficient (s+L)
  have translate : 2^(L+2*q)*t ≤ 3^s*w := by omega
  have sharp : 3^s*(2*196609*donor a r m L q t) < 3^s*(2^s*w) := by
    calc
      _ ≤ 3^s*(2*196609*(28*X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dd)
      _ = (2*196609*28*3^(s+L)*3^q)*t := by dsimp [X];ring
      _ < (2^(s+L)*4^q)*t := Nat.mul_lt_mul_of_pos_right coef tp
      _ = 2^s*(2^(L+2*q)*t) := by rw [pow_add,pow_add,pow_mul];norm_num;ring
      _ ≤ 2^s*(3^s*w) := Nat.mul_le_mul_left _ translate
      _ = 3^s*(2^s*w) := by ring
  exact Nat.lt_of_mul_lt_mul_left sharp

/-- At a positive center the two ordinary routes end at one, or both original
tariffs can afford their later ladder endpoints. -/
theorem moving_donors {s w r l h : ℕ} (rp : 0<r)
    (lower : shortcutStep^[l] (9*r-1)=1) (upper : shortcutStep^[h] (27*r-1)=1)
    (near : 3^s*w ≡ r [MOD 2^(depth s l h)]) :
    ∃ x y : ℕ, shortcutStep^[armClock s l h l] (3^(s+2)*w-1)=x ∧
      shortcutStep^[armClock s l h h] (3^(s+3)*w-1)=y ∧
      0<x ∧ 0<y ∧ ((x=1 ∧ y=1) ∨ (2*196609*x<2^s*w ∧ 2*196609*y<2^s*w)) := by
  let L:=max l h
  let q:=2*(s+L)+60
  have ll : l ≤ L := Nat.le_max_left _ _
  have hh : h ≤ L := Nat.le_max_right _ _
  have exp : depth s l h=L+2*q := by unfold depth;dsimp [q,L];omega
  have size := drop_bound l (9*r-1)
  rw [lower, mul_one] at size
  have sr : r<2^(depth s l h) := lt_of_lt_of_le (by omega : r<2^l)
    (Nat.pow_le_pow_right (by decide) (by rw [exp];omega))
  change (3^s*w)%(2^(depth s l h))=r%(2^(depth s l h)) at near
  rw [Nat.mod_eq_of_lt sr] at near
  let t := (3^s*w)/2^(depth s l h)
  have form : 3^s*w=r+2^(L+2*q)*t := by
    have split := Nat.mod_add_div (3^s*w) (2^(depth s l h))
    rw [near] at split
    simpa only [← exp] using split.symm
  let x:=donor 9 r l L q t
  let y:=donor 27 r h L q t
  have lo := arrival (a:=9) (by decide) rp ll lower form
  have hi := arrival (a:=27) (by decide) rp hh upper form
  rw [show 9*(3^s*w)=3^(s+2)*w by ring] at lo
  rw [show 27*(3^s*w)=3^(s+3)*w by ring] at hi
  have cl : armClock s l h l=2*q+l := by dsimp [armClock,q,L];omega
  have ch : armClock s l h h=2*q+h := by dsimp [armClock,q,L];omega
  refine ⟨x,y,cl.symm ▸ lo,ch.symm ▸ hi,by dsimp [x,donor];omega,by dsimp [y,donor];omega,?_⟩
  by_cases tp : t=0
  · left;simp [x,y,donor,tp]
  · right
    exact ⟨cost (by decide) ll (Nat.pos_of_ne_zero tp) rfl form, cost (by decide) hh (Nat.pos_of_ne_zero tp) rfl form⟩

variable {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- A common interface for the sparse and Three ranks. -/
theorem moving_paid {s w r l h : ℕ} (rp : 0<r)
    (lower : shortcutStep^[l] (9*r-1)=1) (upper : shortcutStep^[h] (27*r-1)=1)
    (near : 3^s*w ≡ r [MOD 2^(depth s l h)])
    (fund : ∀ n : ℕ, 0<n → 2*196609*n<2^s*w → (P n ↔ P 1)) : Tower P s w := by
  obtain ⟨x,y,hx,hy,xp,yp,budget⟩ := moving_donors rp lower upper near
  have a := label_iterate hp (armClock s l h l) (3^(s+2)*w-1)
  have b := label_iterate hp (armClock s l h h) (3^(s+3)*w-1)
  rw [hx] at a;rw [hy] at b
  rcases budget with ⟨rfl,rfl⟩|⟨fx,fy⟩
  · exact a.trans b.symm
  · exact (a.trans (fund x xp fx)).trans (b.trans (fund y yp fy)).symm

theorem moving_sparse {s w r l h B : ℕ} (rp : 0<r)
    (lower : shortcutStep^[l] (9*r-1)=1) (upper : shortcutStep^[h] (27*r-1)=1)
    (near : 3^s*w ≡ r [MOD 2^(depth s l h)]) (cap : 2*(2^s*w) ≤ B)
    (live : S B) (below : TriplingAgreementBelowWith V P B) : Tower P s w := by
  apply moving_paid hp rp lower upper near
  intro n pos fee
  exact OneFamilyStepBridge.labels_of_sparse_below hp live below pos (by omega)

theorem moving_three {s w r l h B : ℕ} (rp : 0<r)
    (lower : shortcutStep^[l] (9*r-1)=1) (upper : shortcutStep^[h] (27*r-1)=1)
    (near : 3^s*w ≡ r [MOD 2^(depth s l h)]) (cap : 2^s*w ≤ 2*B)
    (bot : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) : Tower P s w := by
  have cost:=ThreeOriginalPrices.rank_bottom B bot
  apply moving_paid hp rp lower upper near
  intro n pos fee
  exact NativeBottom1024.native_interval hp below pos (by omega)


/-- Price spacing for one fixed grade and two center clocks. -/
def stride (s l h : ℕ) := 2^s*(9*2^(depth s l h))

omit hp in
/-- One ternary-unit cofactor progression serves all sufficiently large cutoff windows. -/
theorem progression (s r l h : ℕ) : ∃ a : ℕ, 0<a ∧ a<9*2^(depth s l h) ∧
    ∀ k : ℕ, let w:=a+9*2^(depth s l h)*k
      w%9=1 ∧ 3^s*w ≡ r [MOD 2^(depth s l h)] := by
  let M:=2^(depth s l h)
  let A:=3^s
  have mp : 1<M := Nat.one_lt_pow (by unfold depth;omega) (by decide)
  have cop : A.Coprime M := ((by decide : Nat.Coprime 3 2).pow_left s).pow_right _
  obtain ⟨i,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop mp
  have ci : A*i ≡ 1 [MOD M] := by
    change A*i%M=1%M
    rwa [Nat.mod_eq_of_lt mp]
  have cm : M.Coprime 9 := (by decide : Nat.Coprime 2 9).pow_left _
  let a:=Nat.chineseRemainder cm (i*r) 1
  have unit : a.val%9=1 := a.prop.2
  have bound := Nat.chineseRemainder_lt_mul cm (i*r) 1 (by omega) (by decide)
  change a.val<M*9 at bound
  refine ⟨a.val,by omega,by change a.val<9*M;omega,?_⟩
  intro k
  change (a.val+9*M*k)%9=1 ∧ A*(a.val+9*M*k) ≡ r [MOD M]
  have same : a.val+9*M*k ≡ a.val [MOD M] := by
    rw [show 9*M*k=(9*k)*M by ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  constructor
  · rw [show 9*M*k=(M*k)*9 by ring]
    have mod9 : a.val+(M*k)*9 ≡ a.val [MOD 9] := Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    exact Eq.trans mod9 unit
  · apply ((same.trans a.prop.1).mul_left A).trans
    simpa only [←Nat.mul_assoc,one_mul] using ci.mul_right r

omit hp in
/-- Every cutoff above one stride has a cofactor at distance strictly less
than the stride below it. -/
theorem near_cutoff {s r l h N : ℕ} (wide : stride s l h ≤ N) :
    ∃ w : ℕ, w%9=1 ∧ (3^s*w ≡ r [MOD 2^(depth s l h)]) ∧
      2^s*w ≤ N ∧ N<2^s*w+stride s l h := by
  obtain ⟨a,_,small,family⟩ := progression s r l h
  let d:=stride s l h
  let p:=2^s*a
  have dp : 0<d := by dsimp [d,stride];positivity
  have pd : p<d := Nat.mul_lt_mul_of_pos_left small (by positivity)
  let k:=(N-p)/d
  let w:=a+9*2^(depth s l h)*k
  have price : 2^s*w=p+d*k := by dsimp [w,p,d,stride];ring
  have split : (N-p)%d+d*k=N-p := Nat.mod_add_div _ _
  have rem := Nat.mod_lt (N-p) dp
  change d ≤ N at wide
  exact ⟨w,(family k).1,(family k).2,by rw [price];omega,
    by rw [price];change N<p+d*k+d;omega⟩

/-- The same cofactor records its actual physical bounds and the arithmetic
reasons it lies outside both old raw wallets and the synchronized receipts. -/
structure AtCutoff (s r l h B N w : ℕ) : Prop where
  unit : w%9=1
  phase : 3^s*w ≡ r [MOD 2^(depth s l h)]
  crest : (3^s*w)%8=5
  odd : Odd w
  cap : 2^s*w ≤ N
  close : N<2^s*w+stride s l h
  scale : B ≤ 8*(2^s*w)
  sparseOpen : ¬PhysicalBinaryRank.sparseCovered B (2^s*w)
  threeOpen : ¬PhysicalBinaryRank.threeCovered B (2^s*w)
  other : ∀ q t, ¬AdjacentTowerPayments.Receipt s q w t

omit hp in
private theorem locate {s r l h B N : ℕ} (center : r%8=5)
    (wide : 8*stride s l h+8 ≤ B) (ratio : B ≤ 4*N+3) :
    ∃ w, AtCutoff s r l h B N w := by
  obtain ⟨w,unit,phase,cap,close⟩ :=
    near_cutoff (s:=s) (r:=r) (l:=l) (h:=h) (N:=N) (by omega)
  have e : 3 ≤ depth s l h := by unfold depth;omega
  have div8 : 8 ∣ 2^(depth s l h) := by
    exact (show (2:ℕ)^3 ∣ 2^(depth s l h) from pow_dvd_pow 2 e)
  have m8 := Nat.ModEq.of_dvd div8 phase
  have crest : (3^s*w)%8=5 := Eq.trans m8 center
  have odd : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra hzero
    have ew : w%2=0 := by omega
    have ev : (3^s*w)%2=0 := by rw [Nat.mul_mod,ew];simp
    omega
  have scale : B ≤ 8*(2^s*w) := by omega
  have up : 0<2^s*w := Nat.mul_pos (by positivity) (by omega)
  refine ⟨w,unit,phase,crest,odd,cap,close,scale,?_,?_,?_⟩
  · rintro (low|⟨k,d,v,eq,_,_⟩)
    · omega
    · cases s with
      | zero => simp only [pow_zero,one_mul] at eq;omega
      | succ s => rw [show 2^(s+1)*w=2*(2^s*w) by ring] at eq;omega
  · unfold PhysicalBinaryRank.threeCovered;omega
  · intro q t recv
    have eq:=recv.2.2
    rw [show 3^(s+4)*w=81*(3^s*w) by ring] at eq
    omega

omit hp in
theorem every_sparse {s r l h B : ℕ} (center : r%8=5)
    (lower : shortcutStep^[l] (9*r-1)=1) (upper : shortcutStep^[h] (27*r-1)=1)
    (wide : 8*stride s l h+8 ≤ B) (live : S B) :
    ∃ w, AtCutoff s r l h B (B/2) w ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → Tower P s w := by
  obtain ⟨w,cut⟩ := locate (N:=B/2) center wide (by omega)
  have cap:=cut.cap
  exact ⟨w,cut,fun _ inv below => moving_sparse inv (by omega) lower upper cut.phase (by omega) live below⟩

omit hp in
theorem every_three {s r l h B : ℕ} (center : r%8=5)
    (lower : shortcutStep^[l] (9*r-1)=1) (upper : shortcutStep^[h] (27*r-1)=1)
    (wide : 8*stride s l h+8 ≤ B) (bot : TriplingNineStackedThree.Bottom B) :
    let N:=PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B
    ∃ w, AtCutoff s r l h B N w ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith TriplingNineStackedThree.rank P B → Tower P s w := by
  let N:=PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B
  have sizes : B ≤ 4*N+3 ∧ N ≤ 2*B := by
    dsimp [N,PhysicalBinaryRank.threeCap,PhysicalBinaryRank.threeDen]
    by_cases first : B%144=91
    · simp [first] <;> omega
    · by_cases second : B%288=244 <;> simp [first,second] <;> omega
  obtain ⟨w,cut⟩ := locate (N:=N) center wide sizes.1
  exact ⟨w,cut,fun _ inv below => moving_three inv (by omega) lower upper cut.phase (cut.cap.trans sizes.2) bot below⟩

omit hp in
/-- The upper mass has valuation exactly two, and its odd representative
already exceeds the whole original parent. This applies to every center
of residue five in these windows. -/
theorem least_upper_valuation {s r l h B N w : ℕ} (cut : AtCutoff s r l h B N w) :
    ∃ z, Odd z ∧ 3^(s+4)*w=1+4*z ∧ 20*(2^s*w)≤z ∧ B<z := by
  let m:=3^s*w
  let z:=(81*m-1)/4
  have crest : m%8=5 := cut.crest
  have odd : Odd z := Nat.odd_iff.mpr (by dsimp [z];omega)
  have ex : 3^(s+4)*w=1+4*z := by
    rw [show 3^(s+4)*w=81*m by dsimp [m];ring]
    dsimp [z];omega
  have small : 2^s*w ≤ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) s)
  have wp : 0<w := by obtain ⟨k,eqn⟩:=cut.odd;omega
  have pos : 0<2^s*w := Nat.mul_pos (by positivity) wp
  have scale:=cut.scale
  exact ⟨z,odd,ex,by dsimp [z];omega,by dsimp [z];omega⟩

omit hp in
/-- All scalar restrictions of the sharp odd-part and two-donor tests
leave this comparison uncovered. The moving-center receipt pays it under
the literal Below without requiring smaller binary comparisons. -/
theorem survives_scalar_tests {s r l h B N w : ℕ} (cut : AtCutoff s r l h B N w)
    {pay : ℕ→Prop} (price : ∀ n, pay n → n≤B) :
    ¬S (2*(2^s*w)) ∧ ¬2^(4*s+13) ∣ 3^(s+4)*w-1 ∧
      ¬AdjacentTowerPayments.Funded (fun n => pay n ∨ 8*(n+1)<9*(2^s*w)) s w ∧
      AdjacentTowerPayments.UpperUnpaid pay s w := by
  obtain ⟨z,oz,mass,large,above⟩:=least_upper_valuation cut
  have wp : 0<w := by obtain ⟨k,eqn⟩:=cut.odd;omega
  have up : 0<2^s*w := Nat.mul_pos (by positivity) wp
  have off : ¬S (2*(2^s*w)) := by
    intro old
    have prof:=TriplingSparsePivotWallet.sparse_index old
    change 2*(2^s*w)=10+144*(2*(2^s*w)/144) at prof
    cases s with
    | zero => have un:=cut.unit; simp only [pow_zero,one_mul] at prof;omega
    | succ s => rw [show 2^(s+1)*w=2*(2^s*w) by ring] at prof;omega
  have stiff : ¬2^(4*s+13) ∣ 3^(s+4)*w-1 := by
    intro dvd
    have div8 : (8:ℕ)∣2^(4*s+13) := Nat.pow_dvd_pow 2 (by omega : 3≤4*s+13)
    have v:=Nat.mod_eq_zero_of_dvd (div8.trans dvd)
    have p:=Nat.odd_iff.mp oz
    omega
  refine ⟨off,stiff,?_,?_⟩
  · rintro ⟨q,t,recv,_,_⟩
    exact cut.other q t recv
  · intro _
    have powers : 2^s≤3^s := Nat.pow_le_pow_left (by decide) s
    have pos : 0<3^s := by positivity
    exact ⟨2,z,by decide,oz,mass,by omega,fun paid => above.not_ge (price z paid),
      by norm_num;omega,by omega⟩

omit hp in
theorem five_center : shortcutStep^[12] (9*5-1)=1 ∧ shortcutStep^[20] (27*5-1)=1 := by
  decide +kernel

/-- Grade of the common scale for the two complementary physical families. -/
def fiveGrade (B : ℕ) := (B.log2-228)/5

omit hp in
theorem five_budget {B : ℕ} (large : 460≤B.log2) :
    8*stride (fiveGrade B) 12 20+8≤B ∧
      armClock (fiveGrade B) 12 20 12≤B.log2 ∧ armClock (fiveGrade B) 12 20 20≤B.log2 ∧
      B.log2<5*fiveGrade B+233 := by
  let s:=fiveGrade B
  have exp : 5*s+228≤B.log2 := by dsimp [s,fiveGrade];omega
  have endp : B.log2<5*s+233 := by dsimp [s,fiveGrade];omega
  have bn : B≠0 := by rintro rfl;norm_num at large
  have physical : 2^(5*s+228)≤B := (Nat.le_log2 bn).mp exp
  have shift : 2^(5*s+228)=256*2^(5*s+220) := by
    rw [show 5*s+228=(5*s+220)+8 by omega,pow_add];ring
  have per : stride s 12 20=9*2^(5*s+220) := by
    unfold stride depth
    calc 2^s*(9*2^(4*s+5*max 12 20+120))=9*(2^s*2^(4*s+5*max 12 20+120)) := by ring
      _ = _ := by rw [←pow_add,show s+(4*s+5*max 12 20+120)=5*s+220 by omega]
  have pos : 0<2^(5*s+220) := by positivity
  rw [shift] at physical
  change 8*stride s 12 20+8≤B ∧ armClock s 12 20 12≤B.log2 ∧ armClock s 12 20 20≤B.log2 ∧ _
  rw [per]
  unfold armClock
  omega

open TriplingPhysicalBitHorizonWords (Route odds)

/-- On the second physical progression both clocks finish within the parent
bit horizon. Forward wallet entry, and donor routes to either early target,
still have linear cost. -/
def FiveHorizon (B N w : ℕ) : Prop :=
  AtCutoff (fiveGrade B) 5 12 20 B N w ∧ N<2*(2^(fiveGrade B)*w) ∧
  armClock (fiveGrade B) 12 20 12≤B.log2 ∧ armClock (fiveGrade B) 12 20 20≤B.log2 ∧
  ∀ x, (x=3^(fiveGrade B+2)*w-1 ∨ x=3^(fiveGrade B+3)*w-1) →
    (∀ j, 1024*shortcutStep^[j] x≤B → B.log2+1<20*j) ∧
    (∀ i z W, 40*i≤B.log2+1 → 0<z → 1024*z≤B →
      Route W z (shortcutStep^[i] x) → B.log2+1<40*odds W)

omit hp in
private theorem five_horizon_of {B N w : ℕ} (large : 460≤B.log2) (ratio : B≤4*N+3)
    (cut : AtCutoff (fiveGrade B) 5 12 20 B N w) : FiveHorizon B N w := by
  obtain ⟨wide,lo,hi,high⟩:=five_budget large
  have close:=cut.close
  have wp : 0<w := by obtain ⟨k,eqn⟩:=cut.odd;omega
  refine ⟨cut,by omega,lo,hi,?_⟩
  intro x side
  constructor
  · intro j paid
    have fee:=AdjacentTowerPayments.forward_cost_of_scale wp cut.scale side paid
    omega
  · intro i z W early zp paid route
    have fee:=AdjacentTowerPayments.donor_tradeoff_of_scale wp cut.scale side zp paid route
    omega

omit hp in
theorem five_sparse {B : ℕ} (large : 460≤B.log2) (live : S B) :
    ∃ w, FiveHorizon B (B/2) w ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → Tower P (fiveGrade B) w := by
  obtain ⟨w,cut,paid⟩:=every_sparse (r:=5) (by decide) five_center.1 five_center.2 (five_budget large).1 live
  exact ⟨w,five_horizon_of large (by omega) cut,paid⟩

omit hp in
theorem five_three {B : ℕ} (large : 460≤B.log2) (bot : TriplingNineStackedThree.Bottom B) :
    let N:=PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B
    ∃ w, FiveHorizon B N w ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith TriplingNineStackedThree.rank P B → Tower P (fiveGrade B) w := by
  let N:=PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B
  have ratio : B≤4*N+3 := by
    dsimp [N,PhysicalBinaryRank.threeCap,PhysicalBinaryRank.threeDen]
    by_cases first : B%144=91
    · simp [first] <;> omega
    · by_cases sec : B%288=244 <;> simp [first,sec] <;> omega
  obtain ⟨w,cut,paid⟩:=every_three (r:=5) (by decide) five_center.1 five_center.2 (five_budget large).1 bot
  exact ⟨w,five_horizon_of large ratio cut,paid⟩

#print axioms least_upper_valuation
#print axioms survives_scalar_tests
#print axioms five_sparse
#print axioms five_three
#print axioms every_sparse
#print axioms every_three

#print axioms moving_donors
#print axioms moving_sparse
#print axioms moving_three
end CollatzConjecture.MovingCenterTowerPayments
