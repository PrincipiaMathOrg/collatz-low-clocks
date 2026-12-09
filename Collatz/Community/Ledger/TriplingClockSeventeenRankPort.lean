import Mathlib
import Collatz.Community.Ledger.TriplingWholeClockSeventeen
import Collatz.Community.Ledger.TriplingClockThirteenJointRank

/-!
# Clock-seventeen agreement at amended parent prices

The generic comparison checks both clock-seventeen phases through depth 45.
It replays the public depth-zero, middle, deep and phase-three words against
four charged congruence classes, using the comparison interval at the same parent.
The specialization supplies that interval from the published clock-thirteen
joint rank. For the broader six-ray weight the generic theorem isolates the
old-light price cap and the same-parent interval as explicit hypotheses.
-/

namespace CollatzConjecture.TriplingClockSeventeenMixedBudget
open TriplingAffineRoute TriplingDescentWords
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

def multiplier (n : ℕ) : ℕ :=
  max (if n%2097152=0 then 10 else if n%147456=96787 then 4 else 1)
    (max (if n%18432=13726 then 2 else 1) (if n%73728=32158 then 8 else 1))

def Cap (W V : ℕ→ℕ) : Prop :=
  ∀ n, extendedTriplingWeight n=n → V n ≤ max (W n) (multiplier n*n)

structure Parent (W V : ℕ→ℕ) (P : ℕ→Prop) (B : ℕ) : Prop where
  floor : B≤V B
  cap : Cap W V
  below : TriplingAgreementBelowWith V P B
  interval : ∀ n, 0<n → 38*n<V B → (P n↔P 1)

private def mark (m r f : ℕ) (x : Form) := if avoids x m r then 1 else f
private def price (x : Form) : ℕ :=
  max (max (mark 2097152 0 10 x) (mark 147456 96787 4 x))
    (max (mark 18432 13726 2 x) (mark 73728 32158 8 x))

private theorem mark_ge (m r f : ℕ) (x : Form) (k : ℕ) (hf : 1≤f) :
    (if value x k%m=r then f else 1) ≤ mark m r f x := by
  cases h : avoids x m r with
  | false => simp only [mark,h,Bool.false_eq_true,ite_false]; split <;> omega
  | true => simp [mark,h,avoids_sound h k]

private theorem price_ge (x : Form) (k : ℕ) : multiplier (value x k)≤price x := by
  have H := mark_ge 2097152 0 10 x k (by decide)
  have L := mark_ge 147456 96787 4 x k (by decide)
  have A := mark_ge 18432 13726 2 x k (by decide)
  have B := mark_ge 73728 32158 8 x k (by decide)
  unfold multiplier price
  apply max_le_max _ (max_le_max A B)
  split
  · rename_i h; rw [ite_eq_left h] at H; exact H.trans (le_max_left _ _)
  · exact L.trans (le_max_right _ _)

private def small (a s F fee : ℕ) (x : Form) := decide (fee*x.1<F*a ∧ fee*x.2≤F*s)
private def allow (a s F : ℕ) (x : Form) := light x && small a s F (price x) x

def check (F den a s : ℕ) (w : List ℕ) : Bool :=
  match follow (allow a s F) (a,s) w with
  | none => false
  | some x => decide (0<x.1) && small a s F den x

theorem check_sound {P : ℕ→Prop} (hp : ∀ n, P n↔P (shortcutStep n)) {W V : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {B a s F den : ℕ} {w : List ℕ}
    (par : Parent W V P B) (pass : check F den a s w=true) (k : ℕ)
    (budget : F*(a+s*k)≤V B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k)↔P y) := by
  have bound {f : ℕ} {x : Form} (h : small a s F f x=true) : f*value x k<F*(a+s*k) := by
    obtain ⟨base,slope⟩ := of_decide_eq_true h
    dsimp [value]; nlinarith only [base,Nat.mul_le_mul_right k slope]
  unfold check at pass
  cases e : follow (allow a s F) (a,s) w with
  | none => simp [e] at pass
  | some x =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at pass
    refine ⟨value x k,by dsimp [value]; have := pass.1; omega,bound pass.2,?_⟩
    apply walk_label hp _ w (a,s) x e
    intro c hc hm h
    obtain ⟨lit,size⟩ := Bool.and_eq_true_iff.mp h
    have raw := light_sound hw lit k
    have he := le_antisymm ((hw.1 _).trans raw) (extendedTriplingWeight_ge _)
    have m : 1≤ multiplier (value c k) := by unfold multiplier; split_ifs <;> decide
    have smaller := bound size
    have fit := (Nat.mul_le_mul_right (value c k) (price_ge c k)).trans_lt smaller
    have low := raw.trans_lt ((show value c k≤ multiplier (value c k)*value c k by
      simpa using Nat.mul_le_mul_right (value c k) m).trans_lt fit)
    exact par.below _ hc hm ((par.cap _ he).trans_lt ((max_lt low fit).trans_le budget))

def treeCheck (F : ℕ) (a s _ : ℕ) (w : List ℕ) := check F 38 a s w

theorem fromTree {P : ℕ→Prop} (hp : ∀ n, P n↔P (shortcutStep n)) {W V : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {B F a s : ℕ} (par : Parent W V P B)
    (tree : Tree) (valid : accepts (treeCheck F) 0 tree a s=true) (j : ℕ)
    (budget : F*(a+s*j)≤V B) : P (a+s*j)↔P 1 := by
  obtain ⟨a',s',k,w,repr,pass⟩ := covers_tree tree a s j valid
  rw [repr] at budget ⊢
  obtain ⟨z,pos,fee,lab⟩ := check_sound hp hw par pass k budget
  exact lab.trans (par.interval z pos (fee.trans_le budget))

end CollatzConjecture.TriplingClockSeventeenMixedBudget

namespace CollatzConjecture.TriplingClockSeventeenMixedPhysical
open Function TriplingDescentWords TriplingClockSeventeenMixedBudget

namespace Zero
open private seed tree from Collatz.Community.Ledger.TriplingClockSeventeenDepthZero
private def good (i : Fin 2) : Prop :=
  0<seed i ∧ seed i<2359296 ∧ seed i%9=1 ∧
  (3^(i.val+2)*seed i)%262144=131073 ∧ Nat.gcd 262144 (3^(i.val+2))=1 ∧
  accepts (treeCheck 1) 0 (tree i) (seed i) 2359296=true
private instance (i : Fin 2) : Decidable (good i) := by unfold good; infer_instance
private theorem allRows : ∀ i : Fin 2, good i := by decide +kernel

theorem agreement {P : ℕ→Prop} {W V : ℕ→ℕ} (hp : ∀ n, P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {D u v : ℕ} (phase : D=2 ∨ D=3)
    (admitted : u%9=1) (oddv : Odd v) (physical : 3^D*u=1+2^17*v)
    (par : Parent W V P u) : P u↔P (9*u-1) := by
  let i : Fin 2 := ⟨D-2,by omega⟩
  have hD : i.val+2=D := by dsimp [i]; omega
  obtain ⟨positive,small,r9,r2,gcd,valid⟩ := allRows i
  rw [hD] at r2 gcd
  have hp2 : 3^D*u ≡ 3^D*seed i [MOD 262144] := by
    change (3^D*u)%262144=(3^D*seed i)%262144
    rw [physical,r2]
    obtain ⟨w,hw'⟩ := oddv
    change (1+131072*v)%262144=131073
    omega
  have hu2 := Nat.ModEq.cancel_left_div_gcd (by decide : 0<262144) hp2
  rw [gcd,Nat.div_one] at hu2
  have hu9 : u ≡ seed i [MOD 9] := admitted.trans r9.symm
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 262144)).mp ⟨hu9,hu2⟩
  change u%2359296=seed i%2359296 at hm
  rw [Nat.mod_eq_of_lt small] at hm
  have raw : seed i+2359296*(u/2359296)=u := by rw [←hm,Nat.mod_add_div]
  have lo := fromTree hp hw par (tree i) valid (u/2359296)
    (by rw [one_mul,raw]; exact par.floor)
  rw [raw] at lo
  have low : P u↔P 1 := lo
  have cap : 38*3^D≤131072 := by rcases phase with rfl|rfl <;> decide
  have h1 : 131072*(38*v)<38*(3^D*u) := by
    rw [physical]
    change 131072*(38*v)<38*(1+131072*v)
    omega
  have h2 := Nat.mul_le_mul_right u cap
  rw [Nat.mul_assoc] at h2
  have smallV : 38*v<u := Nat.lt_of_mul_lt_mul_left (h1.trans_le h2)
  have upper := par.interval v oddv.pos (smallV.trans_le par.floor)
  have hu : 0<u := by rw [←raw]; omega
  have moved : P (9*u-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) hu (by decide : 2≤17)
      (by simpa using phase) physical)
  exact low.trans (upper.symm.trans moved.symm)

end Zero

open private middleCofactor middleDepth15Tree middleDepth16Tree middleDepth17Tree
  middleDepth18Tree middleDepth19Tree from Collatz.Community.Ledger.TriplingClock17MiddleFivePhaseTwo
open private deepTransferTree from Collatz.Community.Ledger.TriplingWholeClockSeventeen

private def seed (i : Fin 5) : ℕ := match i.val with
  | 0 => 2134763 | 1 => 1061113 | 2 => 2101331 | 3 => 787825 | _ => 2272379
private def tree (i : Fin 5) : Tree := match i.val with
  | 0 => middleDepth15Tree | 1 => middleDepth16Tree | 2 => middleDepth17Tree
  | 3 => middleDepth18Tree | _ => middleDepth19Tree
private def good (i : Fin 5) : Prop :=
  let d:=i.val+15
  let m:=2^(i.val+10)
  0<seed i ∧ seed i<2359296 ∧ (3^(d+2)*seed i)%262144=131073 ∧ (2^d*seed i)%9=1 ∧
  Nat.Coprime 262144 (3^(d+2)) ∧ Nat.Coprime 9 (2^d) ∧
  accepts (treeCheck 32) 0 (tree i) (m*seed i-1) (m*2359296)=true
private instance (i : Fin 5) : Decidable (good i) := by unfold good; infer_instance
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem middlePass : ∀ i : Fin 5, good i := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem deepPass : accepts (treeCheck 32) 0 deepTransferTree 229375 294912=true := by decide +kernel

private theorem donor {P : ℕ→Prop} {W V : ℕ→ℕ} (hp : ∀ n, P n↔P (shortcutStep n))
    {d h u v : ℕ} (par : Parent W V P (2^d*u)) (dep : d=h+5) (room : 38<2^d)
    (hv : Odd v) (phys : 3^(d+2)*u=1+2^17*v) (hit : P (2^h*u-1)↔P 1) :
    P (2^d*u)↔P (9*(2^d*u)-1) := by
  have hu : 0<u := by by_contra! hu; rw [show u=0 by omega,mul_zero] at phys; omega
  have low := par.interval u hu ((Nat.mul_lt_mul_of_pos_right room hu).trans_le par.floor)
  have hs : 3^(h+7)*u=1+2^17*v := by rwa [show h+7=d+2 by omega]
  have hi := (TriplingOriginalBudgetIntervalRoute.donor_label hp hu hv hs).symm.trans hit
  have lab (i z : ℕ) : P z↔P (shortcutStep^[i] z) := by
    induction i generalizing z with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply']; exact (ih z).trans (hp _)
  have left := lab d (2^d*u)
  rw [shortcutFork_halvings] at left
  exact left.trans (low.trans (hi.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2≤17) (Or.inl rfl) phys).symm))

theorem phaseTwo {P : ℕ→Prop} {W V : ℕ→ℕ} (hp : ∀ n, P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {d u v : ℕ} (hd : 15≤d)
    (adm : (2^d*u)%9=1) (hv : Odd v) (phys : 3^(d+2)*u=1+2^17*v)
    (par : Parent W V P (2^d*u)) : P (2^d*u)↔P (9*(2^d*u)-1) := by
  have hu : 0<u := by by_contra! h; simp [show u=0 by omega] at adm
  let h:=d-5
  have dep : d=h+5 := by dsimp [h]; omega
  let n:=2^h*u-1
  have pos : 0<2^h*u := Nat.mul_pos (by positivity) hu
  have eq : 2^d*u=32*(n+1) := by
    dsimp [n]
    rw [Nat.sub_add_cancel pos,dep,pow_add]; norm_num; ring
  apply donor hp par dep (lt_of_lt_of_le (by decide : 38<2^15) (Nat.pow_le_pow_right (by decide) hd)) hv phys
  have budget : 32*n≤V (2^d*u) := (show 32*n≤2^d*u by omega).trans par.floor
  by_cases mid : d≤19
  · let i : Fin 5 := ⟨d-15,by omega⟩
    have ed : i.val+15=d := by change d-15+15=d; omega
    have ei : i.val+10=h := by omega
    obtain ⟨positive,small,bin,ter,inv2,inv9,valid⟩ := middlePass i
    rw [ed] at bin ter inv2 inv9
    rw [ei] at valid
    have coords := middleCofactor hv phys adm bin ter inv2 inv9 small
    have bpos := Nat.mul_pos (show 0<2^h by positivity) positive
    have lin := congrArg (fun z : ℕ => 2^h*z) coords
    simp only [Nat.mul_add,←Nat.mul_assoc] at lin
    have repr : n=2^h*seed i-1+(2^h*2359296)*(u/2359296) := by dsimp [n]; omega
    rw [repr] at budget
    change P n↔P 1; rw [repr]
    exact fromTree hp hw par (tree i) valid (u/2359296) budget
  · have hd20 : 20≤d := by omega
    have n9 : n%9=1 := by rw [eq] at adm; omega
    have div : 32768∣n+1 := by
      dsimp [n]; rw [Nat.sub_add_cancel pos]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 15≤h by omega)) u
    obtain ⟨j,hj⟩ := div
    have repr : n=229375+294912*(j/9) := by clear * - hj n9; omega
    rw [repr] at budget
    change P n↔P 1; rw [repr]
    exact fromTree hp hw par deepTransferTree deepPass (j/9) budget

#print axioms Zero.agreement
#print axioms phaseTwo
end CollatzConjecture.TriplingClockSeventeenMixedPhysical

namespace CollatzConjecture.TriplingClockSeventeenPhaseThreePort
open TriplingClockSeventeenMixedBudget TriplingClockSeventeenPhaseThree
open private firstWord secondWord signedTwo stripHalvings from Collatz.Community.Ledger.TriplingClockSeventeenPhaseThree

private theorem exceptionOne : check 16 38 133923135 306110016 firstWord=true := by decide +kernel
private theorem exceptionMinus : check 16 38 172186815 306110016 secondWord=true := by decide +kernel

private theorem exception {W V : ℕ→ℕ} {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B n a : ℕ} {w : List ℕ} (par : Parent W V P B)
    (ok : check 16 38 a 306110016 w=true) (ha : a<306110016)
    (hb : n ≡ a [MOD 64]) (ht : n ≡ a [MOD 4782969]) (fund : 16*n≤V B) : P n ↔ P 1 := by
  have m := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 4782969)).mp ⟨hb,ht⟩
  change n%306110016=a%306110016 at m
  rw [Nat.mod_eq_of_lt ha] at m
  have coord : a+306110016*(n/306110016)=n := by rw [←m,Nat.mod_add_div]
  have pay : 16*(a+306110016*(n/306110016))≤V B := by rwa [coord]
  obtain ⟨y,pos,fee,labels⟩ := check_sound hp hw par ok (n/306110016) pay
  rw [←coord]
  exact labels.trans (par.interval y pos (fee.trans_le pay))

private theorem feeAtMostTen (n : ℕ) : multiplier n≤10 := by
  unfold multiplier
  split_ifs <;> decide

set_option maxHeartbeats 1500000 in
/-- All phase d+3 clock-17 rows at depths 10 through 45, funded at B. -/
theorem phaseThreeAt {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W V : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {b B d u v : ℕ}
    (par : Parent W V P B) (hd : 10≤d) (hi : d≤45) (base : b=2^d*u) (adm : b%9=1)
    (hv : Odd v) (physical : 3^(d+3)*u=1+2^17*v) (fund : b≤V B) : P b ↔ P (9*b-1) := by
  have hu : 0<u := by by_contra! z; rw [show u=0 by omega,mul_zero] at physical; omega
  let h := d-4
  let n := 2^h*u-1
  have split : d = h+4 := by dsimp [h]; omega
  have pos : 0<2^h*u := Nat.mul_pos (by positivity) hu
  have base16 : b=16*(n+1) := by
    dsimp only [n]
    rw [Nat.sub_add_cancel pos, base, split, pow_add]
    norm_num
    ring
  let e := d-6
  let c := 2^e*u
  have ce : 0<c := Nat.mul_pos (by positivity) hu
  have hc : 2^h*u=4*c := by
    dsimp only [c]
    rw [show h=2+e by dsimp [h,e];omega,pow_add]
    ring
  have nc : n=4*c-1 := by dsimp only [n]; rw [hc]
  have parent : b=64*c := by clear * - base16 nc ce; omega
  have c9 : c%9=1 := by clear * - parent adm; omega
  have h16 : 16 ∣ c := (Nat.pow_dvd_pow 2 (show 4≤e by dsimp [e];omega)).trans (dvd_mul_right _ _)
  have c16 : c%16=0 := Nat.mod_eq_zero_of_dvd h16
  have mod64 : n%64=63 := by clear * - c16 nc ce; omega
  have budget : 16*n≤V B := by apply le_trans _ fund; omega
  have paid : P n ↔ P 1 := by
    by_cases one : c%4782969=1
    · apply exception hp hw par exceptionOne (by decide) (by exact mod64) _ budget
      change n%4782969=3
      clear * - nc ce one
      omega
    by_cases minus : c%4782969=4782952
    · apply exception hp hw par exceptionMinus (by decide) (by exact mod64) _ budget
      change n%4782969=4782900
      clear * - nc ce minus
      omega
    have c40 : c%1099511627776≠0 := by
      intro zero
      have all : 1099511627776 ∣ c := Nat.dvd_of_mod_eq_zero zero
      have part : 2^e*2 ∣ 2^e*u := by
        rw [←pow_succ]
        exact (Nat.pow_dvd_pow 2 (show e+1≤40 by dsimp [e]; clear * - hi hd; omega)).trans all
      have even : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (by positivity) part
      obtain ⟨v',he⟩ := even
      have ab : Even (3^(d+3)*u) := even_iff_two_dvd.mpr (dvd_mul_of_dvd_right ⟨v',he⟩ _)
      rw [physical] at ab
      rcases ab with ⟨w,hw'⟩
      change 1+131072*v=w+w at hw'
      clear * - hw'; omega
    have light : extendedTriplingWeight c=c := by
      have a : c%8192≠2031 := by clear * - c16; omega
      have b₁ : c%16≠1 := by clear * - c16; omega
      have c₁ : c%1099511627776≠1099511627759 := by clear * - c16; omega
      have c₂ : c%1099511627776≠1099511627768 := by clear * - c16; omega
      have c₃ : c%1099511627776≠1099511627775 := by clear * - c16; omega
      simp [extendedTriplingWeight,a,b₁,one,minus,c₁,c₂,c₃,c40]
    have h4 : c%4≠1 := by clear * - c16; omega
    have h18 : c%262144≠194543 := by clear * - c16; omega
    have cost := hw.2.2 c light (.inl h4) h18
    have revised : V c≤10*c := (par.cap c light).trans (max_le
      (cost.trans (by omega)) (Nat.mul_le_mul_right c (feeAtMostTen c)))
    have prior := par.below c ce c9 (revised.trans_lt ((by clear * - ce parent; omega : 10*c<b).trans_le fund))
    have cpaid := par.interval c ce ((by clear * - ce parent; omega : 38*c<b).trans_le fund)
    rw [nc]
    exact (signedTwo P hp c ce).trans (prior.symm.trans cpaid)
  have shape : 3^(h+7)*u=1+2^17*v := by rwa [show h+7=d+3 by omega]
  have upper := (TriplingOriginalBudgetIntervalRoute.donor_label hp hu hv shape).symm.trans paid
  have lower : P u ↔ P 1 := by
    apply par.interval u hu
    apply lt_of_lt_of_le _ fund
    rw [base]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 38<2^10)
      (Nat.pow_le_pow_right (by decide) hd)) hu
  rw [base]
  exact (stripHalvings hp d u).trans (lower.trans (upper.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2≤17) (Or.inr rfl) physical).symm))


#print axioms phaseThreeAt
end CollatzConjecture.TriplingClockSeventeenPhaseThreePort

namespace CollatzConjecture.TriplingClockSeventeenExternalInterval
open Function

private structure Row where
  d : ℕ
  D : ℕ
  s : ℕ
  y : ℕ
  step : ℕ
  left : ℕ
  right : ℕ
private def row (i : Fin 10) : Row := match i.val with
  | 0 => ⟨1,3,121363,6075,13122,18,1⟩
  | 1 => ⟨1,4,215217,10774,13122,17,0⟩
  | 2 => ⟨2,4,215217,19153,23328,13,0⟩
  | 3 => ⟨2,5,71739,5387,19683,18,0⟩
  | 4 => ⟨3,5,71739,14365,52488,15,0⟩
  | 5 => ⟨3,6,23913,4789,52488,15,0⟩
  | 6 => ⟨4,6,23913,5675,62208,10,0⟩
  | 7 => ⟨4,7,7971,2242,73728,5,0⟩
  | 8 => ⟨5,7,7971,4484,147456,4,0⟩
  | _ => ⟨5,8,2657,1993,196608,2,0⟩

private def checked (i : Fin 10) : Prop :=
  let r := row i
  r.d=i.val/2+1 ∧ r.D=r.d+2+i.val%2 ∧ 0<r.y ∧ r.s<262144 ∧
  (3^r.D*r.s)%262144=131073 ∧ Nat.gcd 262144 (3^r.D)=1 ∧
  2^r.left*(262144/2^r.left)=262144 ∧ 2^r.right*(r.step/2^r.right)=r.step ∧
  shortcutStep^[r.left] r.s=shortcutStep^[r.right] r.y ∧
  shortcutSlope r.left r.s*(262144/2^r.left)=shortcutSlope r.right r.y*(r.step/2^r.right) ∧
  38*r.y<2^r.d*r.s ∧ 38*r.step≤2^r.d*262144
private instance (i : Fin 10) : Decidable (checked i) := by unfold checked; infer_instance
private theorem bank : ∀ i : Fin 10, checked i := by decide +kernel
private theorem along {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (n k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply]; exact (hp n).trans (ih _)
private theorem through {x s k n : ℕ} (a : 2^n*(s/2^n)=s) : shortcutStep^[n] (x+s*k)=shortcutStep^[n] x+(shortcutSlope n x*(s/2^n))*k := by
  calc
    _ = shortcutStep^[n] (x+2^n*((s/2^n)*k)) := by rw [←Nat.mul_assoc,a]
    _ = _ := by rw [shortcutIterate_add_pow];ring
private theorem lower {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {d D u v N : ℕ} (lo : 1≤d) (hi : d≤5) (phase : D=d+2 ∨ D=d+3) (odd : Odd v) (physical : 3^D*u=1+2^17*v) (budget : 2^d*u≤N) (fund : ∀ n,0<n → 38*n<N → (P n ↔ P 1)) : P u ↔ P 1 := by
  let i : Fin 10 := ⟨2*(d-1)+(D-(d+2)),by omega⟩
  let r := row i
  obtain ⟨dep,ph,positive,small,rs,gcd,left,right,head,slope,ay,as⟩ := bank i
  change r.d=(2*(d-1)+(D-(d+2)))/2+1 at dep
  change r.D=r.d+2+(2*(d-1)+(D-(d+2)))%2 at ph
  have depth : r.d=d := by omega
  have exponent : r.D=D := by omega
  have uRes : (3^D*u)%262144=131073 := by
    obtain ⟨k,e⟩ := odd
    rw [physical,e,show 1+2^17*(2*k+1)=131073+262144*k by ring,Nat.add_mul_mod_self_left]
  change (3^r.D*r.s)%262144=131073 at rs
  change Nat.gcd 262144 (3^r.D)=1 at gcd
  rw [exponent] at rs gcd
  have e : 3^D*u ≡ 3^D*r.s [MOD 262144] := uRes.trans rs.symm
  have eq := Nat.ModEq.cancel_left_div_gcd (by decide : 0<262144) e
  rw [gcd,Nat.div_one] at eq
  change u%262144=r.s%262144 at eq
  rw [Nat.mod_eq_of_lt small] at eq
  let k := u/262144
  have coord : r.s+262144*k=u := by rw [←eq]; exact Nat.mod_add_div _ _
  have join : shortcutStep^[r.left] u=shortcutStep^[r.right] (r.y+r.step*k) := by
    rw [←coord,through left,through right,head,slope]
  have lab := along hp u r.left
  rw [join] at lab
  have eqP := lab.trans (along hp _ r.right).symm
  apply eqP.trans (fund _ (positive.trans_le (Nat.le_add_right ..)) ?_)
  apply lt_of_lt_of_le _ budget
  rw [←coord]
  simp only [Nat.mul_add,←Nat.mul_assoc]
  change 38*r.y+38*r.step*k<2^d*r.s+2^d*262144*k
  rw [←depth]
  exact Nat.add_lt_add_of_lt_of_le ay (Nat.mul_le_mul_right k as)

private theorem strip {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (u d : ℕ) : P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)
theorem belowThreshold {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {d D u v N : ℕ} (lo : 1≤d) (phase : D=d+2 ∨ D=d+3) (odd : Odd v) (physical : 3^D*u=1+2^17*v) (cap : 38*3^D≤2^(d+17)) (budget : 2^d*u≤N) (fund : ∀ n,0<n → 38*n<N → (P n ↔ P 1)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hu : 0<u := by by_contra! bad;rw [show u=0 by omega,mul_zero] at physical;omega
  have low : P u ↔ P 1 := by
    by_cases shallow : d≤5
    · exact lower hp lo shallow phase odd physical budget fund
    · apply fund u hu
      have big : 38<2^d := (show 38<2^6 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.mul_lt_mul_of_pos_right big hu).trans_le budget
  have cp : 38*(3^D*u) ≤ 2^17*(2^d*u) := calc
    _ = (38*3^D)*u := by ring
    _ ≤ (2^(d+17))*u := Nat.mul_le_mul_right u cap
    _ = _ := by rw [pow_add];ring
  have strict : 2^17*(38*v)<38*(3^D*u) := by rw [physical];ring_nf;omega
  have vf := Nat.lt_of_mul_lt_mul_left (strict.trans_le cp)
  have up := triplingUpperHalving_upperLabel hp hu (by decide : 2≤17) phase physical
  exact (strip hp u d).trans (low.trans ((fund _ odd.pos (vf.trans_le budget)).symm.trans up.symm))
end CollatzConjecture.TriplingClockSeventeenExternalInterval

namespace CollatzConjecture.TriplingClockSeventeenRankPort
open TriplingClockSeventeenMixedBudget

/-- Both clock-17 phases through depth 45 at the same ambient price. -/
theorem wholeAt {P : ℕ→Prop} {W V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {d D u v : ℕ} (hd : d≤45)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (odd : Odd v)
    (physical : 3^D*u=1+2^17*v) (par : Parent W V P (2^d*u)) :
    P (2^d*u)↔P (9*(2^d*u)-1) := by
  by_cases zero : d=0
  · subst d
    simp only [pow_zero,one_mul,Nat.zero_add] at adm phase par ⊢
    exact TriplingClockSeventeenMixedPhysical.Zero.agreement hp hw phase adm odd physical par
  have cheap (cap : 38*3^D≤2^(d+17)) :=
    TriplingClockSeventeenExternalInterval.belowThreshold hp (by omega : 1≤d) phase odd physical
      cap par.floor par.interval
  rcases phase with p|p
  · subst D
    by_cases low : d≤14
    · have cost : ∀ i : Fin 15, 38*3^(i.val+2)≤2^(i.val+17) := by decide +kernel
      exact cheap (cost ⟨d,by omega⟩)
    exact TriplingClockSeventeenMixedPhysical.phaseTwo hp hw (by omega) adm odd physical par
  · subst D
    by_cases low : d≤9
    · have cost : ∀ i : Fin 10, 38*3^(i.val+3)≤2^(i.val+17) := by decide +kernel
      exact cheap (cost ⟨d,by omega⟩)
    exact TriplingClockSeventeenPhaseThreePort.phaseThreeAt hp hw par (by omega) hd rfl adm odd physical par.floor

/-- The published clock-13 joint rank supplies the parent cap and its own interval. -/
theorem wholeJoint {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {d D u v : ℕ} (hd : d≤45)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (odd : Odd v)
    (physical : 3^D*u=1+2^17*v)
    (below : TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P (2^d*u)) :
    P (2^d*u)↔P (9*(2^d*u)-1) := by
  apply wholeAt hp hw hd phase adm odd physical
    (V:=TriplingClockThirteenJointRank.rank W)
  refine ⟨TriplingClockThirteenJointRank.floor hw _, ?_, below,
    fun _ pos fee => TriplingClockThirteenJointRank.initial_interval hp hw below pos fee⟩
  intro n _
  unfold TriplingClockThirteenJointRank.rank
  exact max_le_max_left (W n) (Nat.mul_le_mul_right n
    (le_max_left (TriplingClockThirteenJointRank.multiplier n) _))

#print axioms wholeAt
#print axioms wholeJoint
end CollatzConjecture.TriplingClockSeventeenRankPort
