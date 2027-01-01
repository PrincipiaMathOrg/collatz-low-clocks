import Collatz.Community.Ledger.TriplingLatePure
import Collatz.Community.Ledger.Row314Ray14MersenneEdge

/-! Simultaneous ordinary payments on the sparse requests and the even Shield.
The delay statement uses independent physical clocks. -/
namespace CollatzConjecture.TriplingShieldPair
open Function TriplingJointExit TriplingMersenneIndexPrecision TriplingReturnWindows
open Row314Ray14MersenneEdge
open private adjacent from Collatz.Community.Ledger.TriplingReturnWindows
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

/-- Both exits occur at exactly the same physical clock. -/
theorem exits {q s : ℕ} (m : Matches q s) :
    let h := 766+54*s
    shortcutStep^[h+52] (ray q) = shortcutStep^[2] (crest 1 h) ∧
    shortcutStep^[h+52] (9*ray q-1) = shortcutStep^[2] (crest 1 (h+1)) := by
  let k := 765+54*s
  have a : 65536*2^k=6561*contact q+70247 := by
    unfold Matches at m
    rw [m,show 770+54*s=5+k by dsimp [k]; omega,pow_add 2 5 k]
    ring
  obtain ⟨l,r⟩ := AdjacentReverseWords.heads a
  obtain ⟨c,d⟩ := contacts q
  have first : shortcutStep^[51] (ray q) = 2^k-1 := by
    rw [show 51=16+35 by decide,iterate_add_apply,c,l]
  have second : shortcutStep^[49] (9*ray q-1) = 2^(k+2)-1 := by
    rw [show 49=10+39 by decide,iterate_add_apply,d,←iterate_add_apply,
      show 10+4=14 by decide,r,pow_add 2 k 2,mul_comm (2^k)]; rfl
  have md : (3^k)%4=3 := by
    rw [show k=2*(382+27*s)+1 by dsimp [k]; omega,pow_succ,pow_mul,
      Nat.mul_mod,Nat.pow_mod (3^2)]
    norm_num
  dsimp only
  rw [show 766+54*s=k+1 by dsimp [k]; omega]
  change shortcutStep^[k+1+52] (ray q) = shortcutStep^[2] (crest 1 (k+1)) ∧
    shortcutStep^[k+1+52] (9*ray q-1) = shortcutStep^[2] (crest 1 (k+2))
  constructor
  · rw [show k+1+52=2+(k+51) by omega,iterate_add_apply,iterate_add_apply _ k,first,
        show 2^k-1=2^k*1-1 by rw [mul_one],ForwardFreeHalving.iterate_pow_two _ _ (by decide),
        mul_one,ForwardFreeHalving.two_meet _ md]
    unfold crest
    rw [mul_one,pow_succ,mul_comm (3^k)]
  · rw [show k+1+52=2+((k+2)+49) by omega,iterate_add_apply,iterate_add_apply _ (k+2),second,
        show 2^(k+2)-1=2^(k+2)*1-1 by rw [mul_one],ForwardFreeHalving.iterate_pow_two _ _ (by decide)]
    rfl

private theorem short_impossible {x n i j : ℕ} (large : 24+3*(max i j+1) ≤ n)
    (small : x < 4096*2^n) (meet : shortcutStep^[i] (crest 1 n) = shortcutStep^[j] x) :
    False := by
  let h := n-24
  have nh : n=h+24 := by dsimp [h]; omega
  have eq : crest 1 n=crest (3^24) h := by unfold crest; rw [nh,mul_one,pow_add 3 h 24]
  rw [eq] at meet
  have cash : (x+1)/2 < 2^h*3^24 := by
    rw [nh,pow_add 2 h 24] at small
    have : 0 < 2^h := by positivity
    omega
  have bad := TriplingLatePure.cheap_delay (by positivity) cash meet
  let r := max i j
  have lb : 3*(r+1) ≤ h := by dsimp [r]; omega
  have a := Nat.pow_le_pow_left (show (2:ℕ)^3 ≤ 3^2 by decide) (r+1)
  rw [←pow_mul,←pow_mul] at a
  have up : 3^r*2^(h+1) ≤ 3^h := by
    have w : 3*(r+1)+(h-3*(r+1))=h := by omega
    calc
      _ = 3^r*(2^(3*(r+1))*2^(h-3*(r+1)))*2 := by rw [←pow_add,w,pow_succ 2 h,mul_assoc]
      _ ≤ 3^r*(3^(2*(r+1))*3^(h-3*(r+1)))*3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul a
          (Nat.pow_le_pow_left (by decide) _))) (by decide)
      _ = 3^h := by rw [←pow_add,←pow_add,←pow_succ]; congr 1; omega
  exact (Nat.not_lt.mpr up) bad

private theorem far {c H L x y n i j : ℕ} (big : 3*L+200 ≤ H) (hn : H ≤ n) (hc : c ≤ H+52)
    (small : x < 4096*2^H)
    (ey : shortcutStep^[c] y=shortcutStep^[2] (crest 1 n))
    (long : j ≤ c+L) (skew : i+H<j+2)
    (e : shortcutStep^[i] x=shortcutStep^[j] y) : False := by
  let v := c-j
  have hj : v+j=(v+j-c)+c := by dsimp [v]; omega
  have a := congrArg (shortcutStep^[v]) e
  rw [←iterate_add_apply,←iterate_add_apply,hj,iterate_add_apply _ _ c,ey,
    ←iterate_add_apply] at a
  exact short_impossible (by dsimp [v]; omega)
    (small.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn))) a.symm


/-- A shifted exit into two crests. No bound on clock difference. -/
theorem clock_bound {x y H n c L : ℕ}
    (big : 3*L+200 ≤ H) (div : 2^(L+2) ∣ crest 1 H)
    (lt : H < n) (hc : c ≤ H+52)
    (xs : x < 4096*2^H) (ys : y < 4096*2^H)
    (a : shortcutStep^[c] x=shortcutStep^[2] (crest 1 H))
    (b : shortcutStep^[c] y=shortcutStep^[2] (crest 1 n)) :
    ∀ i j : ℕ, i ≤ c+L → j ≤ c+L →
      shortcutStep^[i] x ≠ shortcutStep^[j] y := by
  intro i j hi hj e
  by_cases le : i+H < j+2
  · exact far big lt.le hc xs b hj le e
  by_cases ge : j+H < i+2
  · exact far big le_rfl hc ys a hi ge e.symm
  let v := c-min i j
  have ic : v+i=(v+i-c)+c := by dsimp [v]; omega
  have jc : v+j=(v+j-c)+c := by dsimp [v]; omega
  have g := congrArg (shortcutStep^[v]) e
  rw [←iterate_add_apply,←iterate_add_apply,ic,jc,iterate_add_apply _ _ c,
      iterate_add_apply _ (v+j-c) c,a,b,←iterate_add_apply,←iterate_add_apply] at g
  have left : crest 1 H+1=1*3^H := by
    unfold crest; have : 0 < 3^H := by positivity
    omega
  have right : crest 1 n+1=3^(n-H)*3^H := by
    rw [←pow_add,Nat.sub_add_cancel lt.le]
    unfold crest; have : 0 < 3^n := by positivity
    omega
  have sy := (TriplingMersennePostSynchronization.synchronize left right (by decide)
    ((by decide : Odd (3:ℕ)).pow)
    (Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega)) g).1
  have slow := TriplingLatePure.delay (show L+2 ≤ H by omega) div n lt _ _ g
  dsimp [v] at sy slow
  omega

theorem independent {q s L : ℕ} (m : Matches q s)
    (big : 3*L+200 ≤ 766+54*s) (div : 2^(L+2) ∣ crest 1 (766+54*s)) :
    ∀ i j : ℕ, i ≤ 766+54*s+52+L → j ≤ 766+54*s+52+L →
      shortcutStep^[i] (ray q) ≠ shortcutStep^[j] (9*ray q-1) := by
  let H := 766+54*s
  obtain ⟨a,b⟩ := exits m
  have xs : 9*ray q-1 < 4096*2^H := by
    have e : 2^(770+54*s)=16*2^H := by
      rw [show 770+54*s=4+H by dsimp [H]; omega,pow_add 2 4 H]; rfl
    unfold Matches contact at m
    rw [e] at m
    unfold ray
    omega
  exact clock_bound big div (by omega) le_rfl (lt_of_le_of_lt (by omega) xs) xs a b

theorem sparse_bound {j L : ℕ}
    (big : 3*L+200 ≤ 250+4374*j) (div : 2^(L+2) ∣ crest 1 (250+4374*j))
    (eq : 3*TriplingJointSparse.buyer j 1+34=32*(2^(TriplingMersenneArithmetic.exponent j)*1)) :
    let B := TriplingJointSparse.buyer j 1
    ∀ i r : ℕ, i ≤ 250+4374*j+10+L → r ≤ 250+4374*j+10+L →
      shortcutStep^[i] B ≠ shortcutStep^[r] (9*B-1) := by
  let u := 245+4374*j
  let h := 250+4374*j
  let B := TriplingJointSparse.buyer j 1
  have shape : 3*B+34=8192*(2^u*1) := by
    rw [show TriplingMersenneArithmetic.exponent j = u+8 by
      unfold TriplingMersenneArithmetic.exponent; dsimp [u]; omega,pow_add 2 u 8] at eq
    dsimp [B]; omega
  have small : 9*B-1 < 4096*2^h := by
    rw [show h=u+5 by dsimp [h,u]; omega,pow_add 2 u 5]
    omega
  obtain ⟨up,lo⟩ := TriplingJointSparse.exits (by decide : 0<1) shape
  rw [show u+5=h by dsimp [u,h]; omega,show u+13=h+8 by dsimp [u,h]; omega] at up lo
  have a : shortcutStep^[h+10] (9*B-1) = shortcutStep^[2] (crest 1 h) := by
    rw [show h+10=2+(h+8) by omega,iterate_add_apply,lo]
    rfl
  have b : shortcutStep^[h+10] B = shortcutStep^[2] (crest 1 (h+3)) := by
    rw [show h+10=2+(h+8) by omega,iterate_add_apply,up]
    unfold crest
    rw [mul_one,mul_one,show 3^(h+3)=27*3^h by rw [pow_add 3 h 3]; ring]
  have f := clock_bound big div (show h<h+3 by omega) (show h+10≤h+52 by omega)
    small (show B<4096*2^h by omega) a b
  exact fun i r hi hr e => f r i hr hi e.symm

private theorem offset (K : ℕ) :
    ∃ w : ℕ, 3^(516+54*(1722062702521+2541865828329*w)) ≡ 1 [MOD 2^(K+3)] := by
  let A : ℕ := 27*2541865828329
  let x : ℕ := 258+27*1722062702521
  have co : (2^K).Coprime A := (show Nat.Coprime 2 A by decide).pow_left K
  let r := Nat.chineseRemainder co 0 x
  let u := r.val+2^K*A*x
  have h : u ≡ r.val [MOD 2^K*A] := Nat.add_mul_mod_self_left _ _ _
  obtain ⟨l,t⟩ := (Nat.modEq_and_modEq_iff_modEq_mul co).mpr h
  have lg : x ≤ u := by
    have := Nat.le_mul_of_pos_left x (show 0 < 2^K*A by dsimp [A]; positivity)
    dsimp [u]
    omega
  obtain ⟨w,eq⟩ := (Nat.modEq_iff_exists_eq_add lg).mp (t.trans r.property.2).symm
  refine ⟨w,?_⟩
  have er : 516+54*(1722062702521+2541865828329*w)=2*u := by
    rw [eq]; dsimp [x,A]; ring
  rw [er,pow_mul,show (3:ℕ)^2=9 by decide]
  simpa only [pow_zero] using (nine_powers K u 0).mpr (l.trans r.property.1)

private theorem matching (j w : ℕ) (md : j ≡ 0 [MOD 2541865828329]) :
    ∃ q s, Matches q s ∧ 766+54*s =
      (250+4374*j)+(516+54*(1722062702521+2541865828329*w)) := by
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp md
  obtain ⟨q,h⟩ := every (w+81*u)
  exact ⟨q,_,h,by omega⟩


private theorem merge {j d t q s : ℕ} (m : Matches q s)
    (hs : 766+54*s=250+4374*j+d)
    (left : Hit t (centerPower j) (3^d))
    (right : Hit t (centerPower j) (3^(d+1))) :
    shortcutStep^[t+(766+54*s+52)] (ray q) =
    shortcutStep^[t+(766+54*s+52)] (9*ray q-1) := by
  have a : centerPower j*3^d=3^(766+54*s) := by rw [hs,pow_add 3 (250+4374*j) d]; rfl
  have b : centerPower j*3^(d+1)=3*3^(766+54*s) := by
    rw [pow_succ 3 d,←mul_assoc,a,mul_comm]
  unfold Hit at left right
  rw [a] at left
  rw [b] at right
  have pair := adjacent ((by decide : Odd (3:ℕ)).pow) left right
  obtain ⟨lo,hi⟩ := exits m
  rw [iterate_add_apply _ t,iterate_add_apply _ t,lo,hi,
      ←iterate_add_apply,←iterate_add_apply,add_comm t 2]
  unfold crest
  rw [mul_one,mul_one,pow_succ 3 (766+54*s),mul_comm (3^(766+54*s))]
  exact pair

def Pair (j d t L : ℕ) : Prop :=
  let h := 250+4374*j
  TriplingJointSparse.Receipt j 1 t ∧
  (∀ i r : ℕ, i ≤ h+10+L → r ≤ h+10+L →
    shortcutStep^[i] (TriplingJointSparse.buyer j 1) ≠
      shortcutStep^[r] (9*TriplingJointSparse.buyer j 1-1)) ∧
  (∀ k, h < k → ∀ i r : ℕ,
    shortcutStep^[i] (crest 1 h) = shortcutStep^[r] (crest 1 k) → L < max i r) ∧
  ∃ q s : ℕ, Matches q s ∧ 766+54*s=h+d ∧
    (∀ R : ℕ → Prop, Row314CarrySixShield.Shield R (ray q)) ∧
    height q % 2=0 ∧ ray q=82+288*height q ∧
    (∀ i j : ℕ, i ≤ h+d+52+L → j ≤ h+d+52+L →
      shortcutStep^[i] (ray q) ≠ shortcutStep^[j] (9*ray q-1)) ∧
    shortcutStep^[t+(h+d+52)] (ray q) = shortcutStep^[t+(h+d+52)] (9*ray q-1)

/-- Any delay, a whole progression of indices, the same extra clock on
the two physical families. No helper comparisons at any rank. -/
theorem simultaneous (L : ℕ) :
    ∃ b D d t : ℕ, 0 < D ∧ L < t ∧ ∀ z : ℕ, Pair (b+D*z) d t L := by
  let K := L+2
  obtain ⟨w,hw⟩ := offset K
  let d := 516+54*(1722062702521+2541865828329*w)
  obtain ⟨a,ha,_⟩ := full_image K 1 (by decide)
  have cp : (2^K).Coprime 2541865828329 := (show Nat.Coprime 2 2541865828329 by decide).pow_left K
  let r := Nat.chineseRemainder cp a.val 0
  let ms := [1,3^d,3^(d+1)]
  have pos : ∀ x ∈ ms, 0<x := by
    intro x hx
    simp only [ms,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> positivity
  obtain ⟨b,D,t,p,f⟩ := indices ms pos r.val (2^K*2541865828329) (3*L+200) (by positivity)
  have aux (z : ℕ) : L < t ∧ Pair (b+D*z) d t L := by
    let j := b+D*z
    let h := 250+4374*j
    obtain ⟨large,md,hit⟩ := f z
    obtain ⟨mj,mq⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cp).mpr md
    obtain ⟨q,s,m,hs⟩ := matching j w (mq.trans r.property.2)
    change 766+54*s=h+d at hs
    have md1 : 3^h ≡ 1 [MOD 2^(K+3)] :=
      ((precision K j a.val).mpr (mj.trans r.property.1)).trans ha
    have md2 : 3^(766+54*s) ≡ 1 [MOD 2^(K+3)] := by
      rw [hs,pow_add 3 h d]
      simpa only [mul_one] using md1.mul hw
    have dv {k : ℕ} (e : 3^k ≡ 1 [MOD 2^(K+3)]) : 2^K ∣ crest 1 k := by
      unfold crest
      rw [mul_one]
      exact (Nat.modEq_iff_dvd' (show 1 ≤ 3^k from Nat.succ_le_of_lt (by positivity))).mp
        (e.symm.of_dvd (pow_dvd_pow 2 (by omega)))
    have one := hit 1 List.mem_cons_self
    have two := hit (3^d) (List.mem_cons_of_mem _ List.mem_cons_self)
    have three := hit (3^(d+1)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have recpt : TriplingJointSparse.Receipt j 1 t :=
      TriplingJointSparse.receipt (by decide) (by unfold TriplingMersenneArithmetic.exponent; omega) one
    have minH : K ≤ h := by dsimp [h,j,K]; omega
    have slow := TriplingLatePure.delay minH (dv md1)
    have long : shortcutStep^[t] (crest 1 h) = shortcutStep^[t] (crest 1 (h+3)) := by
      unfold Hit at one
      rw [mul_one] at one
      unfold crest
      rw [mul_one,mul_one,show 3^(h+3)=27*3^h by rw [pow_add 3 h 3]; ring]
      exact one
    have len := slow (h+3) (by omega) t t long
    have sb := sparse_bound (j:=j) (L:=L) (by dsimp [j]; omega) (dv md1) recpt.2.1
    have sh := independent (L:=L) m (by dsimp [h,j] at hs; omega) (dv md2)
    have me := merge m hs two three
    rw [hs] at sh me
    exact ⟨by dsimp [K] at len; omega,recpt,sb,
      fun k hk i u e => lt_trans (by dsimp [K]; omega) (slow k hk i u e),
      q,s,m,hs,fun _ => in_shield q,height_even q,ray_height q,sh,me⟩
  exact ⟨b,D,d,t,p,(aux 0).1,fun z => (aux z).2⟩

#print axioms exits
#print axioms clock_bound
#print axioms independent
#print axioms sparse_bound
#print axioms simultaneous
end CollatzConjecture.TriplingShieldPair
