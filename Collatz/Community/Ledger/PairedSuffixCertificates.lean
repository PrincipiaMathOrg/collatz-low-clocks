import Collatz.Community.Ledger.PairedCollisionPrefixes
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A finite 20-step word match forces a smaller visitor on the actual
signed lift. Both tests use the same height. The two numerical counts
remain explicit finite hypotheses of lower_counts. -/
namespace CollatzConjecture.PairedSuffix
open Function

def oddFactor : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, b => oddFactor k (shortcutStep b) * (if b%2 = 0 then 1 else 3)

/-- On a residue class modulo 2^k, the k-step map is affine in the quotient. -/
theorem affine (k z b : ℕ) :
    shortcutStep^[k] (2^k*z+b) = oddFactor k b * z + shortcutStep^[k] b := by
  induction k generalizing z b with
  | zero => simp [oddFactor]
  | succ k ih =>
    have step : shortcutStep (2^(k+1)*z+b) =
        2^k*((if b%2 = 0 then 1 else 3)*z) + shortcutStep b := by
      rw [pow_succ, mul_right_comm]
      split
      · rename_i h
        rw [shortcutStep_of_mod_two_eq_zero (by omega),
          shortcutStep_of_mod_two_eq_zero h, one_mul]
        omega
      · rw [shortcutStep_of_mod_two_eq_one (by omega),
          shortcutStep_of_mod_two_eq_one (by omega), mul_left_comm (2^k) 3]
        omega
    rw [iterate_succ_apply, step, ih, oddFactor, mul_assoc, iterate_succ_apply]

private theorem oneLap {x z : ℕ} (h : x+41 = 2048*z) :
    shortcutStep^[11] x + 41 = 2187*z := by
  rw [show x = 2^11*(z-1)+2007 by norm_num; omega, affine,
    show oddFactor 11 2007 = 2187 by rfl, show shortcutStep^[11] 2007 = 2146 by rfl]
  omega

/-- Magnitudes of the negative offsets along the eleven-step cycle from −41. -/
def d : ℕ → ℕ
  | 0 => 41
  | 1 => 61
  | 2 => 91
  | 3 => 136
  | 4 => 68
  | 5 => 34
  | 6 => 17
  | 7 => 25
  | 8 => 37
  | 9 => 55
  | _ => 82

/-- Number of odd steps in each initial segment of the cycle. -/
def k : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 4
  | 8 => 5
  | 9 => 6
  | _ => 7

private def phaseQ (i : ℕ) := 40 / 2^i + 1
private def phaseR (i : ℕ) := 2^i * phaseQ i - 41

/-- Check each phase at the least nonnegative representative of −41 modulo 2^i. -/
private theorem phaseData : ∀ j : Fin 11, let i := j.val
    (0 < d i ∧ d i ≤ 136 ∧ k i ≤ i) ∧
    phaseR i < 2^i ∧ phaseR i + 41 = 2^i * phaseQ i ∧
    oddFactor i (phaseR i) = 3^(k i) ∧
    shortcutStep^[i] (phaseR i) + d i = 3^(k i) * phaseQ i := by
  decide

theorem phase_bounds {i : ℕ} (hi : i < 11) : 0 < d i ∧ d i ≤ 136 ∧ k i ≤ i :=
  (phaseData ⟨i, hi⟩).1

theorem phase {l i U x : ℕ} (hi : i < 11) (pos : 0 < U)
    (start : x+41 = 3*2^(11*l+i)*U) :
    shortcutStep^[11*l+i] x + d i = 3^(7*l+k i+1)*U := by
  induction l generalizing U x with
  | zero =>
    rw [mul_zero, zero_add, mul_comm 3, mul_assoc] at start
    rw [mul_zero, zero_add, mul_zero, zero_add]
    have data := phaseData ⟨i, hi⟩
    dsimp only at data
    obtain ⟨_, hlt, hr, ho, ht⟩ := data
    have hq : phaseQ i ≤ 3*U := by
      by_contra! h
      have hm := Nat.mul_le_mul_left (2^i) (show 3*U + 1 ≤ phaseQ i by omega)
      rw [mul_add, mul_one, ← hr, ← start] at hm
      omega
    have hx : x = 2^i*(3*U-phaseQ i)+phaseR i := by
      apply Nat.add_right_cancel (m := 41)
      rw [start, add_assoc, hr, ← mul_add, Nat.sub_add_cancel hq]
    rw [hx, affine, ho, add_assoc, ht, ← mul_add, Nat.sub_add_cancel hq,
      pow_succ, mul_assoc]
  | succ l ih =>
    rw [show 11*(l+1)+i = 11*l+i+11 by omega] at start ⊢
    rw [pow_add] at start
    rw [iterate_add_apply, show 7*(l+1)+k i+1 = 7*l+k i+1+7 by omega, pow_add, mul_assoc]
    apply ih (by positivity)
    calc
      _ = 2187 * (3*2^(11*l+i)*U) := oneLap (by rw [start]; ring)
      _ = _ := by ring

end CollatzConjecture.PairedSuffix


namespace CollatzConjecture.PairedSuffix

private theorem repeat_power {a p m : ℕ} (r z : ℕ) (h : Nat.powMod a p m = 1 % m) :
    a^(r+p*z) ≡ a^r [MOD m] := by
  have hp : a^p ≡ 1 [MOD m] := (Nat.powMod_def a p m).symm.trans h
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (hp.pow z).mul_left (a^r)

theorem repeat_lift {r W : ℕ} (z : ℕ) (div : 81 ∣ W)
    (eq : 2^r * W % (3^17) = 3603366) :
    ∃ q : ℕ, 2^(r+1532454764544*z)*W = 3603366 + 3^17*q := by
  have hp : Nat.powMod 2 1532454764544 (3^13) = 1 % (3^13) := by decide +kernel
  -- Multiplying by the factor 81 of W restores the four missing powers of three.
  have h : 2^(r+1532454764544*z)*W ≡ 2^r*W [MOD 3^17] := by
    obtain ⟨w, rfl⟩ := div
    rw [← mul_assoc, ← mul_assoc]
    exact ((repeat_power r z hp).mul_right' 81).mul_right w
  refine ⟨2^(r+1532454764544*z)*W / 3^17, ?_⟩
  rw [← eq, ← show 2^(r+1532454764544*z)*W % (3^17) = 2^r*W % (3^17) from h]
  exact (Nat.mod_add_div _ _).symm

theorem repeat_t (r z : ℕ) :
    3^(r+1532454764544*z) ≡ 3^r [MOD 2^20] := by
  exact repeat_power r z (by decide +kernel)

theorem repeat_m (r z : ℕ) :
    3^(r+(7*139314069504)*z) ≡ 3^r [MOD 2^20] := by
  exact repeat_power r z (by decide +kernel)

theorem permute_count (N : ℕ) (s : Finset ℕ) (sub : s ⊆ Finset.range 1532454764544) :
    ∃ t : Finset ℕ, t ⊆ Finset.range 1532454764544 ∧ t.card = s.card ∧
      ∀ r ∈ t, (N+r)%1532454764544 ∈ s := by
  let P := 1532454764544
  let f := fun k : ℕ => (k + P - N % P) % P
  have pos : 0 < P := by decide
  have inv (k : ℕ) (hk : k ∈ s) : (N + f k) % P = k := by
    have le : N % P ≤ k + P := (Nat.mod_lt N pos).le.trans (Nat.le_add_left _ _)
    unfold f
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod N P, Nat.add_sub_of_le le,
      Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp (sub hk))]
  refine ⟨s.image f, ?_, Finset.card_image_of_injOn ?_, ?_⟩
  · intro r hr
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ pos)
  · intro i hi j hj h
    exact (inv i hi).symm.trans ((congrArg (fun x => (N+x)%P) h).trans (inv j hj))
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    exact (inv k hk).symm ▸ hk

end CollatzConjecture.PairedSuffix



namespace CollatzConjecture.PairedSuffix
open Function

/-- To keep the intercept on naturals choose representatives above the
offset. Clearing both denominators gives an exact unsigned test. -/
def sample (d a : ℕ) := 2^20+a-d

def Matches (d a b u v : ℕ) : Prop :=
  a < 2^20 ∧ b < 2^20 ∧ u ≤ 20 ∧ v ≤ 20 ∧
  oddFactor 20 (sample d a) = 3^u ∧ oddFactor 20 (sample 1 b) = 3^v ∧
  3^u*a ≡ 3^v*b [MOD 2^20] ∧
  2^20*shortcutStep^[20] (sample d a) + 3^v*(2^20+b) =
    2^20*shortcutStep^[20] (sample 1 b) + 3^u*(2^20+a)

private theorem intercept {d a u A : ℕ} (sd : d ≤ 136) (sa : a < 2^20)
    (large : 2^20 ≤ A) (res : A ≡ a [MOD 2^20])
    (fac : oddFactor 20 (sample d a) = 3^u) :
    2^20 * shortcutStep^[20] (A-d) + 3^u*(2^20+a) =
      3^u*A + 2^20*shortcutStep^[20] (sample d a) := by
  have he : A%2^20=a := Eq.trans res (Nat.mod_eq_of_lt sa)
  let z := A/2^20-1
  have rep : A=2^20*z+(2^20+a) := by unfold z; omega
  have value : A-d=2^20*z+sample d a := by unfold sample; omega
  rw [value,affine,fac,rep]
  ring

theorem matched {d a b u v A B : ℕ} (sd : d ≤ 136) (test : Matches d a b u v)
    (la : 2^20 ≤ A) (lb : 2^20 ≤ B) (res : A ≡ a [MOD 2^20])
    (lead : 3^u*A = 3^v*B) :
    shortcutStep^[20] (A-d) = shortcutStep^[20] (B-1) := by
  obtain ⟨sa,sb,_,_,fa,fb,mod,bal⟩ := test
  have co : Nat.Coprime (2^20) (3^v) := Nat.Coprime.pow_right v (by decide)
  have rb : B ≡ b [MOD 2^20] := by
    apply Nat.ModEq.cancel_left_of_coprime co
    rw [← lead]
    exact (res.mul_left _).trans mod
  have e := intercept sd sa la res fa
  have f := intercept (by decide : 1 ≤ 136) sb lb rb fb
  rw [lead] at e
  omega

private theorem powers {e u v U : ℕ} (le : v≤e) :
    3^u * (3^e * U) = 3^v*(3^(e+u-v)*U) := by
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,show u+e=v+(e+u-v) by omega]

private theorem large_power {e U : ℕ} (big : 20 ≤ e) (pos : 0 < U) :
    2^20 ≤ 3^e*U :=
  (show (2:ℕ)^20 ≤ 3^20 by decide).trans
    ((Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) big).trans (Nat.le_mul_of_pos_right _ pos))

/-- Each test success gives the actual meeting at the end of the chosen
20-step suffix. The smaller start is an all-odd predecessor. -/
theorem visitor {d a b u v x e U scale : ℕ} (sd : d ≤ 136)
    (test : Matches d a b u v) (pos : 0<U) (big : 40≤e)
    (start : x+d=3^e*(3^scale*U)) (res : 3^e*(3^scale*U) ≡ a [MOD 2^20]) :
    shortcutStep^[20] x =
      shortcutStep^[20+(e+u-v+scale)] (2^(e+u-v+scale)*U-1) := by
  have sm : v≤20 := test.2.2.2.1
  have pos' : 0<3^scale*U := by positivity
  have he := matched sd test (large_power (by omega : 20≤e) pos')
    (large_power (by omega : 20≤e+u-v) pos') res (powers (by omega : v≤e))
  have h := shortcutIterate_two_pow_mul_sub_one_add_one (e+u-v+scale) pos
  rw [pow_add (3:ℕ) (e+u-v),mul_assoc] at h
  rw [← start,Nat.add_sub_cancel,← h,Nat.add_sub_cancel] at he
  rw [iterate_add_apply]
  exact he

end CollatzConjecture.PairedSuffix

namespace CollatzConjecture.PairedSuffix
open Function

/-- A bounded certificate. Only the first arm requires more odd steps
on the matching word. -/
def Accept (D e U : ℕ) (strict : Bool) : Prop :=
  let a := Nat.powMod 3 e (2^20)*U % (2^20)
  ∃ b < 2^20, ∃ u ≤ 20, ∃ v ≤ 20, Matches D a b u v ∧ (strict = true → u < v)

private theorem accept_lift {D e E U : ℕ} {strict : Bool}
    (ok : Accept D e U strict) (pow : 3^E ≡ 3^e [MOD 2^20]) :
    ∃ a b u v, Matches D a b u v ∧ (strict = true → u < v) ∧
      3^E*U ≡ a [MOD 2^20] := by
  obtain ⟨b,_,u,_,v,_,p,lt⟩ := ok
  refine ⟨_,b,u,v,p,lt,?_⟩
  rw [Nat.powMod_def]
  have h := pow.mul_right U
  unfold Nat.ModEq at *
  rw [Nat.mod_mod,Nat.mod_mul_mod]
  exact h

/-- A hit on the -1 signed arm. -/
theorem left_hit {e H n q x : ℕ} (ok : Accept 1 e (81*n) true)
    (pow : 3^H ≡ 3^e [MOD 2^20]) (big : 16384 ≤ H) (pn : 0<n)
    (norm : 2^H*n = 44486+3^13*q)
    (st : shortcutStep^[19] x + 1 = 3603366+3^17*q) :
    ∃ y j : ℕ, 0 < y ∧ y < 394983+14155776*q ∧
      shortcutStep^[20+(H+19)] x = shortcutStep^[j] y := by
  obtain ⟨a,b,u,v,hit,lt,eq⟩ := accept_lift ok pow
  have bound := hit.2.2.2.1
  have small := lt rfl
  have start : shortcutStep^[19] x + 1 = 2^H*(81*n) := by
    rw [st,mul_left_comm,norm]
    ring
  have first : shortcutStep^[H] (shortcutStep^[19] x)+1 = 3^H*(3^4*n) := by
    rw [show shortcutStep^[19] x = 2^H*(81*n)-1 by omega]
    exact shortcutIterate_two_pow_mul_sub_one_add_one H (by positivity : 0 < 81*n)
  have meet := visitor (by decide : 1≤136) hit pn (by omega : 40≤H) first eq
  let i := H+u-v+4
  have low := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by dsimp [i]; omega : 1 ≤ i)) pn
  have high := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by dsimp [i]; omega : i≤H+3))
  rw [pow_add (2:ℕ) H 3,mul_right_comm (2^H),norm] at high
  refine ⟨2^i*n-1,20+i,by omega,by omega,?_⟩
  rw [iterate_add_apply,iterate_add_apply]
  exact meet

/-- A hit at any of the eleven signed phases of the -41 arm. -/
theorem right_hit {e H n q x l i : ℕ} (hi : i<11)
    (ok : Accept (d i) e (81*n) false)
    (pow : 3^(7*l+k i+1) ≡ 3^e [MOD 2^20]) (big : 16384 ≤ H) (pn : 0<n)
    (align : H=11*l+i) (norm : 2^H*n = 44486+3^13*q)
    (st : shortcutStep^[11] x + 41 = 3*(3603366+3^17*q)) :
    ∃ y j : ℕ, 0 < y ∧ y < 394983+14155776*q ∧
      shortcutStep^[20+(H+11)] x = shortcutStep^[j] y := by
  obtain ⟨a,b,u,v,hit,_,eq⟩ := accept_lift ok pow
  have ub := hit.2.2.1
  have vb := hit.2.2.2.1
  obtain ⟨_,sd,ks⟩ := phase_bounds hi
  have st' : shortcutStep^[11] x + 41 = 3*2^(11*l+i)*(81*n) := by
    rw [st,← align, mul_assoc, mul_left_comm (2^H),norm]
    ring
  have first := phase hi (by positivity : 0<81*n) st'
  rw [← align] at first
  have meet := visitor (scale:=0) (x:=shortcutStep^[H] (shortcutStep^[11] x)) sd hit (by positivity : 0<81*n)
    (by omega : 40≤7*l+k i+1) (by simpa only [pow_zero, one_mul] using first)
    (by simpa only [pow_zero, one_mul] using eq)
  let j := 7*l+k i+1+u-v
  have low := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by dsimp [j]; omega : 1 ≤ j)) (by omega : 1≤81*n)
  have high := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by dsimp [j]; omega : j+4≤H))
  rw [pow_add,mul_right_comm,norm] at high
  refine ⟨2^j*(81*n)-1,20+j,by omega,?_,?_⟩
  · rw [mul_left_comm]
    omega
  · rw [iterate_add_apply,iterate_add_apply]
    exact meet

end CollatzConjecture.PairedSuffix


namespace CollatzConjecture.PairedSuffix
open Finset PairedInitialClocks PairedCollisionPrefixes OneFamilyComponentMinimum

def combine (both : Bool) (L R : Prop) : Prop :=
  if both then L ∧ R else L ∨ R

/-- A finite arithmetic condition on a single index of the joint period.
The same odd part, phase and height must serve both tests. -/
def Certified (both : Bool) (r : ℕ) : Prop :=
  ∃ v ≤ 21, ∃ n < 2*3^13, ∃ l ≤ r+21, ∃ i < 11,
    0<n ∧ n%2=1 ∧ r+v=11*l+i ∧
    let W := 2^v*(81*n)
    3^17 ≤ W ∧ W < 2*3^17 ∧ (Nat.powMod 2 r (3^17)*W)%(3^17)=3603366 ∧
    combine both (Accept 1 (r+v) (81*n) true)
      (Accept (d i) (7*l+k i+1) (81*n) false)

/-- The two lower counts are purely finite certificate obligations. -/
def Count (both : Bool) (C : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ range 1532454764544 ∧ s.card = C ∧ ∀ r ∈ s, Certified both r

def Exclusion (both : Bool) (h : ℕ) : Prop :=
  ∃ W q, 3^17 ≤ W ∧ W < 2*3^17 ∧ 2^h*W=3603366+3^17*q ∧
    Tested q ∧ combine both (¬ ComponentMin (t q)) (¬ ComponentMin (m q))

theorem sound {h : ℕ} {both : Bool} (large : 16384 ≤ h)
    (hit : Certified both (h%1532454764544)) : Exclusion both h := by
  let r := h%1532454764544
  let z := h/1532454764544
  have rep : h=r+1532454764544*z := (Nat.mod_add_div h _).symm
  obtain ⟨v,_,n,_,l,_,i,hi,pn,_,phase0,lo,up,mod,tests⟩ := hit
  let W := 2^v*(81*n)
  have base : 2^r*W%(3^17)=3603366 := by
    rw [Nat.powMod_def,Nat.mod_mul_mod] at mod
    exact mod
  have div : 81 ∣ W := dvd_mul_of_dvd_right (dvd_mul_right _ n) _
  obtain ⟨q,eq⟩ := repeat_lift z div base
  rw [← rep] at eq
  have tst := tested large lo up eq
  refine ⟨W,q,lo,up,eq,tst,?_⟩
  have norm : 2^(h+v)*n = 44486+3^13*q := by
    unfold W at eq
    rw [← mul_assoc, ← pow_add, mul_left_comm] at eq
    omega
  have hh : 16384≤h+v := by omega
  let L := l+139314069504*z
  have align : h+v=11*L+i := by
    change r+v=11*l+i at phase0
    unfold L
    omega
  have left : Accept 1 (r+v) (81*n) true → ¬ ComponentMin (t q) := by
    intro a least
    have pt : 3^(h+v) ≡ 3^(r+v) [MOD 2^20] := by
      rw [rep, Nat.add_right_comm]
      exact repeat_t _ _
    obtain ⟨y,j,py,lt,meet⟩ := left_hit a pt hh pn norm (start_t q)
    exact (least _ py ⟨_,j,meet⟩).not_gt lt
  have right : Accept (d i) (7*l+k i+1) (81*n) false → ¬ ComponentMin (m q) := by
    intro a least
    have pm : 3^(7*L+k i+1) ≡ 3^(7*l+k i+1) [MOD 2^20] := by
      rw [show 7*L+k i+1=7*l+k i+1+7*139314069504*z by unfold L; omega]
      exact repeat_m _ _
    obtain ⟨y,j,py,lt,meet⟩ := right_hit hi a pm hh pn align norm (start_m q)
    exact (least _ py ⟨_,j,meet⟩).not_gt (lt.trans tst.order)
  cases both
  · exact Or.imp left right tests
  · exact And.imp left right tests

/-- Transfer an explicit count on one period to every block. -/
theorem block_of_count {both : Bool} {C : ℕ} (count : Count both C) (N : ℕ)
    (large : 16384 ≤ N) :
    ∃ s : Finset ℕ, s ⊆ range 1532454764544 ∧ s.card=C ∧
      ∀ r ∈ s, Exclusion both (N+r) := by
  obtain ⟨s,sub,card,ok⟩ := count
  obtain ⟨t,ts,tc,tr⟩ := permute_count N s sub
  exact ⟨t,ts,tc.trans card,fun r hr => sound (by omega : 16384≤N+r) (ok _ (tr r hr))⟩

/-- The two numerical hypotheses are not discharged in this file. -/
theorem lower_counts (union : Count false 926797152513)
    (joint : Count true 103685526820) (N : ℕ) (large : 16384 ≤ N) :
    (∃ s : Finset ℕ, s ⊆ range 1532454764544 ∧ s.card=926797152513 ∧
      ∀ r ∈ s, Exclusion false (N+r)) ∧
    (∃ s : Finset ℕ, s ⊆ range 1532454764544 ∧ s.card=103685526820 ∧
      ∀ r ∈ s, Exclusion true (N+r)) :=
  ⟨block_of_count union N large, block_of_count joint N large⟩

#print axioms matched
#print axioms phase
#print axioms visitor
#print axioms left_hit
#print axioms right_hit
#print axioms sound
#print axioms lower_counts

end CollatzConjecture.PairedSuffix
