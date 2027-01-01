import Collatz.Community.Ledger.Row314DenseFloorLower
import Collatz.Community.Ledger.Row314DenseFloorShrink
import Collatz.Community.Ledger.Row314DenseFloorPayments
import Collatz.Community.Ledger.Row314DenseUpperTransfer
import Collatz.Community.Ledger.ThreeRowDenseMergers

namespace CollatzConjecture.Row314DenseShieldSteer

open Function
open Row314CommonRank (parent Paid)
open ThreeRow224Price (Live)
open private even_steps floor_ball_of_mods solve_mod_coprime from
  Collatz.Community.Ledger.Row314FloorTowerTransfer
open private iterate_bound reset from Collatz.Community.Ledger.Row314DenseFloorLower
open private ordered_merger unit_iterate from
  Collatz.Community.Ledger.ThreeRowDenseMergers

/-- Explicit form of `Row314DenseFloorShrink.dense_lower_pow`: the Floor
Ball 1 receiver parameter is exactly `w0 + H * v`, with `H` odd, and the
lower clock `m` is at least `6`.  The receiver is
`82 + 288 * (127 + 288 * s)` with `s = 95159 + 177147 * (w0 + H * v)`. -/
theorem dense_lower_pow_explicit (g d A b : ℕ) (odd : Odd A) (pos : 0 < b) :
    ∃ r e m w0 H : ℕ, Odd H ∧ 6 ≤ m ∧ ∀ v : ℕ,
      let B := b+2^d*A*(r+2^e*v)
      let c := shortcutStep^[m] B
      0 < c ∧ 2^g*c < B ∧ c%9=1 ∧ c%2304=2098 ∧ c%1024=818 ∧
      c = 82+288*(127+288*(95159+177147*(w0+H*v))) ∧ Live c := by
  let L := d+g+1
  let R : ℕ := 2^(L+48)
  let X := shortcutStep^[d] b
  let H := 3^(shortcutOddCount d b)*A
  let Y : ℕ := 2^L*(19269807793+2^38*550)
  let Z := Y+R-X%R
  have HR : 0 < H*R := by
    have hp : 0 < A := by obtain ⟨w,h⟩ := odd; omega
    dsimp [H,R]; positivity
  have Rpos : 0 < R := by dsimp [R]; positivity
  have Hodd : Odd H := (show Odd ((3:ℕ) ^ shortcutOddCount d b) from
    (by decide : Odd (3:ℕ)).pow).mul odd
  have cop : Nat.Coprime H R := Hodd.coprime_two_right.pow_right _
  obtain ⟨r,_,hr⟩ := solve_mod_coprime Rpos cop (target:=Z)
  have startCongruence : (X+H*r)%R = Y%R := by
    have eq : X+Z = R*(X/R+1)+Y := by
      have hd := Nat.div_add_mod X R
      have hm := Nat.mod_lt X Rpos
      dsimp [Z]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc
      (X+H*r)%R = (X+Z)%R := by rw [Nat.add_mod X (H*r),hr,← Nat.add_mod]
      _ = Y%R := by rw [eq,Nat.add_comm,Nat.add_mul_mod_self_left]
  let x := X+H*(r+R*Y)
  have xlarge : Y ≤ x := by
    calc
      Y ≤ (H*R)*Y := by simpa using Nat.mul_le_mul_right Y HR
      _ ≤ x := by dsimp [x]; rw [Nat.mul_add, Nat.mul_assoc]; omega
  have xmod : Y % R = x % R := by
    rw [show x = (X+H*r)+R*(H*Y) by dsimp [x]; ring,
      Nat.add_mul_mod_self_left,startCongruence]
  obtain ⟨w0,hw0⟩ := (Nat.modEq_iff_dvd' xlarge).mp xmod
  have xeq : x = Y+R*w0 := by omega
  refine ⟨r+R*Y,L+48,(38+L)+d,w0,H,Hodd,by omega,fun v => ?_⟩
  let B := b+2^d*A*((r+R*Y)+R*v)
  let w := w0+H*v
  let y := 19269807793+2^38*(550+1024*w)
  let C := 1005904+3^15*(550+1024*w)
  have first : shortcutStep^[d] B = 2^L*y := by
    have eq : B = b+2^d*(A*((r+R*Y)+R*v)) := by dsimp [B]; ring
    rw [eq,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
    have mid : shortcutStep^[d] b+3^(shortcutOddCount d b)*(A*(r+R*Y+R*v)) = x+R*(H*v) := by
      dsimp [x,X,H]; ring
    rw [mid,xeq,Nat.add_assoc,← Nat.mul_add]
    dsimp [Y,y,w,R]
    rw [pow_add (2:ℕ) L 48]
    norm_num
    ring
  have hc : shortcutStep^[(38+L)+d] B = C := by
    rw [iterate_add_apply,first,iterate_add_apply,even_steps]
    exact (reset w).1
  obtain ⟨_,cp,cle,mod2,mod3⟩ := reset w
  have small : 2^g*C < B := by
    have bd := iterate_bound d B
    rw [first,show 2^L*y = 2^d*(2^(g+1)*y) by
      dsimp [L]; rw [Nat.add_assoc, pow_add (2:ℕ) d (g+1)]; ring] at bd
    have le : 2^(g+1)*y ≤ B := Nat.le_of_mul_le_mul_left bd (by positivity)
    rw [pow_succ', Nat.mul_assoc] at le
    change C ≤ y at cle
    change 0 < C at cp
    have hc_le := Nat.mul_le_mul_left (2^g) cle
    have hc_pos : 0 < 2^g*C := Nat.mul_pos (by positivity) cp
    omega
  obtain ⟨unit,row,_,live⟩ := floor_ball_of_mods C mod2 mod3
  have addr : C = 82+288*(127+288*(95159+177147*(w0+H*v))) := by
    dsimp [C,w]; ring
  change 0 < shortcutStep^[(38+L)+d] B ∧ 2^g*shortcutStep^[(38+L)+d] B < B ∧ _
  rw [hc]
  exact ⟨cp,small,unit,row,mod2,addr,live⟩

private theorem shield_upper_unit {b : ℕ} (h : 0 < b) : ¬3 ∣ (9*b-1) := by omega

private theorem shield_upper_affine (b A d n : ℕ) (hb : 0 < b) :
    shortcutStep^[d] (9*(b+2^d*A*n)-1) =
      3^(shortcutOddCount d (9*b-1)) * (9*A) * n + shortcutStep^[d] (9*b-1) := by
  have eq : 9*(b+2^d*A*n)-1 = (9*b-1) + 2^d*(9*A*n) := by
    rw [show 9*(b+2^d*A*n) = 9*b+2^d*(9*A*n) by ring]
    omega
  rw [eq, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  ring

/-- Explicit form of `Row314DenseUpperTransfer.dense_upper`: the upper
contact is found on the subprogression with offset `u = 2^m * r'` and
dyadic exponent `f = m + e'`, where `m` is the lower clock.  In
particular, when `6 ≤ m`, both `u` and the final step `2^f` are
divisible by `64`, so the upper step cannot disturb a residue class
modulo `64` chosen before it. -/
theorem dense_upper_explicit (m d A b : ℕ) (odd : Odd A) (unit : ¬3 ∣ b) :
    ∃ e' r' j : ℕ, ∀ v : ℕ,
      let B := b + 2^d*A*(2^m*r'+2^(m+e')*v)
      shortcutStep^[m+j] (9*B-1) = shortcutStep^[j] (9*shortcutStep^[m] B-1) := by
  let C := shortcutStep^[m] b
  let i := shortcutOddCount (m+d) (9*b-1)
  let l := shortcutOddCount d (9*C-1)
  let o := shortcutOddCount m b
  let X := shortcutStep^[m+d] (9*b-1)
  let Y := shortcutStep^[d] (9*C-1)
  have bp : 0 < b := by by_contra! h; exact unit (by simp [show b=0 by omega])
  have cu : ¬3 ∣ C := unit_iterate unit m
  have cp : 0 < C := by by_contra! h; exact cu (by simp [show C=0 by omega])
  have xu : ¬3 ∣ X := unit_iterate (shield_upper_unit bp) (m+d)
  have yu : ¬3 ∣ Y := unit_iterate (shield_upper_unit cp) d
  have slopeOdd : Odd (9*A) := (by decide : Odd (9:ℕ)).mul odd
  have hits : ∃ e r t : ℕ, ∀ v,
      let z := 2^e*v+r
      shortcutStep^[t] (3^i*(9*A)*z+X) = shortcutStep^[t] (3^(l+o)*(9*A)*z+Y) := by
    by_cases le : i ≤ l+o
    · exact ordered_merger (9*A) X Y i (l+o) slopeOdd le yu
    · obtain ⟨e,r,t,h⟩ := ordered_merger (9*A) Y X (l+o) i slopeOdd (by omega) xu
      exact ⟨e,r,t,fun v => (h v).symm⟩
  obtain ⟨e,r,t,h⟩ := hits
  refine ⟨e,r,t+d,fun v => ?_⟩
  let z := 2^e*v+r
  let B := b+2^(m+d)*A*z
  have input : b+2^d*A*(2^m*r+2^(m+e)*v) = B := by dsimp [B,z]; simp only [pow_add]; ring
  have lower : shortcutStep^[m] B = C+2^d*(3^o*A)*z := by
    have eq : B = b+2^m*(2^d*A*z) := by dsimp [B]; rw [pow_add]; ring
    rw [eq,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
    dsimp [C,o]; ring
  have left : shortcutStep^[m+d] (9*B-1) = 3^i*(9*A)*z+X :=
    shield_upper_affine b A (m+d) z bp
  have right : shortcutStep^[d] (9*shortcutStep^[m] B-1) = 3^(l+o)*(9*A)*z+Y := by
    rw [lower,shield_upper_affine C (3^o*A) d z cp,pow_add]
    dsimp [l,Y]; ring
  dsimp only
  rw [input,show m+(t+d) = t+(m+d) by omega,
      iterate_add_apply shortcutStep t (m+d),iterate_add_apply shortcutStep t d,left,right]
  exact h v

/-- Steered analogue of `Row314DenseFloorPayments.refine_lower` at gain
`2^g`: the dense Floor Ball 1 receiver can be chosen in the Shield class
`v = 40 + 64 * w'` (Ball 1 parameter `40` modulo `64`).  The steering is
done before the upper step: shifting the lower solve by `2^e * t` shifts
the Ball 1 parameter `w0` by `H * t` with `H` odd, so `t` can be chosen
with `w0 + H * t = 40` modulo `64`; the upper step then moves the lower
parameter only by multiples of `2^m` and `2^(m+e')` with `6 ≤ m`, hence
by multiples of `64`. -/
theorem dense_shield (g h0 d A : ℕ) (odd : Odd A) :
    ∃ r e m j : ℕ, ∀ v : ℕ,
      let h := h0+2^d*A*(r+2^e*v)
      let B := parent h
      let c := shortcutStep^[m] B
      0 < c ∧ 2^g*c < B ∧ c%9=1 ∧ c%2304=2098 ∧ c%1024=818 ∧
      (∃ w' : ℕ, c = 82+288*(127+288*(95159+177147*(40+64*w')))) ∧ Live c ∧
      shortcutStep^[m+j] (9*B-1) = shortcutStep^[j] (9*c-1) ∧
      ∀ W : ℕ → ℕ, W c < W B → Paid W h := by
  let b := parent h0
  let D := 5+d
  let S := 9*A
  have os : Odd S := (by decide : Odd (9:ℕ)).mul odd
  have aff (q : ℕ) : parent (h0+2^d*A*q) = b+2^D*S*q := by
    dsimp [b,D,S,parent]; rw [pow_add]; ring
  obtain ⟨r,e,m,w0,H,Hodd,mge,lo⟩ := dense_lower_pow_explicit g D S b os
    (by dsimp [b,parent]; omega)
  -- Steer the Ball 1 parameter into the class 40 mod 64 before the upper step.
  have cop64 : Nat.Coprime H 64 := by
    have h := Hodd.coprime_two_right.pow_right 6
    norm_num at h ⊢
    exact h
  obtain ⟨t,_,ht⟩ := solve_mod_coprime (a:=H) (m:=64) (target:=40+63*w0)
    (by decide) cop64
  have steer : (w0+H*t)%64 = 40 := by omega
  obtain ⟨k0,hk0⟩ : ∃ k0 : ℕ, w0+H*t = 40+64*k0 :=
    ⟨(w0+H*t)/64, by omega⟩
  let base := b+2^D*S*(r+2^e*t)
  have unit : ¬3 ∣ base := by
    have eq : base = parent (h0+2^d*A*(r+2^e*t)) := (aff (r+2^e*t)).symm
    rw [eq]; unfold parent; omega
  obtain ⟨e',r',j,hi⟩ := dense_upper_explicit m (D+e) S base os unit
  refine ⟨r+2^e*t+2^e*(2^m*r'),e+(m+e'),m,j,fun v => ?_⟩
  let z := t+(2^m*r'+2^(m+e')*v)
  have rebase : r+2^e*t+2^e*(2^m*r')+2^(e+(m+e'))*v = r+2^e*z := by
    dsimp [z]; rw [pow_add]; ring
  dsimp only
  rw [rebase]
  have pa := aff (r+2^e*z)
  have upper := hi v
  obtain ⟨cp,lt,res,comp,bin,addr,live⟩ := lo z
  have baseeq : base+2^(D+e)*S*(2^m*r'+2^(m+e')*v)
      = parent (h0+2^d*A*(r+2^e*z)) := by
    rw [pa]; dsimp [base,z]; rw [pow_add]; ring
  rw [baseeq] at upper
  rw [← pa] at cp lt res comp bin addr live
  have param : w0+H*z
      = 40+64*(k0+H*(2^(m-6)*r'+2^(m+e'-6)*v)) := by
    have hm64 : (2:ℕ)^m = 64*2^(m-6) := by
      conv_lhs => rw [show m = 6+(m-6) by omega]
      rw [pow_add]; norm_num
    have hf64 : (2:ℕ)^(m+e') = 64*2^(m+e'-6) := by
      conv_lhs => rw [show m+e' = 6+(m+e'-6) by omega]
      rw [pow_add]; norm_num
    dsimp [z]
    rw [hm64,hf64]
    linear_combination hk0
  have shield : ∃ w' : ℕ,
      shortcutStep^[m] (parent (h0+2^d*A*(r+2^e*z)))
        = 82+288*(127+288*(95159+177147*(40+64*w'))) :=
    ⟨k0+H*(2^(m-6)*r'+2^(m+e'-6)*v), by rw [addr,param]⟩
  refine ⟨cp,lt,res,comp,bin,shield,live,upper,?_⟩
  intro W order
  exact Or.inr (Or.inr (Or.inl ⟨_,cp,res,order,⟨m,0,rfl⟩,⟨m+j,j,upper⟩⟩))

/-- Shield analogue of `Row314DenseBoundedTariffs.dense_ranks`: the bound
on `W` is only required at Shield receivers
`82 + 288 * (127 + 288 * (95159 + 177147 * (40 + 64 * w')))`. -/
theorem dense_ranks_shield (g h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ W : ℕ → ℕ,
      (parent h ≤ W (parent h)) →
      (∀ c : ℕ, Live c → c%2304=2098 →
        (∃ w' : ℕ, c = 82+288*(127+288*(95159+177147*(40+64*w')))) →
        W c ≤ 2^g*c) →
      Paid W h := by
  obtain ⟨r,e,m,j,ray⟩ := dense_shield g h0 d A odd
  refine ⟨r,e,fun v => ?_⟩
  dsimp only
  intro _ W lower upper
  obtain ⟨_,size,_,comp,_,ball,live,_,buy⟩ := ray v
  exact buy W (lt_of_le_of_lt (upper _ live comp ball) (lt_of_lt_of_le size lower))

/-- Shield analogue of `Row314DenseBoundedTariffs.dense_tariffs`: the fee
bound is only required at Shield receivers
`82 + 288 * (127 + 288 * (95159 + 177147 * (40 + 64 * w')))`. -/
theorem dense_tariffs_shield (g h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ (fee : ℕ → ℕ) (L mult : ℕ),
      0 < fee (parent h) →
      (∀ w' : ℕ, fee (82+288*(127+288*(95159+177147*(40+64*w')))) ≤ 2^g) →
      Paid (ThreeRow314Price.weight L fee mult) h := by
  obtain ⟨r,e,ray⟩ := dense_ranks_shield g h0 d A odd
  refine ⟨r,e,fun v => ?_⟩
  let h := h0+2^d*A*(r+2^e*v)
  dsimp only
  intro fam fee L mult pos ticket
  have live : Live (parent h) :=
    fam.elim Row314OwnOneTwinVariableClock.own1_live Row314CompFiveTwinAutomaton.comp5_live
  apply ray v fam (ThreeRow314Price.weight L fee mult)
  · rw [ThreeRow314Price.at_open314 live (by unfold parent; omega)]
    exact Nat.le_mul_of_pos_left _ pos
  · intro c clive comp ball
    rw [ThreeRow314Price.at_open314 clive (by omega)]
    obtain ⟨w',addr⟩ := ball
    exact Nat.mul_le_mul_right _ (show fee c ≤ 2^g by rw [addr]; exact ticket w')

#print axioms dense_lower_pow_explicit
#print axioms dense_upper_explicit
#print axioms dense_shield
#print axioms dense_ranks_shield
#print axioms dense_tariffs_shield

end CollatzConjecture.Row314DenseShieldSteer
