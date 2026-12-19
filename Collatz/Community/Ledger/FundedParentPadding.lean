import Collatz.Community.Ledger.FourthCofinalPrefix
namespace CollatzConjecture.FundedParentPadding
open Function
open private run minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private theorem middle (pad h u y r : ℕ) (pos : 0<u) (within : r≤h)
    (large : 3^pad*(y+1)≤2^h*u-1) :
    let x:=2^h*u-1
    x ≤ shortcutStep^[r] x ∧ 3^pad*(shortcutStep^[r] y+1) ≤ shortcutStep^[r] x := by
  let x:=2^h*u-1
  let z:=2^(h-r)*u
  have pz : 0<z := Nat.mul_pos (Nat.two_pow_pos _) pos
  have fac : 2^h*u=2^r*z := by unfold z;rw [←Nat.mul_assoc,←pow_add];congr 2;omega
  have lo : shortcutStep^[r] x=3^r*z-1 := by unfold x;rw [fac,run r z pz]
  have xp : 0<2^h*u := Nat.mul_pos (Nat.two_pow_pos _) pos
  have lp : 0<3^r*z := Nat.mul_pos (by positivity) pz
  have scale : 2^r*(shortcutStep^[r] x+1)=3^r*(x+1) := by
    rw [lo,Nat.sub_add_cancel lp];unfold x
    rw [Nat.sub_add_cancel xp,fac];ring
  have grow : x+1 ≤ shortcutStep^[r] x+1 := by
    apply Nat.le_of_mul_le_mul_left (c:=2^r) _ (Nat.two_pow_pos _)
    rw [scale];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) _)
  have size : 3^pad*(y+1)<x+1 := by unfold x;omega
  have sep : 3^pad*(shortcutStep^[r] y+1)<shortcutStep^[r] x+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
    rw [scale]
    calc 2^r*(3^pad*(shortcutStep^[r] y+1)) = 3^pad*(2^r*(shortcutStep^[r] y+1)) := by ring
         _ ≤ 3^pad*(3^r*(y+1)) := Nat.mul_le_mul_left _ (upper_bound y r)
         _ = 3^r*(3^pad*(y+1)) := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_left size (by positivity)
  exact ⟨Nat.le_of_succ_le_succ grow,Nat.le_of_lt_succ sep⟩

theorem padded (pad d h u y r : ℕ) (pos : 0<u) (within : r≤h+pad)
    (room : 2^pad*(d+288)<2^h*u-1) (large : 3^pad*(y+1)≤2^h*u-1) :
    let x:=2^h*u-1
    d+288<shortcutStep^[r] x ∧ shortcutStep^[r] y<shortcutStep^[r] x := by
  let x:=2^h*u-1
  change d+288<shortcutStep^[r] x ∧ shortcutStep^[r] y<shortcutStep^[r] x
  by_cases h1 : r≤h
  · obtain ⟨g,s⟩:=middle pad h u y r pos h1 large
    change d+288<shortcutStep^[r] x ∧ shortcutStep^[r] y<shortcutStep^[r] x
    change x≤_ at g
    change _<x at room
    change 3^pad*(shortcutStep^[r] y+1) ≤ shortcutStep^[r] x at s
    exact ⟨(lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (d+288) (show 1≤2^pad from Nat.two_pow_pos pad)) room).trans_le g,(show shortcutStep^[r] y+1≤3^pad*(shortcutStep^[r] y+1) by simpa using Nat.mul_le_mul_right (shortcutStep^[r] y+1) (show 1≤3^pad from pow_pos (by decide : 0<(3:ℕ)) _)).trans s⟩
  obtain ⟨g,s⟩:=middle pad h u y h pos (le_refl h) large
  let k:=r-h
  have kl : k≤pad := by unfold k;omega
  have sum : r=k+h := by unfold k;omega
  rw [sum];simp only [iterate_add_apply]
  let xx:=shortcutStep^[h] x
  let yy:=shortcutStep^[h] y
  change x≤xx at g
  change 3^pad*(yy+1)≤xx at s
  change _<x at room
  have minx:=minimum xx k
  have bound:=upper_bound yy k
  have a : 2^k≤2^pad := Nat.pow_le_pow_right (by decide) kl
  have b : 3^k≤3^pad := Nat.pow_le_pow_right (by decide) kl
  change d+288<shortcutStep^[k] xx ∧ shortcutStep^[k] yy<shortcutStep^[k] xx
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^pad)
    exact room.trans_le (g.trans (minx.trans (Nat.mul_le_mul_right _ a)))
  have hh : 2^k*(shortcutStep^[k] yy+1)≤2^k*shortcutStep^[k] xx :=
    bound.trans ((Nat.mul_le_mul_right (yy+1) b).trans (s.trans minx))
  exact Nat.le_of_mul_le_mul_left hh (Nat.two_pow_pos _)
#print axioms padded
end CollatzConjecture.FundedParentPadding
