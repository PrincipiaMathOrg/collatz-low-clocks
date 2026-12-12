import Collatz.Community.Ledger.OriginalShiftedDivisorSparse
import Collatz.Community.Ledger.OriginalMeetingClockDichotomy

/-! # First independent meeting on the sparse shifted-divisor family

Inside the two long odd towers, equal states have the same remaining
binary valuation. The following half step has a different ternary
residue from every tower position. A fixed bound handles the short
prefixes before the towers, independently of their heights.
-/
namespace CollatzConjecture.OriginalShiftedDivisorIndependent

open Function
open TriplingMersenneSupport (S)
open TriplingProfile214ThickOriginalS (odd_run_endpoint odd_run_survives)
open OriginalShiftedDivisorSparse (depth)
local notation "T" => shortcutStep

private theorem heads {d B : ℕ} (deep : 342≤d) (mass : 243*B+2738=2^(d+13)) :
    2^d≤B ∧ B<64*2^d ∧ T^[12] B+1=2^(d+1)*3 ∧ T^[13] (9*B-1)+1=2^d*3 := by
  have dx : 243*B+2738 ≡ 0 [MOD 8192] := Nat.modEq_zero_iff_dvd.mpr
    (mass ▸ (show 2^13∣2^(d+13) from pow_dvd_pow 2 (by omega)))
  have rem : B ≡ 6394 [MOD 8192] := Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.Coprime 8192 243) (Nat.ModEq.add_right_cancel' 2738
      (dx.trans (by decide : 0 ≡ 243*6394+2738 [MOD 8192])))
  have mn : 6394≤B := (show B%8192=6394 from rem) ▸ Nat.mod_le ..
  obtain ⟨t,addr⟩:=(Nat.modEq_iff_exists_eq_add mn).mp rem.symm
  obtain ⟨lo,hi,_⟩:=OriginalShiftedDivisorPhysical.head t
  rw [←addr] at lo hi
  rw [pow_add,show (2:ℕ)^13=8192 by decide] at mass
  have width : 2^d≤B ∧ B<64*2^d := by omega
  rw [addr] at mass
  refine ⟨width.1,width.2,?_,?_⟩ <;> first | rw [pow_succ];omega | omega

private theorem odd_position {D H x : ℕ} (initial : T^[H] x+1=2^(D-H)*3)
    {i : ℕ} (begun : H≤ i) (inside : i≤ D) :
    T^[i] x+1=2^(D-i)*3^(i-H+1) := by
  let k:=i-H
  have form : T^[H] x=2^k*(2^(D-i)*3)-1 := by
    rw [←Nat.mul_assoc,←pow_add,show k+(D-i)=D-H by dsimp only [k];omega];omega
  rw [show i=k+H by dsimp only [k];omega] at form ⊢
  rw [iterate_add_apply,form,odd_run_endpoint _ _ (by positivity)]
  have p : 0<3^k*(2^(D-(k+H))*3) := by positivity
  rw [Nat.sub_add_cancel (show 1≤3^k*(2^(D-(k+H))*3) from p),
    show k+H-H=k by omega,pow_succ]
  ring

private theorem post_residue {D H x : ℕ} (room : H≤ D) (head : T^[H] x+1=2^(D-H)*3) :
    (T^[D+1] x+1)%3=2 := by
  have form:=odd_position head room le_rfl
  simp only [Nat.sub_self,pow_zero,one_mul] at form
  have odd := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=D-H+1))
  have ev : Even (T^[D] x) := Nat.even_iff.mpr (by omega)
  have mult : 3∣T^[D] x+1 := form ▸ dvd_pow_self 3 (by omega)
  rw [iterate_succ_apply',shortcutStep,ite_eq_left ev]
  omega

private theorem core_unique {D H K x y i j : ℕ} (lH : H≤ D) (uH : K≤ D)
    (lower : T^[H] x+1=2^(D-H)*3) (upper : T^[K] y+1=2^(D-K)*3)
    (hi : H≤ i) (kj : K≤ j) (ii : i≤ D+1) (jj : j≤ D+1) (hit : T^[i] x=T^[j] y) : i=j := by
  by_cases li : i≤ D
  · have l:=odd_position lower hi li
    by_cases uj : j≤ D
    · have r:=odd_position upper kj uj
      have eqn : 2^(D-i)*(3^(i-H+1)*1)=2^(D-j)*(3^(j-K+1)*1) := by
        simp only [mul_one,←l,←r,hit]
      have eqv:=(OriginalSignedWallShadowArithmetic.strip (by decide : Odd (1:ℕ)) (by decide : Odd (1:ℕ)) eqn).1
      omega
    · have eqj : j=D+1 := by omega
      have v : 3∣T^[i] x+1 := l ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have zero:=Nat.mod_eq_zero_of_dvd v
      rw [hit,eqj,post_residue uH upper] at zero
      omega
  · by_cases uj : j≤ D
    · have r:=odd_position upper kj uj
      have v : 3∣T^[j] y+1 := r ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have zero:=Nat.mod_eq_zero_of_dvd v
      rw [←hit,show i=D+1 by omega,post_residue lH lower] at zero
      omega
    · omega

private theorem early_size {d B x i : ℕ} (width : B<64*2^d) (arm : x≤9*B) (early : i≤13) :
    T^[i] x+1≤2^32*2^d := by
  have raw:=(shortcutIterate_add_one_bounds i x).2
  have size : T^[i] x+1≤2^i*(T^[i] x+1) := Nat.le_mul_of_pos_left _ (by positivity)
  have scale : shortcutSlope i x≤3^13 := (shortcutSlope_le_three_pow ..).trans (Nat.pow_le_pow_right (by decide) early)
  have first:=Nat.mul_le_mul scale arm
  have second:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) early
  change T^[i] x+1≤4294967296*2^d
  change shortcutSlope i x*x≤1594323*(9*B) at first
  change 3^i≤1594323 at second
  omega

private theorem late_size {d H x j : ℕ} (deep : 342≤d) (small : H≤13)
    (head : T^[H] x+1=2^(d+13-H)*3) (late : 100≤ j) (cap : j≤d+14) :
    2^32*2^d<T^[j] x+1 := by
  let D:=d+13
  have before : 100≤ D := by dsimp only [D];omega
  have initial:=odd_position head (i:=100) (by omega) before
  change T^[100] x+1=2^(D-100)*3^(100-H+1) at initial
  have start : 2*(2^32*2^d)<T^[100] x+1 := by
    have hg : 2^120<3^(100-H+1) := (by decide +kernel : (2:ℕ)^120<3^88).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    calc 2*(2^32*2^d)=2^(D-100)*2^120 := by rw [←pow_add (2:ℕ) (D-100) 120,show D-100+120=d+33 by dsimp only [D];omega,pow_add];ring
         _<2^(D-100)*3^(100-H+1) := Nat.mul_lt_mul_of_pos_left hg (by positivity)
         _=_ := initial.symm
  have running (r : ℕ) (startClock : 100≤ r) (endClock : r≤ D) : T^[100] x≤T^[r] x := by
    have form : T^[100] x=2^(D-100)*3^(100-H+1)-1 := by omega
    have grows:=odd_run_survives (D-100) (3^(100-H+1)) (by positivity) (r-100) (by omega)
    rwa [←form,←iterate_add_apply,Nat.sub_add_cancel startClock] at grows
  by_cases beforeEnd : j≤ D
  · have g:=running j late beforeEnd;omega
  · have last : j=D+1 := by dsimp only [D] at *;omega
    have endval:=running D before le_rfl
    have step : T^[D] x≤2*(T (T^[D] x))+1 := by
      rw [shortcutStep];split <;> omega
    rw [last,iterate_succ_apply'];omega

set_option exponentiation.threshold 600 in
/-- No independently chosen pair of clocks before d+15 meets. -/
theorem first_square {d B : ℕ} (deep : 342≤d) (mass : 243*B+2738=2^(d+13))
    (sync : ∀ i<d+15, T^[i] B≠T^[i] (9*B-1)) {i j : ℕ}
    (il : i<d+15) (jl : j<d+15) : T^[i] B≠T^[j] (9*B-1) := by
  obtain ⟨wide,width,low,high⟩:=heads deep mass
  have l : T^[12] B+1=2^(d+13-12)*3 := by simpa only [show d+13-12=d+1 by omega] using low
  have r : T^[13] (9*B-1)+1=2^(d+13-13)*3 := by simpa only [Nat.add_sub_cancel] using high
  intro hit
  by_cases small : max i j≤100
  · have grow:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) small
    have enough : 2*3^(max i j)<B := (Nat.mul_le_mul_left 2 grow).trans_lt
      (((by decide +kernel : 2*3^100<2^342).trans_le (Nat.pow_le_pow_right (by decide) deep)).trans_le wide)
    have aligned:=(OriginalMeetingClockDichotomy.short_meeting enough hit).1
    exact sync i il (aligned ▸ hit)
  by_cases lb : 12≤ i
  · by_cases ub : 13≤ j
    · have eq:=core_unique (by omega) (by omega) l r lb ub (by omega) (by omega) hit
      exact sync i il (eq ▸ hit)
    · have a:=early_size width (show 9*B-1≤9*B by omega) (by omega : j≤13)
      have b:=late_size deep (by decide : 12≤13) l (by omega : 100≤ i) (by omega)
      rw [hit] at b;omega
  · have a:=early_size width (show B≤9*B by omega) (by omega : i≤13)
    have b:=late_size deep (by decide : 13≤13) r (by omega : 100≤ j) (by omega)
    rw [←hit] at b;omega

/-- Every clock attaining the minimum possible larger clock is subject to
the certified level. The original arms attain that level simultaneously. -/
theorem cofinal (n : ℕ) :
    let d:=depth n
    ∃ B : ℕ, n<B ∧ S B ∧ B%144=10 ∧ B.log2=d+5 ∧
      T^[d+15] B=T^[d+15] (9*B-1) ∧
      ∀ i j : ℕ, T^[i] B=T^[j] (9*B-1) → d+15≤ max i j := by
  obtain ⟨B,big,profile,paid,mass,horizon,_,_,_,_,l,r,sync⟩:=OriginalShiftedDivisorSparse.cofinal n
  refine ⟨B,big,paid,profile,horizon,l.trans r.symm,?_⟩
  intro i j hit
  by_contra! small
  exact first_square (by unfold depth;omega : 342≤depth n) mass sync (by omega) (by omega) hit

#print axioms first_square
#print axioms cofinal
end CollatzConjecture.OriginalShiftedDivisorIndependent
