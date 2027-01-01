import Collatz.Community.Ledger.MonksArithmetic
import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.OneFamilySparseNeverDrops
import Collatz.Community.Ledger.TriplingProfile214ThickOriginalS
import Collatz.Community.Ledger.TriplingDeepPackedClassification
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingFixedHeightMersenneLifts
import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Ledger.ShortcutForkFirstContact

/-!
# Paid predecessors on cofinal deep Mersenne parents with no cheaper live-source gate

For every primary depth L ≥ 78 and prescribed odd-step bound N, arbitrarily large
parents on the original Mersenne wall admit a paid positive predecessor meeting the
upper arm after its second step within one binary-length joint budget. Every paid
route to any upper point within the full original bit horizon uses more than N
odd steps. Analogous paid comparisons occur on whole exponent progressions on
the original cofactor-one ray. The original sparse Below therefore proves the comparison and
the label of the pure tower on this family, even though all the live original
source windows avoid cheaper comparison gates. The remaining StepOn Residual4
obligation is open.
-/

namespace CollatzConjecture.DeepMersenneTernaryRealization

private theorem period_dvd {p e : ℕ} (h : 2^e ≡ 1 [MOD 3^(p+1)]) : 2*3^p ∣ e := by
  let u : (ZMod (3^(p+1)))ˣ := ZMod.unitOfCoprime 2
    ((show Nat.Coprime 2 3 by decide).pow_right (p+1))
  have hu : (u : ZMod (3^(p+1)))=2 := ZMod.coe_unitOfCoprime _ _
  have hz : (2 : ZMod (3^(p+1)))^e=1 := by
    rw [← ZMod.natCast_eq_natCast_iff] at h
    simpa using h
  have eq : u^e=1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,Units.val_one,hu] using hz
  rw [← Monks.order_two_ternary p]
  exact orderOf_dvd_of_pow_eq_one eq

/-- Every residue modulo every additional ternary power occurs at arbitrarily
large parameters on the normalized Mersenne ray. -/
theorem cofactor_residue (p H b N : ℕ) :
    ∃ s e w : ℕ, N<s ∧ N<w ∧ e=2*3^p*s ∧
      3^(p+1)*w+1=2^e ∧ w ≡ b [MOD 3^H] := by
  let A : ℕ := 3^(p+1)
  let P : ℕ := 2*3^p
  let bound:=P*(N+1)+A*(N+1)+1
  have hp : 0<P := by dsimp [P];positivity
  have ha : 0<A := by dsimp [A];positivity
  have target_unit : ¬3 ∣ 1+A*b := by
    have dvd : 3 ∣ A*b := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) b
    omega
  obtain ⟨e,large,win⟩ := Monks.two_power_unit_multiple (p+1+H) 1 (1+A*b) bound
    (by decide) target_unit
  rw [mul_one,pow_add (3:ℕ) (p+1) H] at win
  change 2^e ≡ 1+A*b [MOD A*3^H] at win
  have base : 2^e ≡ 1 [MOD A] := by
    exact (win.of_dvd (dvd_mul_right _ _)).trans (by simp [Nat.ModEq])
  obtain ⟨s,hs⟩:=period_dvd base
  have positive : 0 < (2:ℕ)^e := by positivity
  obtain ⟨w,hw⟩:=(Nat.modEq_iff_exists_eq_add positive).mp base.symm
  have wh : w ≡ b [MOD 3^H] := by
    rw [hw] at win
    exact Nat.ModEq.mul_left_cancel' ha.ne' (Nat.ModEq.add_left_cancel' 1 win)
  have hs' : P*s=e := hs.symm
  have sb : P*(N+1) ≤ e := by dsimp [bound] at large;omega
  have wb : A*(N+1)+1 ≤ 2^e := by
    have pow : e < 2^e := Nat.lt_two_pow_self
    dsimp [bound] at large;omega
  have sge : N+1 ≤ s := Nat.le_of_mul_le_mul_left (sb.trans_eq hs'.symm) hp
  have wge : N+1 ≤ w := Nat.le_of_mul_le_mul_left (by omega : A*(N+1) ≤ A*w) ha
  exact ⟨s,e,w,sge,wge,hs,by simpa only [Nat.add_comm] using hw.symm,wh⟩

/-- On the actual row, every compatible residue has parents simultaneously
above any prescribed bound in the exponent parameter, cofactor and index. -/
theorem prescribed_parent (L H b N : ℕ) (hH : 5 ≤ H) (row : 2^L*b ≡ 17 [MOD 243]) :
    ∃ s e w k : ℕ, N<s ∧ N<w ∧ N<k ∧ e=2*3^(L+1)*s ∧
      3^(L+2)*w+1=2^e ∧ 243*k+17=2^L*w ∧ w ≡ b [MOD 3^H] := by
  obtain ⟨s,e,w,hs,hw,he,mers,res⟩:=cofactor_residue (L+1) H b (243*(N+1)+17)
  have small : 243 ∣ 3^H := pow_dvd_pow 3 hH
  have r : 2^L*w ≡ 17 [MOD 243] := ((res.of_dvd small).mul_left _).trans row
  have lifted : w ≤ 2^L*w := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨k,hk⟩:=(Nat.modEq_iff_exists_eq_add (show 17 ≤ 2^L*w by omega)).mp r.symm
  exact ⟨s,e,w,k,by omega,by omega,by omega,he,mers,by omega,res⟩

/-- A unit congruent to one modulo three reaches minus one at an odd exponent
above any chosen bound. In particular this applies to the multiplier 67. -/
theorem odd_negative_multiple (H u N : ℕ) (hH : 1 ≤ H) (unit : u ≡ 1 [MOD 3]) :
    ∃ a : ℕ, N<a ∧ Odd a ∧ 3^H ∣ 2^a*u+1 := by
  have modthree : 3 ∣ 3^H := dvd_pow_self 3 (by omega)
  have positive : 0 < (3:ℕ)^H := by positivity
  have un : ¬3 ∣ u := by
    intro d
    exact (by decide : ¬(1 ≡ 0 [MOD 3])) (unit.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  obtain ⟨a,ha,h⟩:=Monks.two_power_unit_multiple H u (3^H-1) (N+1) un (by omega)
  have lift : 3^H ∣ 2^a*u+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      2^a*u+1 ≡ 3^H-1+1 [MOD 3^H] := h.add_right 1
      _ = 3^H := by omega
      _ ≡ 0 [MOD 3^H] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  refine ⟨a,ha,?_,lift⟩
  rcases Nat.even_or_odd a with ⟨t,ht⟩ | odd
  · have p2 : 2^a ≡ 1 [MOD 3] := by
      rw [show a=2*t by omega,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow t
    have one : 2^a*u ≡ 1 [MOD 3] := by simpa only [mul_one] using p2.mul unit
    have zero := Nat.modEq_zero_iff_dvd.mpr (modthree.trans lift)
    exact False.elim ((by decide : ¬(2 ≡ 0 [MOD 3])) ((one.add_right 1).symm.trans zero))
  · exact odd

end CollatzConjecture.DeepMersenneTernaryRealization

namespace CollatzConjecture.TriplingDeepWallOddCost

open Function TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress
open private center_excludes_paid_word word_of_iterate from Collatz.Community.Ledger.TriplingFullHorizonResidual

/-- A positive affine 3-adic center bounds the number of odd inverse
letters needed to reach its target from a paid source. The total length
of the word is unrestricted. -/
theorem affine_paid_odd_cost {k N y c a : ℕ} {w : List Bool}
    (deep : 3^N ∣ k) (hc : 0<c) (cap : c<196609)
    (yp : 0<y) (fee : 196609*y ≤ c+a*k) (path : Route w y (c+a*k)) :
    N < odds w := by
  have center : c+a*k ≡ c [MOD 3^N] := by
    simpa only [Nat.mul_zero,Nat.add_zero] using
      ((Nat.modEq_zero_iff_dvd.mpr deep).mul_left a).add_left c
  by_contra! short
  exact center_excludes_paid_word hc cap (by omega) center short yp fee path

/-- At a wall parent B=10+144k, each paid route to B, its upper endpoint,
the common descendant 67+972k, or 6B−1 has strictly more than N odd
letters whenever 3^N divides k. Arbitrary even stretches are allowed. -/
theorem wall_paid_odd_cost {k N y z : ℕ} {w : List Bool}
    (deep : 3^N ∣ k) (yp : 0<y) (fee : 196609*y ≤ 10+144*k)
    (target : z=10+144*k ∨ z=9*(10+144*k)-1 ∨
      z=67+972*k ∨ z=6*(10+144*k)-1) (path : Route w y z) :
    N < odds w := by
  have useAt (c a : ℕ) (hc : 0<c) (cap : c<196609)
      (covered : 10+144*k ≤ c+a*k) (go : Route w y (c+a*k)) : N < odds w :=
    affine_paid_odd_cost deep hc cap yp (fee.trans covered) go
  rcases target with rfl|rfl|rfl|rfl
  · exact useAt 10 144 (by decide) (by decide) le_rfl path
  · rw [show 9*(10+144*k)-1=89+1296*k by omega] at path
    exact useAt 89 1296 (by decide) (by decide) (by omega) path
  · exact useAt 67 972 (by decide) (by decide) (by omega) path
  · rw [show 6*(10+144*k)-1=59+864*k by omega] at path
    exact useAt 59 864 (by decide) (by decide) (by omega) path

/-- In particular, the genuine shortcut clock of any such route exceeds N. -/
theorem wall_paid_shortcut_clock {k N y z j : ℕ}
    (deep : 3^N ∣ k) (yp : 0<y) (fee : 196609*y ≤ 10+144*k)
    (target : z=10+144*k ∨ z=9*(10+144*k)-1 ∨
      z=67+972*k ∨ z=6*(10+144*k)-1) (path : shortcutStep^[j] y=z) :
    N<j := by
  obtain ⟨w,length,go⟩ := word_of_iterate j y
  rw [path] at go
  have cost := (wall_paid_odd_cost deep yp fee target go).trans_le (odds_le w)
  simpa only [length] using cost

end CollatzConjecture.TriplingDeepWallOddCost

namespace CollatzConjecture.TriplingMixedWordOddCost

open TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress

private theorem offset_with_denominator (w : List Bool) :
    offset w + 2^w.length ≤ 3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h : 3^(odds w) ≤ 3^w.length := Nat.pow_le_pow_right (by decide) (odds_le w)
    cases b <;> simp only [offset, List.length_cons, pow_succ] <;> omega

private theorem length_power (w : List Bool) :
    3^w.length = 3^(odds w) * 3^(w.length-odds w) := by
  rw [← pow_add]
  congr 1
  have h := odds_le w
  omega

private theorem sum_odds (u v : List Bool) : odds (u++v) = odds u + odds v := by
  induction u with
  | nil => simp [odds]
  | cons b u ih =>
    cases b <;> simp [odds, ih, Nat.add_comm, Nat.add_left_comm]

private theorem split_route (u v : List Bool) {x z : ℕ} (path : Route (u++v) x z) :
    ∃ a, Route u x a ∧ Route v a z := by
  induction u generalizing x with
  | nil => exact ⟨x,rfl,path⟩
  | cons b u ih =>
    cases b <;> obtain ⟨s,h,tail⟩ := path <;> obtain ⟨a,p,q⟩ := ih tail <;>
      exact ⟨a,⟨s,h,p⟩,q⟩

private theorem center_ratio {w : List Bool} {x c y : ℕ}
    (hc : 0<c) (hcx : c≤x) (cong : x ≡ c [MOD 3^(odds w)])
    (hy : 0<y) (path : Route w y x) : x ≤ c*y := by
  have addr := (address_iff_source w (hc.trans_le hcx)).mpr ⟨y,hy,path⟩
  have ca : Address w c := by
    unfold Address at addr ⊢
    exact (cong.mul_left (2^w.length)).symm.trans addr
  obtain ⟨r,hr,rc⟩ := positive_source w hc ca
  have ex := (route_iff w y x).mp path
  have ec := (route_iff w r c).mp rc
  have mono := Nat.mul_le_mul_right (offset w) hcx
  have ee : 3^(odds w)*(x*r) ≤ 3^(odds w)*(c*y) := by
    nlinarith only [congrArg (x*·) ec, congrArg (c*·) ex, mono]
  exact (Nat.le_mul_of_pos_right _ hr).trans (Nat.le_of_mul_le_mul_left ee (by positivity))

private theorem short_word_ratio {U W : List Bool} {x y z c : ℕ}
    (forward : Route U x z) (backward : Route W y z) (short : W.length≤U.length)
    (hy : 0<y) (hc : 3^(U.length-odds U) ≤ c) :
    x ≤ (c+3^(U.length-odds U))*y := by
  have ex := (route_iff U x z).mp forward
  have ey := (route_iff W y z).mp backward
  have od : 3^(odds W) ≤ 3^W.length := Nat.pow_le_pow_right (by decide) (odds_le W)
  have off : offset W ≤ 3^W.length := (Nat.le_add_right _ _).trans (offset_with_denominator W)
  have pow2 : 2^U.length = 2^(U.length-W.length)*2^W.length := by
    rw [← pow_add, Nat.sub_add_cancel short]
  have pow3 : 3^U.length = 3^(U.length-W.length)*3^W.length := by
    rw [← pow_add, Nat.sub_add_cancel short]
  have de : 2^(U.length-W.length) ≤ 3^(U.length-W.length) :=
    Nat.pow_le_pow_left (by decide) _
  have bnd : 3^(odds U)*x ≤ 3^U.length*(y+1) := calc
    3^(odds U)*x ≤ 2^U.length*z := by omega
    _ = 2^(U.length-W.length)*(3^(odds W)*y+offset W) := by
      rw [pow2,Nat.mul_assoc,ey]
    _ ≤ 3^(U.length-W.length)*(3^W.length*(y+1)) :=
      Nat.mul_le_mul de (by nlinarith only [Nat.mul_le_mul_right y od, off])
    _ = 3^U.length*(y+1) := by rw [pow3,Nat.mul_assoc]
  rw [length_power U, Nat.mul_assoc] at bnd
  have oneMore := Nat.le_of_mul_le_mul_left bnd (by positivity)
  have cy : 3^(U.length-odds U) ≤ c*y := hc.trans (Nat.le_mul_of_pos_right _ hy)
  nlinarith only [oneMore, cy]

private theorem long_word_ratio {U L V : List Bool} {x y z x₁ c N k : ℕ}
    (forward : Route U x z) (left : Route L y x₁) (right : Route V x₁ z)
    (same : V.length=U.length) (deep : odds L+odds V≤N) (hy : 0<y)
    (hx : x=c+3^N*k) (hc : 3^(U.length-odds U)≤c) :
    x ≤ (c+3^(U.length-odds U))*y := by
  let A := 3^(odds U)
  let P := 3^(odds V)
  let D := 3^(U.length-odds U)
  let H := 3^(N-odds V)*k
  have aPos : 0<A := by dsimp [A]; positivity
  have pPos : 0<P := by dsimp [P]; positivity
  have hpow : 3^N = P*3^(N-odds V) := by
    dsimp [P]
    rw [← pow_add]; congr 1; omega
  have xx : x=c+P*H := by rw [hx,hpow]; dsimp [H]; ring
  have eqn : P*x₁+offset V = A*x+offset U := by
    rw [← (route_iff V x₁ z).mp right, same]
    exact (route_iff U x z).mp forward
  have offV : offset V < A*c := calc
    offset V < 3^V.length := by
      have h := offset_with_denominator V
      have pos : 0<2^V.length := by positivity
      omega
    _ = A*D := by rw [same,length_power U]
    _ ≤ A*c := Nat.mul_le_mul_left _ hc
  have separated : P*(A*H) < P*x₁ := by
    rw [xx] at eqn
    nlinarith only [offV, eqn]
  have sep : A*H < x₁ := Nat.lt_of_mul_lt_mul_left separated
  let c₁ := x₁-A*H
  have centerPos : 0<c₁ := by dsimp [c₁]; omega
  have translated : x₁=c₁+A*H := by dsimp [c₁]; omega
  have centerEq : P*c₁+offset V=A*c+offset U := by
    rw [xx] at eqn
    nlinarith only [eqn, congrArg (P*·) translated]
  obtain ⟨q,hq⟩ : 3^(odds L) ∣ 3^(N-odds V) := Nat.pow_dvd_pow 3 (by omega)
  have multiple : 3^(odds L) ∣ A*H := by
    use A*q*k
    dsimp [H]; rw [hq]; ring
  have addr : x₁ ≡ c₁ [MOD 3^(odds L)] := by
    rw [translated]
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr multiple).add_left c₁
  have ratio := center_ratio centerPos (by omega : c₁≤x₁) addr hy left
  have offU : offset U ≤ A*D := calc
    offset U ≤ 3^U.length := (Nat.le_add_right _ _).trans (offset_with_denominator U)
    _ = A*D := length_power U
  have cbound : P*c₁ ≤ A*(c+D) := by nlinarith only [centerEq, offU]
  obtain ⟨v,hv⟩ : ∃ v, y=v+1 := ⟨y-1, by omega⟩
  have delta : A*H ≤ c₁*v := by rw [hv] at ratio; nlinarith only [translated, ratio]
  have debt : A*(P*H) ≤ A*((c+D)*v) := calc
    A*(P*H) = P*(A*H) := by ring
    _ ≤ P*(c₁*v) := Nat.mul_le_mul_left _ delta
    _ = (P*c₁)*v := by ring
    _ ≤ (A*(c+D))*v := Nat.mul_le_mul_right _ cbound
    _ = A*((c+D)*v) := by ring
  have h := Nat.le_of_mul_le_mul_left debt aPos
  change x ≤ (c+D)*y
  rw [xx,hv]
  nlinarith only [h]

/-- Two arbitrary forward words meet at z. At depth N about a positive center c,
a paid source with price exceeding c plus 3 to the number of even letters in U
must use more than N odd letters, irrespective of either total word length. -/
theorem paid_mixed_odd_cost {U W : List Bool} {x y z c N k B C : ℕ}
    (forward : Route U x z) (backward : Route W y z)
    (hx : x=c+3^N*k) (hy : 0<y) (fee : C*y≤B) (covered : B≤x)
    (base : 3^(U.length-odds U)≤c) (cap : c+3^(U.length-odds U)<C) :
    N < odds W := by
  by_contra! cheap
  have ratio : x ≤ (c+3^(U.length-odds U))*y := by
    by_cases short : W.length≤U.length
    · exact short_word_ratio forward backward short hy base
    · let n := W.length-U.length
      have split := List.take_append_drop n W
      have full : Route (W.take n ++ W.drop n) y z := by simpa only [split] using backward
      obtain ⟨x₁,left,right⟩ := split_route (W.take n) (W.drop n) full
      have length : (W.drop n).length=U.length := by simp only [List.length_drop,n]; omega
      have sum : odds (W.take n)+odds (W.drop n)≤N := by
        rw [← sum_odds,split]; exact cheap
      exact long_word_ratio forward left right length sum hy hx base
  exact (Nat.not_lt_of_ge (fee.trans covered)) (ratio.trans_lt (Nat.mul_lt_mul_of_pos_right cap hy))

end CollatzConjecture.TriplingMixedWordOddCost

namespace CollatzConjecture.DeepMersenneUpperPrefix

open Function TriplingPhysicalBitHorizonWords

/-- The original upper arm first takes odd and even steps, climbs the original
tower, takes its second even step, then climbs the Mersenne tower. -/
def upperWord (L e : ℕ) : List Bool :=
  true :: false :: (List.replicate (L+2) true ++ false :: List.replicate (e-1) true)

private theorem odds_append (a b : List Bool) : odds (a++b)=odds a+odds b := by
  induction a with
  | nil => simp [odds]
  | cons c a ih =>
    cases c with
    | false => exact ih
    | true =>
      change odds (a++b)+1=odds a+1+odds b
      omega

private theorem odds_true (n : ℕ) : odds (List.replicate n true)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,odds,ih]

private theorem route_append (a b : List Bool) (x z : ℕ) :
    Route (a++b) x z ↔ ∃ y, Route a x y ∧ Route b y z := by
  induction a generalizing x with
  | nil => simp [Route]
  | cons c a ih => cases c <;> simp only [List.cons_append,Route,ih] <;> aesop

private theorem true_tower (n a : ℕ) (positive : 0<a) :
    Route (List.replicate n true) (2^n*a-1) (3^n*a-1) := by
  induction n generalizing a with
  | zero => simp [Route]
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨2^n*(3*a)-1,?_,?_⟩
    · have p : 0<2^n*a := by positivity
      rw [show 2^(n+1)*a=2*(2^n*a) by rw [pow_succ'];ring,
        show 2^n*(3*a)=3*(2^n*a) by ring]
      omega
    · rw [show 3^(n+1)*a=3^n*(3*a) by rw [pow_succ];ring]
      exact ih _ (by positivity)

private theorem positive_shapes {L e w k : ℕ} (hw : 3^(L+2)*w+1=2^e)
    (hk : 243*k+17=2^L*w) : 0<w ∧ 0<e := by
  have wp : 0<w := by
    by_contra! h
    rw [show w=0 by omega,Nat.mul_zero] at hk;omega
  refine ⟨wp,?_⟩
  by_contra! h
  have pos : 0<3^(L+2)*w := by positivity
  rw [show e=0 by omega,pow_zero] at hw;omega

theorem upper_word_shape (L e : ℕ) (h : 0<e) :
    (upperWord L e).length=L+4+e ∧ (upperWord L e).length-odds (upperWord L e)=2 := by
  simp [upperWord,odds,odds_append,odds_true]
  omega

/-- The complete two-even route, including its exact endpoint. -/
theorem upper_word_route {L e w k B : ℕ} (hw : 3^(L+2)*w+1=2^e)
    (hk : 243*k+17=2^L*w) (hB : B=10+144*k) :
    Route (upperWord L e) (9*B-1) (3^(e-1)-1) := by
  obtain ⟨wp,ep⟩:=positive_shapes hw hk
  have tower : 2^(L+2)*w=4*(2^L*w) := by rw [pow_add];ring
  refine ⟨134+1944*k,by omega,2^(L+2)*w-1,by omega,?_⟩
  apply (route_append _ _ _ _).mpr
  refine ⟨3^(L+2)*w-1,true_tower (L+2) w wp,2^(e-1)-1,?_,?_⟩
  · have ee : 2^e=2*2^(e-1) := by rw [←pow_succ'];congr 1;omega
    have : 0<(2:ℕ)^(e-1) := by positivity
    omega
  · simpa only [mul_one] using true_tower (e-1) 1 one_pos

private theorem prefix_route {W : List Bool} {x y j : ℕ} (path : Route W x y) (hj : j≤W.length) :
    ∃ U : List Bool, U.length=j ∧ Route U x (shortcutStep^[j] x) ∧
      U.length-odds U ≤ W.length-odds W := by
  let U:=W.take j
  let V:=W.drop j
  have split : U++V=W := List.take_append_drop j W
  have ul : U.length=j := by simp [U,List.length_take,Nat.min_eq_left hj]
  obtain ⟨z,first,_⟩:=(route_append U V x y).mp (split.symm ▸ path)
  have target:= (itinerary first).1
  rw [ul] at target
  refine ⟨U,ul, target.symm ▸ first,?_⟩
  have ev := odds_le V
  rw [←split,List.length_append,odds_append]
  omega

/-- Each prefix of the full upper itinerary has at most two even letters. -/
theorem upper_prefix {L e w k B j : ℕ} (hw : 3^(L+2)*w+1=2^e)
    (hk : 243*k+17=2^L*w) (hB : B=10+144*k) (hj : j≤L+4+e) :
    ∃ U : List Bool, U.length=j ∧ Route U (9*B-1) (shortcutStep^[j] (9*B-1)) ∧
      U.length-odds U≤2 := by
  have shape:=upper_word_shape L e (positive_shapes hw hk).2
  obtain ⟨U,len,route,ev⟩:=prefix_route (upper_word_route hw hk hB) (hj.trans_eq shape.1.symm)
  exact ⟨U,len,route,ev.trans_eq shape.2⟩

/-- The full original row-zero window ends within the two-tower itinerary. -/
theorem row_window_prefix {L e w k B j : ℕ} (hw : 3^(L+2)*w+1=2^e)
    (hk : 243*k+17=2^L*w) (hB : B=10+144*k) (hj : j+2 ≤ Nat.size (4*B-1)) :
    ∃ U : List Bool, U.length=j ∧ Route U (9*B-1) (shortcutStep^[j] (9*B-1)) ∧
      U.length-odds U≤2 := by
  apply upper_prefix hw hk hB
  have wle : w ≤ 3^(L+2)*w := Nat.le_mul_of_pos_left _ (by positivity)
  have elt : 2^L*w < 2^L*2^e := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have size : Nat.size (4*B-1) ≤ L+6+e := by
    apply Nat.size_le.mpr
    rw [show 2^(L+6+e)=64*(2^L*2^e) by rw [pow_add,pow_add];ring]
    omega
  omega

/-- The original bit horizon also fits, since a parent on this row is strictly
between consecutive powers of two. -/
theorem bit_horizon_prefix {L e w k B j : ℕ} (hw : 3^(L+2)*w+1=2^e)
    (hk : 243*k+17=2^L*w) (hB : B=10+144*k) (hj : j ≤ B.log2+1) :
    ∃ U : List Bool, U.length=j ∧ Route U (9*B-1) (shortcutStep^[j] (9*B-1)) ∧
      U.length-odds U≤2 := by
  apply row_window_prefix hw hk hB
  have bp : B≠0 := by omega
  have low : 3 ≤ B.log2 := (Nat.le_log2 bp).mpr (show 2^3 ≤ B by omega)
  have bd : (8:ℕ) ∣ 2^B.log2 := pow_dvd_pow 2 low
  have le : 2^B.log2 ≤ B := (Nat.le_log2 bp).mp (le_refl _)
  have strict : 2^B.log2 < B := by omega
  have powbd : 2^(B.log2+2) ≤ 4*B-1 := by rw [pow_add];omega
  have size:=Nat.lt_size.mpr powbd
  omega

/-- At cofactor one the row-zero request itself survives its original bit-length test. -/
theorem pure_sparse {d k : ℕ} (hd : 5≤d) (hk : 243*k+17=2^d) :
    TriplingMersenneSupport.S (10+144*k) := by
  have big : 32≤2^d := Nat.pow_le_pow_right (n:=2) (by decide) hd
  apply TriplingMersenneSupport.sparse_of_row_zero _ (by omega) (by omega)
  rw [show 4*(10+144*k)-1=576*k+39 by omega]
  have shape : 1458*k+102=3*2^(d+1)*1 := by rw [pow_succ,←hk];ring
  have size:=TriplingProfile214ThickOriginalS.source_size_bound (d+1) k 1 one_pos shape
  cases ev : TriplingOneFamilySparseRequests.drops (576*k+39) (Nat.size (576*k+39)) (576*k+39) with
  | false => rfl
  | true =>
    obtain ⟨j,hj,_,below⟩:=(OneFamilySparseNeverDrops.drops_iff ..).mp ev
    exact False.elim (below.not_ge (TriplingProfile214ThickOriginalS.source_survives_cofactor
      (d+1) k 1 one_pos shape j (by simp at size;omega)))

/-- The cofactor-one upper arm has a single even step through its entire
original bit horizon, and its full tower reaches the indicated Mersenne number. -/
theorem pure_upper {d k B : ℕ} (hk : 243*k+17=2^d) (hB : B=10+144*k) :
    shortcutStep^[d+4] (9*B-1)=3^(d+2)-1 ∧
    ∀ j ≤ B.log2+1, ∃ U : List Bool, U.length=j ∧
      Route U (9*B-1) (shortcutStep^[j] (9*B-1)) ∧ U.length-odds U≤1 := by
  let W := true :: false :: List.replicate (d+2) true
  have pow : 2^(d+2)=4*2^d := by rw [pow_add];ring
  have path : Route W (9*B-1) (3^(d+2)-1) := by
    refine ⟨134+1944*k,by omega,2^(d+2)-1,by omega,?_⟩
    simpa only [mul_one] using true_tower (d+2) 1 one_pos
  have len : W.length=d+4 := by simp [W]
  have cost : W.length-odds W=1 := by simp [W,odds,odds_true]
  refine ⟨len ▸ (itinerary path).1,?_⟩
  intro j hj
  have log : B.log2<d := by
    by_contra! atLeast
    have p := Nat.pow_le_pow_right (n:=2) (by decide) atLeast
    have q := (Nat.le_log2 (by omega : B≠0)).mp (le_refl B.log2)
    omega
  obtain ⟨U,n,route,ev⟩:=prefix_route path (show j≤W.length by omega)
  exact ⟨U,n,route,ev.trans_eq cost⟩

end CollatzConjecture.DeepMersenneUpperPrefix

namespace CollatzConjecture.DeepMersenneMixedPurchase

open Function

private theorem solve_mul {c m : ℕ} (cop : c.Coprime m) (b : ℕ) :
    ∃ x : ℕ, c*x ≡ b [MOD m] := by
  let y := Nat.chineseRemainder cop 0 b
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp y.prop.1
  exact ⟨x,hx ▸ y.prop.2⟩

/-- At the second upper iterate, any sufficiently long ordinary odd predecessor block
after `a` doublings reaches below the original price. -/
private theorem economic {a H : ℕ} (long : 2*(a+21) ≤ H) :
    8*196609*2^a*2^H ≤ 3^H := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le long
  have base : 2^(a+21)*2^(2*(a+21)) ≤ 3^(2*(a+21)) := by
    rw [show 2*(a+21)=(a+21)*2 by omega, pow_mul 2, pow_mul 3,
      show (2:ℕ)^(a+21) * (2^(a+21))^2 = (2^(a+21))^3 by ring,
      ←pow_mul, ←pow_mul, show (a+21)*3=3*(a+21) by omega, pow_mul 2 3,
      show (a+21)*2=2*(a+21) by omega, pow_mul 3 2]
    exact Nat.pow_le_pow_left (by decide) _
  have numerator : 8*196609*2^a ≤ 2^(a+21) := by
    rw [pow_add]; simpa only [mul_comm] using Nat.mul_le_mul_right (2^a) (by decide : (8*196609:ℕ) ≤ 2^21)
  rw [hv,pow_add 2 _ v,pow_add 3 _ v,← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ numerator).trans base) (Nat.pow_le_pow_left (by decide) v)

private theorem upper_two (k : ℕ) :
    shortcutStep^[2] (9*(10+144*k)-1)=67+972*k := by
  change TriplingProfile214ThickOriginalS.T (TriplingProfile214ThickOriginalS.T (9*(10+144*k)-1))=_
  rw [show 9*(10+144*k)-1=2*(44+648*k)+1 by omega,TriplingProfile214ThickOriginalS.odd_step,
    show 3*(44+648*k)+2=2*(67+972*k) by ring, TriplingProfile214ThickOriginalS.even_step]

/-- The literal positive paid label and its ordinary path to the second upper iterate. -/
theorem receipt {k a H u : ℕ} (up : 0<u) (long : 2*(a+21)≤H)
    (phase : 3^H*u=2^a*(67+972*k)+1) :
    0 < 2^H*u-1 ∧ 196609*(2^H*u-1) ≤ 10+144*k ∧
    shortcutStep^[a+H] (2^H*u-1)=67+972*k := by
  have Hpos : 0<H := by omega
  have enough : 2 ≤ 2^H*u := (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤H by omega)).trans
    (Nat.le_mul_of_pos_right (2^H) up)
  have credit := economic long
  let B := 10+144*k
  let X := 67+972*k
  have scale : 2^a*X+1 ≤ (8*2^a)*B := by
    have p : 0<2^a := by positivity
    have cap : X+1 ≤ 8*B := by dsimp [B,X]; omega
    have usecap := Nat.mul_le_mul_left (2^a) cap
    nlinarith only [p,usecap]
  have pay : 196609*(2^H*u) ≤ B := by
    have fee := Nat.mul_le_mul_left (196609*2^H) scale
    have bound := Nat.mul_le_mul_right B credit
    change 3^H*u=2^a*X+1 at phase
    rw [← phase] at fee
    apply Nat.le_of_mul_le_mul_left (c:=3^H) _ (by positivity)
    nlinarith only [fee,bound]
  refine ⟨by omega,(Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans pay, ?_⟩
  rw [iterate_add_apply, TriplingProfile214ThickOriginalS.odd_run_endpoint H u up,phase,
    Nat.add_sub_cancel,shortcutFork_halvings]

/-- A mixed meeting pays the original comparison at an actual sparse parent.
The upper arm takes two forward steps, and the paid label reaches the same integer
by an odd tower followed by halvings. -/
theorem original_comparison {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {L w k a H u : ℕ} (hL : 77≤L) (wp : 0<w) (row : 243*k+17=2^L*w)
    (hit : TriplingMersenneSupport.S (10+144*k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10+144*k))
    (up : 0<u) (long : 2*(a+21)≤H) (phase : 3^H*u=2^a*(67+972*k)+1) :
    P (10+144*k) ↔ P (9*(10+144*k)-1) := by
  obtain ⟨lp,lc⟩ := TriplingFixedHeightMersenneLifts.lower_cheap k L w hL wp row
  obtain ⟨yp,cost,meet⟩ := receipt up long phase
  have lo := (TrivialCycleLadder.label_iterate hp 81 (10+144*k)).trans
    (OneFamilyStepBridge.labels_of_sparse_below hp hit below lp lc)
  have hi := TrivialCycleLadder.label_iterate hp 2 (9*(10+144*k)-1)
  have y := TrivialCycleLadder.label_iterate hp (a+H) (2^H*u-1)
  rw [upper_two] at hi
  rw [meet] at y
  exact lo.trans ((hi.trans y.symm).trans (OneFamilyStepBridge.labels_of_sparse_below hp hit below yp cost)).symm

/-- Choose a ternary residue of the cofactor which (a) preserves a prescribed long
small-center obstruction at the original endpoints, and (b) admits an affordable
ancestor at the common second upper iterate. -/
private theorem addresses (L N : ℕ) :
    ∃ a H b : ℕ, N≤a ∧ N+5≤H ∧ 2*(a+21)≤H ∧
      2^L*b ≡ 17 [MOD 3^(N+5)] ∧ (2^a*(4*(2^L*b))+1) ≡ 2^a [MOD 3^H] := by
  let D := 3^(N+5)
  obtain ⟨a,ac,_,adiv⟩ := DeepMersenneTernaryRealization.odd_negative_multiple
    (N+5) 67 N (by omega) (by decide)
  let A := 2^a
  let H := N+5+2*(a+21)
  have pos : 0<A := by dsimp [A]; positivity
  have cp := (by decide : Nat.Coprime 2 3).pow (a+2+L) H
  have coeff : 2^(a+2+L)=A*4*2^L := by dsimp [A]; ring
  rw [coeff] at cp
  obtain ⟨b,hb⟩ := solve_mul cp (A-1)
  have full : A*(4*(2^L*b))+1 ≡ A [MOD 3^H] := by
    have add := hb.add_right 1
    rw [show A-1+1=A by omega] at add
    convert add using 1; ring
  have high : N+5 ≤ H := by dsimp [H]; omega
  have small := full.of_dvd (pow_dvd_pow 3 high)
  have m0 : A*67+1 ≡ 0 [MOD D] := Nat.modEq_zero_iff_dvd.mpr adiv
  have center : A*(4*17)+1 ≡ A [MOD D] := by
    have c := m0.add_left A
    convert c using 1; ring
  have same := Nat.ModEq.add_right_cancel' 1 (small.trans center.symm)
  have ca := ((by decide : Nat.Coprime 3 2).pow (N+5) (a+2)).gcd_eq_one
  have c4 : 2^(a+2)=A*4 := by dsimp [A]; ring
  rw [c4] at ca
  have raw : (A*4)*(2^L*b) ≡ (A*4)*17 [MOD D] := by simpa only [mul_assoc] using same
  exact ⟨a,H,b,ac.le,high,by dsimp [H]; omega,Nat.ModEq.cancel_left_of_coprime ca raw,full⟩

private theorem realize_address {L N a H b w k : ℕ} (high : N+5≤H)
    (small : 2^L*b ≡ 17 [MOD 3^(N+5)])
    (big : 2^a*(4*(2^L*b))+1 ≡ 2^a [MOD 3^H])
    (wphase : w ≡ b [MOD 3^H]) (row : 243*k+17=2^L*w) :
    3^N ∣ k ∧ ∃ u>0, 3^H*u=2^a*(67+972*k)+1 := by
  have s := (((wphase.of_dvd (pow_dvd_pow 3 high)).mul_left (2^L)).trans small)
  rw [←row] at s
  have bare : 243*k ≡ 0 [MOD 3^(N+5)] := Nat.ModEq.add_right_cancel' 17 (by simpa using s)
  obtain ⟨t, ht⟩ := Nat.modEq_zero_iff_dvd.mp bare
  have split : 3^(N+5)=243*3^N := by ring
  rw [split] at ht
  refine ⟨⟨t,by nlinarith only [ht]⟩, ?_⟩
  have v := ((((wphase.mul_left (2^L)).mul_left 4).mul_left (2^a)).add_right 1).trans big
  rw [← row] at v
  have form : 2^a*(4*(243*k+17))+1=(2^a*(67+972*k)+1)+2^a := by ring
  rw [form] at v
  have zero : (2^a*(67+972*k)+1) ≡ 0 [MOD 3^H] :=
    Nat.ModEq.add_right_cancel' (2^a) (by simpa only [zero_add] using v)
  obtain ⟨u,hu⟩ := Nat.modEq_zero_iff_dvd.mp zero
  refine ⟨u,?_,hu.symm⟩
  by_contra! no
  rw [Nat.eq_zero_of_le_zero no, Nat.mul_zero] at hu
  omega

/-- Arithmetic data of a paid comparison on a deep Mersenne parent with prescribed
ternary precision at the small positive centers. -/
structure Purchase (L N : ℕ) where
  s : ℕ
  e : ℕ
  w : ℕ
  k : ℕ
  a : ℕ
  H : ℕ
  u : ℕ
  height : 78 ≤ L
  s_pos : 0 < s
  w_pos : 0 < w
  u_pos : 0 < u
  exponent : e = 2*3^(L+1)*s
  mersenne : 3^(L+2)*w+1 = 2^e
  row : 243*k+17=2^L*w
  center : 3^N ∣ k
  a_large : N ≤ a
  affordable : 2*(a+21) ≤ H
  address : 3^H*u=2^a*(67+972*k)+1
  clock : 2+a+H ≤ (10+144*k).log2+1

/-- At every physical height at least 78 and every prescribed lower bound on
inverse complexity, these Mersenne parents are cofinal. -/
theorem cofinal_purchase (L N bound : ℕ) (hL : 78≤L) :
    ∃ p : Purchase L N, bound < p.k ∧ bound < p.w ∧ bound < p.s := by
  obtain ⟨a,H,b,ac,hH,enough,small,big⟩ := addresses L N
  have comp : 2^L*b ≡ 17 [MOD 243] := small.of_dvd (pow_dvd_pow 3 (by omega : 5≤N+5))
  let floor := max bound (2^(2+a+H))
  obtain ⟨s,e,w,k,hs,hw,hk,he,hm,hr,phase⟩ :=
    DeepMersenneTernaryRealization.prescribed_parent L H b floor (by omega) comp
  have low : bound ≤ floor := le_max_left ..
  have roomy : 2^(2+a+H) ≤ floor := le_max_right ..
  have time := (Nat.le_log2 (by omega : 10+144*k ≠ 0)).mpr
    (by omega : 2^(2+a+H) ≤ 10+144*k)
  obtain ⟨center,u,hu,terminal⟩ := realize_address hH small big phase hr
  exact ⟨⟨s,e,w,k,a,H,u,hL,by omega,by omega,hu,he,hm,hr,center,ac,enough,terminal,by omega⟩,low.trans_lt hk,low.trans_lt hw,low.trans_lt hs⟩

/-- The upper arm meets the genuine paid label at its second iterate. Every paid
route to this same point, including routes of unbounded total length, needs more
than `N` odd steps. -/
theorem Purchase.paid_meeting {L N : ℕ} (p : Purchase L N) :
    0 < 2^p.H*p.u-1 ∧ 196609*(2^p.H*p.u-1) ≤ 10+144*p.k ∧
    shortcutStep^[p.a+p.H] (2^p.H*p.u-1)=67+972*p.k ∧
    shortcutStep^[2] (9*(10+144*p.k)-1)=67+972*p.k ∧
    ∀ (y : ℕ) (word : List Bool), 0<y → 196609*y≤10+144*p.k →
      TriplingPhysicalBitHorizonWords.Route word y (67+972*p.k) →
      N < TriplingPhysicalBitHorizonWords.odds word := by
  obtain ⟨pos,cost,route⟩ := receipt p.u_pos p.affordable p.address
  refine ⟨pos,cost,route,upper_two p.k,?_⟩
  intro y word yp fee path
  exact TriplingDeepWallOddCost.wall_paid_odd_cost p.center yp fee (Or.inr (Or.inr (Or.inl rfl))) path

/-- On these very parents the original row windows exclude every affordable gate
and its partner, as in `TriplingDeepOriginalRowConsumer.all_rows`. -/
theorem Purchase.live_window_exclusion {L N : ℕ} (p : Purchase L N) :
    TriplingMersenneSupport.S (10+144*p.k) ∧
    ∀ ray ∈ TriplingMersenneSupport.paperRequests, ∀ v,
      TriplingOneFamilySparseRequests.parent ray v=10+144*p.k →
      TriplingOneFamilySparseRequests.drops (TriplingOneFamilySparseRequests.source ray v)
        (Nat.size (TriplingOneFamilySparseRequests.source ray v)) (TriplingOneFamilySparseRequests.source ray v)=false →
      ∀ i ≤ Nat.size (TriplingOneFamilySparseRequests.source ray v),
        10+144*p.k < 196609*shortcutStep^[i] (TriplingOneFamilySparseRequests.source ray v) ∧
        ∀ c, 0<c → c%9=1 →
          TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests 196609 c<10+144*p.k →
          shortcutStep^[i] (TriplingOneFamilySparseRequests.source ray v) ≠ c ∧
          shortcutStep^[i] (TriplingOneFamilySparseRequests.source ray v) ≠ 9*c-1 :=
  ⟨TriplingDeepRowZeroWindow.sparse_parent p.height p.s_pos p.exponent p.mersenne p.row rfl,
   TriplingDeepOriginalRowConsumer.all_rows p.height p.s_pos p.exponent p.mersenne p.row rfl⟩

/-- The original Below proves the physical comparison and the exact pure Mersenne
tower label on every constructed parent. -/
theorem Purchase.paid_tower {L N : ℕ} (p : Purchase L N) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10+144*p.k)) :
    (P (10+144*p.k) ↔ P (9*(10+144*p.k)-1)) ∧ (P (3^(p.e-1)-1) ↔ P 1) ∧
      (P (2^(p.e-1)-1) ↔ P 1) := by
  have hit := p.live_window_exclusion.1
  have hL : 77≤L := by have h:=p.height; omega
  have q := original_comparison hp hL p.w_pos p.row hit below p.u_pos p.affordable p.address
  obtain ⟨lp,fee⟩ := TriplingFixedHeightMersenneLifts.lower_cheap p.k L p.w hL p.w_pos p.row
  have lo := (TrivialCycleLadder.label_iterate hp 81 (10+144*p.k)).trans
    (OneFamilyStepBridge.labels_of_sparse_below hp hit below lp fee)
  have ep : 0<p.e := by rw [p.exponent]; have h:=p.s_pos; positivity
  have shape : 3^(L+2)*p.w+1=2^(p.e-1+1) := by rw [show p.e-1+1=p.e by omega,p.mersenne]
  have tr := TriplingFixedHeightMersenneLifts.lift_upper_exit p.k L p.w (p.e-1) p.w_pos p.row shape
  have hi := TrivialCycleLadder.label_iterate hp (L+4+1+(p.e-1)) (89+1296*p.k)
  rw [tr, show 89+1296*p.k=9*(10+144*p.k)-1 by omega] at hi
  have tower := hi.symm.trans (q.symm.trans lo)
  have eq := TriplingProfile214ThickOriginalS.odd_run_endpoint (p.e-1) 1 (by decide)
  simp only [mul_one] at eq
  have bins := TrivialCycleLadder.label_iterate hp (p.e-1) (2^(p.e-1)-1)
  rw [eq] at bins
  exact ⟨q,tower,bins.trans tower⟩

open TriplingPhysicalBitHorizonWords in
/-- At a center-constrained parent, every paid route meeting an upper prefix
with at most two even letters uses more than the prescribed number of odd letters. -/
theorem paid_at_upper_prefix {k N y z : ℕ} {U W : List Bool} (deep : 3^N ∣ k)
    (route : Route U (9*(10+144*k)-1) z) (even : U.length-odds U≤2)
    (yp : 0<y) (fee : 196609*y≤10+144*k) (meet : Route W y z) : N < odds W := by
  obtain ⟨t,ht⟩ := deep
  have cx : 9*(10+144*k)-1=89+3^N*(1296*t) := by
    rw [show 9*(10+144*k)-1=89+1296*k by omega,ht]
    ring
  have scale : 3^(U.length-odds U) ≤ 9 :=
    Nat.pow_le_pow_right (by decide : 0<3) even
  exact TriplingMixedWordOddCost.paid_mixed_odd_cost route meet cx yp fee (by omega)
    (by omega) (by omega)

open TriplingPhysicalBitHorizonWords in
/-- This paid meeting requires unbounded odd complexity even with the whole original
binary-length forward search available, or with the longer explicit tower prefix. -/
theorem Purchase.upper_window_cost {L N : ℕ} (p : Purchase L N) {j y : ℕ} {W : List Bool}
    (clock : j≤(10+144*p.k).log2+1 ∨ j≤L+4+p.e ∨ j+2≤Nat.size (4*(10+144*p.k)-1))
    (yp : 0<y) (fee : 196609*y≤10+144*p.k)
    (path : Route W y (shortcutStep^[j] (9*(10+144*p.k)-1))) : N < odds W := by
  have packet : ∃ U : List Bool, U.length=j ∧
      Route U (9*(10+144*p.k)-1) (shortcutStep^[j] (9*(10+144*p.k)-1)) ∧ U.length-odds U≤2 := by
    rcases clock with a|b|c
    · exact DeepMersenneUpperPrefix.bit_horizon_prefix p.mersenne p.row rfl a
    · exact DeepMersenneUpperPrefix.upper_prefix p.mersenne p.row rfl b
    · exact DeepMersenneUpperPrefix.row_window_prefix p.mersenne p.row rfl c
  obtain ⟨_,_,fwd,cap⟩ := packet
  exact paid_at_upper_prefix p.center fwd cap yp fee path

/-- For each odd-complexity lower bound there is a whole arithmetic progression of primary
exponents on the pure w=1 ray with paid receipts. Each meeting fits the parent bit clock. -/
theorem pure_exponent_progression (N bound : ℕ) :
    ∃ a H d₀ : ℕ, N≤a ∧ 2*(a+21)≤H ∧ 0<H ∧ bound<d₀ ∧ 77≤d₀ ∧
      ∀ t : ℕ, let d:=d₀+2*3^(H-1)*t
        ∃ k u : ℕ, 243*k+17=2^d ∧ 3^N ∣ k ∧ 0<u ∧ 3^H*u=2^a*(67+972*k)+1 ∧
          2+a+H≤(10+144*k).log2+1 := by
  obtain ⟨a,H,b,ac,hH,enough,small,big⟩ := addresses 0 N
  simp only [pow_zero,one_mul] at small big
  have m3 : 3 ∣ 3^(N+5) := dvd_pow_self 3 (by omega)
  have b3 := small.of_dvd m3
  have unit : ¬ 3 ∣ b := by
    intro dvd
    exact (by decide : ¬(17 ≡ 0 [MOD 3])) (b3.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd))
  let floor := max (max (bound+1) 77) (243*2^(2+a+H)+17)
  obtain ⟨d₀,below,start⟩ := Monks.two_power_unit_multiple H 1 b floor (by decide) unit
  rw [mul_one] at start
  have fl0 : max (bound+1) 77 ≤ floor := le_max_left ..
  have fl1 : 243*2^(2+a+H)+17 ≤ floor := le_max_right ..
  have hb : bound+1 ≤ max (bound+1) 77 := le_max_left ..
  have h77 : 77 ≤ max (bound+1) 77 := le_max_right ..
  have per := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right H)
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0<H),
    show 3^(H-1)*(3-1)=2*3^(H-1) by ring] at per
  refine ⟨a,H,d₀,ac,enough,by omega,by omega,by omega,?_⟩
  intro t
  let d:=d₀+2*3^(H-1)*t
  have advanced : 2^d ≡ b [MOD 3^H] := by
    change 2^(d₀+(2*3^(H-1))*t) ≡ b [MOD 3^H]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using start.mul (per.pow t)
  have rowphase := (advanced.of_dvd (pow_dvd_pow 3 (by omega : 5≤H))).trans
    (small.of_dvd (pow_dvd_pow 3 (by omega : 5≤N+5)))
  have highd : d₀≤d := by dsimp [d]; omega
  have grow : d < 2^d := Nat.lt_pow_self (by decide)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add (show 17≤2^d by omega)).mp rowphase.symm
  have row : 243*k+17=2^d := by omega
  have param : 243*k+17=2^0*(2^d) := by simpa only [pow_zero,one_mul] using row
  have small' : 2^0*b ≡ 17 [MOD 3^(N+5)] := by simpa only [pow_zero,one_mul] using small
  have big' : 2^a*(4*(2^0*b))+1 ≡ 2^a [MOD 3^H] := by simpa only [pow_zero,one_mul] using big
  obtain ⟨center,u,up,phase⟩ := realize_address hH small' big' advanced param
  have time := (Nat.le_log2 (by omega : 10+144*k ≠ 0)).mpr
    (by omega : 2^(2+a+H)≤10+144*k)
  exact ⟨k,u,row,center,up,phase,by omega⟩

open TriplingPhysicalBitHorizonWords in
/-- On the original cofactor-one ray the same necessary odd cost holds at every
upper iterate in the parent bit horizon, including both endpoints of the window. -/
theorem pure_window_cost {d k N : ℕ} (hd : 77≤d) (row : 243*k+17=2^d)
    (center : 3^N ∣ k) :
    TriplingMersenneSupport.S (10+144*k) ∧
      ∀ j ≤ (10+144*k).log2+1, ∀ (y : ℕ) (W : List Bool), 0<y →
        196609*y≤10+144*k → Route W y (shortcutStep^[j] (9*(10+144*k)-1)) → N < odds W := by
  refine ⟨DeepMersenneUpperPrefix.pure_sparse (by omega) row,?_⟩
  intro j horizon y W yp fee rev
  obtain ⟨_,_,route,even⟩ := (DeepMersenneUpperPrefix.pure_upper row rfl).2 j horizon
  exact paid_at_upper_prefix center route (by omega) yp fee rev

/-- Each exponent in the arithmetic progression pays the original comparison
and both pure tower labels out of the project's original sparse Below. -/
theorem pure_paid_tower {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d k a H u : ℕ} (hd : 77≤d) (row : 243*k+17=2^d)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10+144*k))
    (up : 0<u) (long : 2*(a+21)≤H) (address : 3^H*u=2^a*(67+972*k)+1) :
    (P (10+144*k) ↔ P (9*(10+144*k)-1)) ∧ (P (3^(d+2)-1) ↔ P 1) ∧
      (P (2^(d+2)-1) ↔ P 1) := by
  have hit := DeepMersenneUpperPrefix.pure_sparse (by omega) row
  have actual : 243*k+17=2^d*1 := by simpa only [mul_one] using row
  have q := original_comparison hp hd one_pos actual hit below up long address
  obtain ⟨lp,fee⟩ := TriplingFixedHeightMersenneLifts.lower_cheap k d 1 hd one_pos actual
  have lo := (TrivialCycleLadder.label_iterate hp 81 (10+144*k)).trans
    (OneFamilyStepBridge.labels_of_sparse_below hp hit below lp fee)
  have hi := TrivialCycleLadder.label_iterate hp (d+4) (9*(10+144*k)-1)
  rw [(DeepMersenneUpperPrefix.pure_upper row rfl).1] at hi
  have tower := hi.symm.trans (q.symm.trans lo)
  have eq := TriplingProfile214ThickOriginalS.odd_run_endpoint (d+2) 1 one_pos
  simp only [mul_one] at eq
  have bins := TrivialCycleLadder.label_iterate hp (d+2) (2^(d+2)-1)
  rw [eq] at bins
  exact ⟨q,tower,bins.trans tower⟩

end CollatzConjecture.DeepMersenneMixedPurchase
