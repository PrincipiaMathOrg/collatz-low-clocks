import Collatz.Community.Ledger.Row314GuardedMergerGapCompletion
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314GuardedMergerPrefixLift

open Function Relation
open Row314GuardedMergerGapCompletion (Gap Move)

structure Cell where
  left : ℕ
  right : ℕ
  leftSlope : ℕ
  rightSlope : ℕ

def Represents (c : Cell) (p : Gap) : Prop :=
  c.leftSlope=3^p.1*c.rightSlope ∧ Odd c.rightSlope ∧
    (c.left:ℤ)-(3:ℤ)^p.1*c.right=p.2

private def leftAt (c : Cell) (b : ℕ) := c.left+c.leftSlope*b
private def rightAt (c : Cell) (b : ℕ) := c.right+c.rightSlope*b
private def weight (a : ℕ) := if Even a then 1 else 3

def refineBit (c : Cell) (b : ℕ) : Cell :=
  ⟨shortcutStep (leftAt c b),shortcutStep (rightAt c b),
   weight (leftAt c b)*c.leftSlope,weight (rightAt c b)*c.rightSlope⟩

def swap (c : Cell) : Cell := ⟨c.right,c.left,c.rightSlope,c.leftSlope⟩

inductive Refinement : Cell → Cell → Prop where
  | bit (c : Cell) {b : ℕ} (binary : b<2) : Refinement c (refineBit c b)
  | swap (c : Cell) : Refinement c (swap c)

private theorem shift_gap {c : Cell} {d : ℕ} {g : ℤ} (rep : Represents c (d,g)) (b : ℕ) :
    (leftAt c b:ℤ)-(3:ℤ)^d*rightAt c b=g := by
  have hs : (c.leftSlope:ℤ)=(3:ℤ)^d*c.rightSlope := by exact_mod_cast rep.1
  unfold leftAt rightAt
  push_cast
  rw [hs]
  calc
    (c.left:ℤ)+3^d*c.rightSlope*b-3^d*(c.right+c.rightSlope*b) =
        (c.left:ℤ)-3^d*c.right := by ring
    _ = g := rep.2.2

private theorem choose_parities {c : Cell} {d : ℕ} {g : ℤ} (rep : Represents c (d,g))
    {p q : ℕ} (hp : p<2) (hq : q<2) (side : g%2=((p:ℤ)-q)%2) :
    ∃ b<2, (∃ x, leftAt c b=2*x+p) ∧ (∃ y, rightAt c b=2*y+q) ∧
       (leftAt c b:ℤ)-(3:ℤ)^d*rightAt c b=g := by
  have oddLeft : Odd c.leftSlope := by
    rw [rep.1]
    exact ((show Odd (3:ℕ) by decide).pow).mul rep.2.1
  obtain ⟨b,bin,leftMod⟩ : ∃ b<2, leftAt c b%2=p := by
    by_cases ready : c.left%2=p
    · exact ⟨0,by decide,by simpa [leftAt] using ready⟩
    · refine ⟨1,by decide,?_⟩
      unfold leftAt
      rw [Nat.mul_one,Nat.add_mod,Nat.odd_iff.mp oddLeft]
      omega
  have gap := shift_gap rep b
  obtain ⟨k,power⟩ : Odd ((3:ℤ)^d) := (show Odd (3:ℤ) by decide).pow
  have linear := gap
  rw [power,add_mul,mul_assoc,one_mul] at linear
  have rightMod : rightAt c b%2=q := by omega
  exact ⟨b,bin,⟨leftAt c b/2,by omega⟩,⟨rightAt c b/2,by omega⟩,gap⟩

private theorem even_shortcut (n : ℕ) : shortcutStep (2*n)=n := by
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

private theorem odd_shortcut (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

private theorem even_weight (n : ℕ) : weight (2*n)=1 := by
  unfold weight
  simp only [Nat.even_iff]
  split_ifs <;> omega

private theorem odd_weight (n : ℕ) : weight (2*n+1)=3 := by
  unfold weight
  simp only [Nat.even_iff]
  split_ifs <;> omega

private theorem power_even_gap (d : ℕ) :
    2*((1-(3:ℤ)^d)/2)=1-(3:ℤ)^d := by
  obtain ⟨k,h⟩ : Odd ((3:ℤ)^d) := (show Odd (3:ℤ) by decide).pow
  rw [h]
  omega

/-- A normalized gap transition is realized by choosing the next binary
    digit of the parameter or by interchanging the two balanced arms. -/
theorem refine_of_move {c : Cell} {p q : Gap} (rep : Represents c p) (step : Move p q) :
    ∃ cell, Refinement c cell ∧ Represents cell q := by
  cases step with
  | evenEven d a =>
    obtain ⟨b,bin,⟨x,hx⟩,⟨y,hy⟩,gap⟩ :=
      choose_parities rep (p:=0) (q:=0) (by decide) (by decide) (by omega)
    refine ⟨refineBit c b,.bit c bin,?_⟩
    simp only [refineBit,hx,hy,Nat.add_zero,even_shortcut,even_weight,one_mul,Represents]
    refine ⟨rep.1,rep.2.1,?_⟩
    rw [hx,hy] at gap
    push_cast at gap
    linarith only [gap]
  | oddOdd d a =>
    obtain ⟨b,bin,⟨x,hx⟩,⟨y,hy⟩,gap⟩ :=
      choose_parities rep (p:=1) (q:=1) (by decide) (by decide) (by omega)
    refine ⟨refineBit c b,.bit c bin,?_⟩
    simp only [refineBit,hx,hy,odd_shortcut,odd_weight,Represents]
    refine ⟨by rw [rep.1]; ring,(show Odd (3:ℕ) by decide).mul rep.2.1,?_⟩
    rw [hx,hy] at gap
    push_cast at gap ⊢
    linarith only [gap,power_even_gap d]
  | oddEven d a =>
    obtain ⟨b,bin,⟨x,hx⟩,⟨y,hy⟩,gap⟩ :=
      choose_parities rep (p:=1) (q:=0) (by decide) (by decide) (by omega)
    refine ⟨refineBit c b,.bit c bin,?_⟩
    simp only [refineBit,hx,hy,Nat.add_zero,odd_shortcut,even_shortcut,odd_weight,even_weight,one_mul,Represents]
    refine ⟨by rw [rep.1,pow_succ]; ring,rep.2.1,?_⟩
    rw [hx,hy] at gap
    push_cast at gap ⊢
    rw [pow_succ]
    linarith only [gap]
  | evenOdd d a =>
    obtain ⟨b,bin,⟨x,hx⟩,⟨y,hy⟩,gap⟩ :=
      choose_parities rep (p:=0) (q:=1) (by decide) (by decide) (by omega)
    refine ⟨refineBit c b,.bit c bin,?_⟩
    simp only [refineBit,hx,hy,Nat.add_zero,odd_shortcut,even_shortcut,odd_weight,even_weight,one_mul,Represents]
    refine ⟨by rw [rep.1,pow_succ]; ring,(show Odd (3:ℕ) by decide).mul rep.2.1,?_⟩
    rw [hx,hy] at gap
    push_cast at gap ⊢
    rw [pow_succ] at gap
    linarith only [gap,power_even_gap d]
  | swap a =>
    refine ⟨swap c,.swap c,?_⟩
    obtain ⟨weights,odd,gap⟩ := rep
    simp only [Represents,swap,pow_zero,one_mul] at weights gap ⊢
    exact ⟨weights.symm,weights.symm ▸ odd,by omega⟩

/-- Every finite gap path lifts to a finite refinement of the original
    binary residue, with any swaps interpreted as a change of orientation. -/
theorem refine_of_gap_path {c : Cell} {p q : Gap} (rep : Represents c p)
    (path : ReflTransGen Move p q) :
    ∃ cell, ReflTransGen Refinement c cell ∧ Represents cell q := by
  induction path with
  | refl => exact ⟨c,.refl,rep⟩
  | tail _ step ih =>
    obtain ⟨mid,refined,update⟩ := ih
    obtain ⟨cell,last,after⟩ := refine_of_move update step
    exact ⟨cell,.tail refined last,after⟩

open private shortcutStep_add_double from Collatz.Ledger.MixedResiduesMore

abbrev V (t : ℕ) := 566+3^22*t
abbrev W (t : ℕ) := 182+3^21*t

private def Tracks (f g : ℕ → ℕ) (j r : ℕ) (c : Cell) : Prop :=
  ∀ z, shortcutStep^[j] (f (r+2^j*z)) = c.left+c.leftSlope*z ∧
    shortcutStep^[j] (g (r+2^j*z)) = c.right+c.rightSlope*z

private def TracksPair (j r : ℕ) (c : Cell) : Prop := Tracks V W j r c ∨ Tracks W V j r c

private theorem coordinate_step (a s b z : ℕ) :
    shortcutStep (a+s*(b+2*z)) = shortcutStep (a+s*b)+weight (a+s*b)*s*z := by
  rw [show a+s*(b+2*z)=a+s*b+2*(s*z) by ring,shortcutStep_add_double,Nat.mul_assoc]
  rfl

private theorem tracks_bit {f g : ℕ → ℕ} {j r b : ℕ} {c : Cell} (tracks : Tracks f g j r c) :
    Tracks f g (j+1) (r+2^j*b) (refineBit c b) := by
  intro z
  have address : r+2^j*b+2^(j+1)*z = r+2^j*(b+2*z) := by rw [pow_succ]; ring
  constructor
  · rw [address,iterate_succ_apply',(tracks (b+2*z)).1,coordinate_step]; rfl
  · rw [address,iterate_succ_apply',(tracks (b+2*z)).2,coordinate_step]; rfl

private theorem tracks_swap {f g : ℕ → ℕ} {j r : ℕ} {c : Cell} (tracks : Tracks f g j r c) :
    Tracks g f j r (swap c) := fun z => (tracks z).symm

private theorem tracks_of_refinement {j r : ℕ} {c c' : Cell}
    (initial : TracksPair j r c) (path : ReflTransGen Refinement c c') :
    ∃ k u, TracksPair (j+k) (r+2^j*u) c' := by
  induction path with
  | refl => exact ⟨0,0,by simpa only [Nat.add_zero,Nat.mul_zero] using initial⟩
  | tail _ last ih =>
    obtain ⟨k,u,paired⟩ := ih
    cases last with
    | @bit b _ =>
      refine ⟨k+1,u+2^k*b,?_⟩
      rw [←Nat.add_assoc,show r+2^j*(u+2^k*b)=r+2^j*u+2^(j+k)*b by rw [pow_add]; ring]
      exact paired.elim (fun h => .inl (tracks_bit h)) (fun h => .inr (tracks_bit h))
    | swap =>
      exact ⟨k,u,paired.elim (fun h => .inr (tracks_swap h)) (fun h => .inl (tracks_swap h))⟩

private theorem slope_power (j n : ℕ) : ∃ k, shortcutSlope j n=3^k := by
  induction j generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨k,h⟩ := ih (shortcutStep n)
    rw [shortcutSlope,h]
    by_cases parity : Even n
    · exact ⟨k,by simp [parity]⟩
    · exact ⟨k+1,by simp [parity,pow_succ,Nat.mul_comm]⟩

private theorem affine_translate (j a s r z : ℕ) :
    shortcutStep^[j] (a+s*(r+2^j*z)) =
      shortcutStep^[j] (a+s*r) + shortcutSlope j (a+s*r)*s*z := by
  rw [show a+s*(r+2^j*z)=a+s*r+2^j*(s*z) by ring,shortcutIterate_add_pow,Nat.mul_assoc]

private theorem prefix_state (j r : ℕ) : ∃ c p, TracksPair j r c ∧ Represents c p := by
  obtain ⟨i,li⟩ := slope_power j (V r)
  obtain ⟨k,rk⟩ := slope_power j (W r)
  let c : Cell := ⟨shortcutStep^[j] (V r),shortcutStep^[j] (W r),3^(i+22),3^(k+21)⟩
  have tracked : Tracks V W j r c := by
    intro z
    constructor
    · exact (affine_translate j 566 (3^22) r z).trans (by dsimp only [c]; rw [li,pow_add])
    · exact (affine_translate j 182 (3^21) r z).trans (by dsimp only [c]; rw [rk,pow_add])
  by_cases order : k + 21 ≤ i + 22
  · let d := i+22-(k+21)
    refine ⟨c,(d,(c.left:ℤ)-3^d*c.right),.inl tracked,?_⟩
    change 3^(i+22)=(3:ℕ)^d*3^(k+21) ∧ Odd ((3:ℕ)^(k+21)) ∧ _
    exact ⟨by rw [←pow_add,show d+(k+21)=i+22 by dsimp [d]; omega],
      (show Odd (3:ℕ) by decide).pow,rfl⟩
  · let d := k+21-(i+22)
    refine ⟨swap c,(d,(c.right:ℤ)-3^d*c.left),.inr (tracks_swap tracked),?_⟩
    change 3^(k+21)=(3:ℕ)^d*3^(i+22) ∧ Odd ((3:ℕ)^(i+22)) ∧ _
    exact ⟨by rw [←pow_add,show d+(i+22)=k+21 by dsimp [d]; omega],
      (show Odd (3:ℕ) by decide).pow,rfl⟩

/-- Every binary progression contains a subprogression with a uniform
    direct shortcut merger of the actual V and W bridge contacts. -/
theorem every_binary_prefix_contains_merger (j r : ℕ) :
    ∃ k u, ∀ z, shortcutStep^[j+k] (V (r+2^j*u+2^(j+k)*z)) =
      shortcutStep^[j+k] (W (r+2^j*u+2^(j+k)*z)) := by
  obtain ⟨c,⟨d,g⟩,tracked,rep⟩ := prefix_state j r
  obtain ⟨cell,refined,zero⟩ := refine_of_gap_path rep
    (Row314GuardedMergerGapCompletion.completion_from_every_gap d g)
  obtain ⟨k,u,paired⟩ := tracks_of_refinement tracked refined
  obtain ⟨slope,_,gap⟩ := zero
  have slopes : cell.leftSlope=cell.rightSlope := by simpa using slope
  have endpoints : cell.left=cell.right := by
    simp only [pow_zero,one_mul] at gap
    exact_mod_cast Int.sub_eq_zero.mp gap
  refine ⟨k,u,fun z => ?_⟩
  rcases paired with vw|wv
  · rw [(vw z).1,(vw z).2,endpoints,slopes]
  · rw [(wv z).1,(wv z).2,endpoints,slopes]

/-- The merger produced inside a prefix also satisfies the exact affine
    slope test at the new residue. -/
theorem every_binary_prefix_has_direct_base (j r : ℕ) :
    ∃ k u, let t := r+2^j*u
      shortcutStep^[j+k] (V t)=shortcutStep^[j+k] (W t) ∧
        shortcutSlope (j+k) (V t)*3^22=shortcutSlope (j+k) (W t)*3^21 := by
  obtain ⟨k,u,chart⟩ := every_binary_prefix_contains_merger j r
  have zero := chart 0
  simp only [Nat.mul_zero,Nat.add_zero] at zero
  refine ⟨k,u,zero,?_⟩
  have one := chart 1
  rw [affine_translate (j+k) 566 (3^22) (r+2^j*u) 1,
      affine_translate (j+k) 182 (3^21) (r+2^j*u) 1,Nat.mul_one,Nat.mul_one,zero] at one
  exact Nat.add_left_cancel one

/-- Every binary prefix meets a cofinal uniformly merged progression in
    each prescribed odd-modulus class. -/
theorem merger_progression_in_odd_class (j r m a : ℕ) (odd : Odd m) :
    ∃ k w, w ≡ r [MOD 2^j] ∧ w ≡ a [MOD m] ∧
      ∀ z, shortcutStep^[j+k] (V (w+2^(j+k)*m*z)) =
        shortcutStep^[j+k] (W (w+2^(j+k)*m*z)) := by
  obtain ⟨k,u,chart⟩ := every_binary_prefix_contains_merger j r
  let b := r+2^j*u
  let n : ℕ := 2^(j+k)
  have cop : n.Coprime m := odd.coprime_two_left.pow_left _
  obtain ⟨s,hs,ha⟩ := Nat.chineseRemainder cop b a
  let w := s+n*m*b
  have addN : n*m*b ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr ⟨m*b,by ring⟩
  have addM : n*m*b ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr ⟨n*b,by ring⟩
  have wb : w ≡ b [MOD n] := by simpa only [w,Nat.add_zero] using hs.add addN
  have wa : w ≡ a [MOD m] := by simpa only [w,Nat.add_zero] using ha.add addM
  have wr : w ≡ r [MOD 2^j] := by
    apply (wb.of_dvd (pow_dvd_pow 2 (Nat.le_add_right j k))).trans
    exact Nat.add_mul_mod_self_left _ _ _
  have mpos : 0 < m := by obtain ⟨q,h⟩ := odd; omega
  have npos : 0 < n := Nat.pow_pos (by decide)
  have le : b≤w := (Nat.le_mul_of_pos_left _ (Nat.mul_pos npos mpos)).trans (Nat.le_add_left _ _)
  obtain ⟨q,eq⟩ := (Nat.modEq_iff_exists_eq_add le).mp wb.symm
  refine ⟨k,w,wr,wa,fun z => ?_⟩
  rw [show w+2^(j+k)*m*z=b+n*(q+m*z) by rw [eq]; dsimp only [n]; ring]
  exact chart (q+m*z)

#print axioms merger_progression_in_odd_class

#print axioms every_binary_prefix_contains_merger
#print axioms every_binary_prefix_has_direct_base

#print axioms refine_of_move
#print axioms refine_of_gap_path
end CollatzConjecture.Row314GuardedMergerPrefixLift
