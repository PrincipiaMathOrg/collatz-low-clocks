import Collatz.Community.Ledger.Row314HeavyWindows

namespace CollatzConjecture.Row314HeavyEscape
open Function Row314HeavyWords Row314HeavyWindows
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 10000

theorem ascent (d c : ℕ) (pos : 0<c) :
    shortcutStep^[d] (2^d*c-1) = 3^d*c-1 ∧
    ∀ t, min t d ≤ shortcutOddCount t (2^d*c-1) := by
  induction d generalizing c with
  | zero => simp
  | succ d ih =>
    have p : 0<2^d*c := by positivity
    have odd : ¬Even (2^(d+1)*c-1) := by
      rw [Nat.even_iff,pow_succ',Nat.mul_assoc];omega
    have eq : shortcutStep (2^(d+1)*c-1)=2^d*(3*c)-1 := by
      rw [shortcutStep,ite_eq_right odd,pow_succ',Nat.mul_assoc,
        show 2^d*(3*c) = 3*(2^d*c) by ring];omega
    obtain ⟨val,ct⟩ := ih (3*c) (by omega)
    constructor
    · rw [iterate_succ_apply,eq,val,pow_succ,Nat.mul_assoc]
    rintro (_|t)
    · simp
    rw [shortcutOddCount,eq]
    simp only [odd,ite_false]
    have := ct t
    omega

theorem halve (m t : ℕ) : shortcutStep^[m] (2^m*t) = t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : shortcutStep (2^(m+1)*t)=2^m*t := by
      rw [pow_succ',Nat.mul_assoc,shortcutStep,ite_eq_left (even_two_mul _)]
      omega
    rw [iterate_succ_apply,h,ih]

theorem descent {k : ℕ} (co : ℕ) (kp : 1≤k) :
    shortcutStep^[64*k] (3+2^(64*k)*co)=2+3^(32*k)*co := by
  have a : shortcutStep^[64] 3=2 := by decide +kernel
  have b : shortcutStep^[64] 2=2 := by decide +kernel
  have c : shortcutSlope 64 3=3^32 := by decide +kernel
  have d : shortcutSlope 64 2=3^32 := by decide +kernel
  induction k,kp using Nat.le_induction generalizing co with
  | base => rw [Nat.mul_one,Nat.mul_one,shortcutIterate_add_pow,a,c]
  | succ k kp ih =>
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (64*k) 64,pow_add (2:ℕ),
        Nat.mul_comm ((2:ℕ)^64),Nat.mul_assoc,iterate_add_apply,ih,
        show 3^(32*k)*(2^64*co) = (2:ℕ)^64*(3^(32*k)*co) by ring,
        shortcutIterate_add_pow,b,d,Nat.mul_add 32,Nat.mul_one,pow_add]
    ring

def Pattern (k c q : ℕ) : Prop :=
  2100 ≤ k ∧ c < 2^(41*k+10) ∧ 2^(64*k)*c = 104+729*q ∧
    2^(40*k) ∣ 3^(64*k+2)*c-1

def Escape (q : ℕ) := ∃ k c, Pattern k c q

theorem persistent {k c q : ℕ} (h : Pattern k c q) : Persistent q 935 6561 := by
  obtain ⟨hk,hc,hx,_⟩:=h
  have cp : 0<c := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hx;omega)
  have top : buyer q < 2^(105*k+10) := by
    calc
      _ < 2^(64*k)*c := by unfold buyer;omega
      _ < 2^(64*k)*2^(41*k+10) := Nat.mul_lt_mul_of_pos_left hc (by positivity)
      _ = _ := by rw [←pow_add];congr 1;omega
  intro n hn room
  have size : 35*n<105*k+10 := by
    by_contra! rev
    exact top.not_ge ((Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) rev).trans room)
  have eq : 935+6561*q=2^(64*k)*(9*c)-1 := by
    rw [show 2^(64*k)*(9*c)=9*(2^(64*k)*c) by ring,hx];omega
  rw [eq]
  apply lt_of_lt_of_le _ ((ascent _ _ (by positivity)).2 _)
  unfold length;omega

theorem paid {k c q : ℕ} (h : Pattern k c q) : Entered (buyer q) := by
  obtain ⟨hk,_,hx,dy⟩:=h
  have cp : 0<c := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hx;omega)
  obtain ⟨t,ht⟩:=dy
  have x : lower q=3+2^(64*k)*c := by unfold lower;omega
  have y : upper q=2^(64*k)*(9*c)-1 := by
    unfold upper;rw [show 2^(64*k)*(9*c)=9*(2^(64*k)*c) by ring,hx];omega
  have ey : shortcutStep^[40*k+64*k] (upper q) = t := by
    rw [y,iterate_add_apply,(ascent _ _ (by positivity)).1,
      show 3^(64*k)*(9*c)=3^(64*k+2)*c by rw [pow_add];ring,ht,halve]
  have ex : shortcutStep^[64*k] (lower q) = 2+3^(32*k)*c := by
    rw [x,descent c (by omega)]
  have low : 2+3^(32*k)*c ≤ 9*(2^(62*k)*c) := by
    have e : 3^(32*k) ≤ 2^(62*k) := by
      rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
    have e' := Nat.mul_le_mul_right c e
    have pos : 0<2^(62*k)*c := by positivity
    omega
  have high : t ≤ 9*(2^(62*k)*c) := by
    have e : 3^(64*k) ≤ 2^(102*k) := by
      rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (40*k))
    calc
      _ ≤ 3^(64*k+2)*c := by omega
      _ = 9*(3^(64*k)*c) := by rw [pow_add];ring
      _ ≤ 9*(2^(102*k)*c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e)
      _ = _ := by rw [show 102*k=40*k+62*k by omega,pow_add];ring
  have margin : bound*9*2 < 2^(2*k) := by
    exact lt_of_lt_of_le (by unfold bound;decide +kernel : bound*9*2 < 2^4200)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have price : bound*(9*(2^(62*k)*c)) < buyer q := by
    have twice : 2*(bound*(9*(2^(62*k)*c))) < 2^(64*k)*c := by
      calc
        _ = bound*9*2*(2^(62*k)*c) := by ring
        _ < 2^(2*k)*(2^(62*k)*c) := Nat.mul_lt_mul_of_pos_right margin (by positivity)
        _ = _ := by rw [←Nat.mul_assoc,←pow_add];congr 2;omega
    unfold buyer;omega
  refine ⟨64*k+6,(40*k+64*k)+6,?_⟩
  rw [iterate_add_apply,iterate_add_apply _ (40*k+64*k) 6,(shifts q).1,(shifts q).2]
  refine ⟨Monks.shortcut_iterate_pos (by unfold lower;omega) _,
    Monks.shortcut_iterate_pos (by unfold upper;omega) _,?_⟩
  rw [ex,ey]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (max_le low high)) price

theorem progression {k : ℕ} (hk : 2100 ≤ k) :
    ∃ c₀, ∀ j < 2^k, ∃ q, Pattern k (c₀+729*2^(40*k)*j) q := by
  have c1 : Nat.Coprime (2^(64*k)) 729 := (show Nat.Coprime 2 729 by decide).pow_left _
  have c2 : Nat.Coprime (3^(64*k+2)) (2^(40*k)) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have c3 : Nat.Coprime 729 (2^(40*k)) := (show Nat.Coprime 729 2 by decide).pow_right _
  have gt : 1 < 2^(40*k) := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨u,_,hu⟩:=Nat.exists_mul_mod_eq_one_of_coprime c1 (by decide)
  obtain ⟨v,_,hv⟩:=Nat.exists_mul_mod_eq_one_of_coprime c2 gt
  let r := Nat.chineseRemainder c3 (u*104) v
  have small : r.val < 729*2^(40*k) :=
    Nat.chineseRemainder_lt_mul c3 (u*104) v (by decide) (by omega)
  refine ⟨r.val,?_⟩
  intro j hj
  let c := r.val+729*2^(40*k)*j
  have cle : c < 2^(41*k+10) := by
    calc
      c < 729*2^(40*k)*(j+1) := by unfold c;rw [Nat.mul_add,Nat.mul_one];omega
      _ ≤ 729*2^(40*k)*2^k := Nat.mul_le_mul_left _ hj
      _ ≤ 2^10*2^(40*k)*2^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  have e1 : c ≡ u*104 [MOD 729] := by
    apply Nat.ModEq.trans _ r.property.1
    show (r.val+729*2^(40*k)*j)%729=r.val%729
    rw [Nat.mul_assoc 729,Nat.add_mul_mod_self_left]
  have e2 : c ≡ v [MOD 2^(40*k)] := by
    apply Nat.ModEq.trans _ r.property.2
    show (r.val+729*2^(40*k)*j)%2^(40*k)=r.val%2^(40*k)
    rw [Nat.mul_comm 729,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have lo : 2^(64*k)*c % 729 = 104 := by
    have a : 2^(64*k)*u ≡ 1 [MOD 729] := hu
    have b := e1.mul_left (2^(64*k))
    rw [←Nat.mul_assoc] at b
    exact b.trans (a.mul_right 104)
  have hi : 3^(64*k+2)*c ≡ 1 [MOD 2^(40*k)] :=
    (e2.mul_left _).trans (by unfold Nat.ModEq;rw [hv,Nat.mod_eq_of_lt gt])
  have cp : 0<c := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at lo;contradiction)
  refine ⟨2^(64*k)*c/729,hk,cle,?_,?_⟩
  · change 2^(64*k)*c=_
    have e := Nat.mod_add_div (2^(64*k)*c) 729
    rw [lo] at e;exact e.symm
  · exact (Nat.modEq_iff_dvd' (show 1≤3^(64*k+2)*c by exact Nat.succ_le_of_lt (by positivity))).mp hi.symm

theorem many {k : ℕ} (hk : 2100≤k) :
    ∃ f : ℕ → ℕ, Set.InjOn f (Set.Iio (2^k)) ∧
    ∀ j < 2^k, Escape (f j) ∧ Hard (f j) ∧ Entered (buyer (f j)) := by
  obtain ⟨c₀,h⟩:=progression hk
  choose! f hf using h
  refine ⟨f,?_,fun j hj => ⟨⟨k,_,hf j hj⟩,Or.inr (persistent (hf j hj)),paid (hf j hj)⟩⟩
  intro i hi j hj eq
  have a := (hf i hi).2.2.1
  have b := (hf j hj).2.2.1
  rw [eq] at a
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<729*2^(40*k))
    (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) (a.trans b.symm)))

#print axioms persistent
#print axioms paid
#print axioms progression
#print axioms many
end CollatzConjecture.Row314HeavyEscape
