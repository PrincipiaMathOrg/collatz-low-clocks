import Collatz.Community.Ledger.Row314HeavyEscape

/-! Relaxed terminal condition after the 64k-step height-one rise.

`Row314HeavyEscape.Pattern k c q` asks `2^(40k) ∣ 3^(64k+2)c-1`, i.e. the second arm ends with
40k halvings. Here the last condition is relaxed to

  `∃ i ≤ 40k, T^[i](3^(64k+2)c-1) ≤ 9·2^(62k)c`,

and the same two clocks still give `Entered (buyer q)` and `Persistent q 935 6561`.

* `of_pattern`: every `Pattern` is `Relaxed`.
* `iterate_le_of_count`: from `shortcutIterate_add_one_bounds`, an odd count `o` of the first `i`
  steps of `y` with `3^o·y + 3^i ≤ 2^i(B+1)` gives `T^[i] y ≤ B`.
* `of_count`: if the first `40k` steps of `3^(64k+2)c-1` have odd count `o` with `5o ≤ k`,
  the relaxed condition holds (uses `2·3^321 ≤ 2^510`).
* `of_dvd`: already `2^(40k-⌊k/2⌋) ∣ 3^(64k+2)c-1` suffices (uses `3^128 ≤ 2^203`, `3^64 ≤ 2^102`).
* `progression`, `many`: CRT with period `729·2^(40k-⌊k/2⌋)` gives, for each `k ≥ 2100`,
  `2^(k+⌊k/2⌋)` distinct `q`, each Hard and nevertheless Entered, against `2^k` in
  `Row314HeavyEscape.many`. -/

namespace CollatzConjecture.Row314HeavyRelaxed
open Function Row314HeavyWords Row314HeavyWindows Row314HeavyEscape
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 10000

/-- `Pattern` with the terminal congruence replaced by a terminal size bound reached within
`40k` steps of the second arm's value at clock `64k+6`. -/
def Relaxed (k c q : ℕ) : Prop :=
  2100 ≤ k ∧ c < 2^(41*k+10) ∧ 2^(64*k)*c = 104+729*q ∧
    ∃ i ≤ 40*k, shortcutStep^[i] (3^(64*k+2)*c-1) ≤ 9*(2^(62*k)*c)

def RelaxedEscape (q : ℕ) := ∃ k c, Relaxed k c q

theorem of_pattern {k c q : ℕ} (h : Pattern k c q) : Relaxed k c q := by
  obtain ⟨hk,hc,hx,t,ht⟩:=h
  refine ⟨hk,hc,hx,40*k,le_rfl,?_⟩
  rw [ht,halve]
  have e : 3^(64*k) ≤ 2^(102*k) := by
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (40*k))
  calc
    _ ≤ 3^(64*k+2)*c := by omega
    _ = 9*(3^(64*k)*c) := by rw [pow_add];ring
    _ ≤ 9*(2^(102*k)*c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e)
    _ = _ := by rw [show 102*k=40*k+62*k by omega,pow_add];ring

theorem relaxedEscape_of_escape {q : ℕ} (h : Escape q) : RelaxedEscape q := by
  obtain ⟨k,c,p⟩ := h
  exact ⟨k,c,of_pattern p⟩

theorem relaxed_persistent {k c q : ℕ} (h : Relaxed k c q) : Persistent q 935 6561 := by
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

theorem relaxed_paid {k c q : ℕ} (h : Relaxed k c q) : Entered (buyer q) := by
  obtain ⟨hk,_,hx,i,_,hi⟩:=h
  have cp : 0<c := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hx;omega)
  have x : lower q=3+2^(64*k)*c := by unfold lower;omega
  have y : upper q=2^(64*k)*(9*c)-1 := by
    unfold upper;rw [show 2^(64*k)*(9*c)=9*(2^(64*k)*c) by ring,hx];omega
  have ey : shortcutStep^[i+64*k] (upper q) = shortcutStep^[i] (3^(64*k+2)*c-1) := by
    rw [y,iterate_add_apply,(ascent _ _ (by positivity)).1,
      show 3^(64*k)*(9*c)=3^(64*k+2)*c by rw [pow_add];ring]
  have ex : shortcutStep^[64*k] (lower q) = 2+3^(32*k)*c := by
    rw [x,descent c (by omega)]
  have low : 2+3^(32*k)*c ≤ 9*(2^(62*k)*c) := by
    have e : 3^(32*k) ≤ 2^(62*k) := by
      rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
    have e' := Nat.mul_le_mul_right c e
    have pos : 0<2^(62*k)*c := by positivity
    omega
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
  refine ⟨64*k+6,(i+64*k)+6,?_⟩
  rw [iterate_add_apply,iterate_add_apply _ (i+64*k) 6,(shifts q).1,(shifts q).2]
  refine ⟨Monks.shortcut_iterate_pos (by unfold lower;omega) _,
    Monks.shortcut_iterate_pos (by unfold upper;omega) _,?_⟩
  rw [ex,ey]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (max_le low hi)) price

/-- The affine bound of `i` shortcut steps, read through their odd count. -/
theorem iterate_le_of_count {i y B : ℕ}
    (h : 3^(shortcutOddCount i y)*y + 3^i ≤ 2^i*(B+1)) : shortcutStep^[i] y ≤ B := by
  have b := (shortcutIterate_add_one_bounds i y).2
  rw [shortcutSlope_eq_three_pow] at b
  have c := Nat.le_of_mul_le_mul_left (b.trans h) (Nat.two_pow_pos i)
  omega

/-- A sparse odd count in the last `40k` steps suffices: `5o ≤ k`. -/
theorem of_count {k c q : ℕ} (hk : 2100 ≤ k) (hc : c < 2^(41*k+10))
    (hx : 2^(64*k)*c = 104+729*q)
    (few : 5*shortcutOddCount (40*k) (3^(64*k+2)*c-1) ≤ k) : Relaxed k c q := by
  refine ⟨hk,hc,hx,40*k,le_rfl,iterate_le_of_count ?_⟩
  have cp : 0<c := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hx;omega)
  have Yle : 3^(64*k+2)*c-1 ≤ 9*(3^(64*k)*c) := by
    have : 3^(64*k+2)*c = 9*(3^(64*k)*c) := by rw [pow_add];ring
    omega
  generalize shortcutOddCount (40*k) (3^(64*k+2)*c-1) = o at few ⊢
  generalize 3^(64*k+2)*c-1 = Y at Yle ⊢
  have key : 2*3^(o+64*k) ≤ 2^(102*k) := by
    have a : (2:ℕ)*3^321 ≤ 2^510 := by norm_num
    have c5 : 3^(5*o) ≤ 3^k := Nat.pow_le_pow_right (by decide) few
    have tk : 2^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have five : (2*3^(o+64*k))^5 ≤ (2^(102*k))^5 := by
      calc (2*3^(o+64*k))^5 = 2^5*(3^(5*o)*3^(320*k)) := by
            rw [mul_pow,← pow_mul,show (o+64*k)*5 = 5*o+320*k by ring,pow_add]
        _ ≤ 2^k*(3^k*3^(320*k)) := Nat.mul_le_mul tk (Nat.mul_le_mul_right _ c5)
        _ = 2^k*3^(321*k) := by rw [← pow_add,show k+320*k = 321*k by ring]
        _ = (2*3^321)^k := by rw [mul_pow,← pow_mul]
        _ ≤ (2^510)^k := Nat.pow_le_pow_left a k
        _ = (2^(102*k))^5 := by
            rw [← pow_mul,← pow_mul]
            congr 1
            ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp five
  have h1 : 3^o*Y ≤ 9*c*3^(o+64*k) := by
    calc
      _ ≤ 3^o*(9*(3^(64*k)*c)) := Nat.mul_le_mul_left _ Yle
      _ = _ := by rw [pow_add];ring
  have h2 : 2*(9*c*3^(o+64*k)) ≤ 9*c*2^(102*k) := by
    calc
      _ = 9*c*(2*3^(o+64*k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ key
  have h3 : 2*3^(40*k) ≤ 2^(102*k) := by
    have a : 3^(40*k) ≤ 2^(64*k) := by
      rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
    have b : 2^(64*k+1) ≤ 2^(102*k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at b
    omega
  have h4 : 2^(102*k) ≤ 9*c*2^(102*k) := Nat.le_mul_of_pos_left _ (by omega)
  have r : 2^(40*k)*(9*(2^(62*k)*c)+1) = 9*c*2^(102*k) + 2^(40*k) := by
    rw [show 102*k=40*k+62*k by omega,pow_add];ring
  rw [r]
  apply le_trans _ (Nat.le_add_right _ _)
  omega

/-- Divisibility by `2^(40k-⌊k/2⌋)` instead of `2^(40k)` already suffices. -/
theorem of_dvd {k c q : ℕ} (hk : 2100 ≤ k) (hc : c < 2^(41*k+10))
    (hx : 2^(64*k)*c = 104+729*q)
    (dy : 2^(40*k-k/2) ∣ 3^(64*k+2)*c-1) : Relaxed k c q := by
  obtain ⟨t,ht⟩ := dy
  refine ⟨hk,hc,hx,40*k-k/2,Nat.sub_le _ _,?_⟩
  rw [ht,halve]
  have e : 3^(64*k) ≤ 2^((40*k-k/2)+62*k) := by
    have s1 : 64*k = 128*(k/2) + 64*(k%2) := by omega
    have s2 : (40*k-k/2)+62*k = 203*(k/2) + 102*(k%2) := by omega
    have a : (3:ℕ)^128 ≤ 2^203 := by norm_num
    have b : (3:ℕ)^64 ≤ 2^102 := by norm_num
    rw [s1,s2,pow_add,pow_add,pow_mul,pow_mul,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left b _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (40*k-k/2))
  calc
    _ ≤ 3^(64*k+2)*c := by omega
    _ = 9*(3^(64*k)*c) := by rw [pow_add];ring
    _ ≤ 9*(2^((40*k-k/2)+62*k)*c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e)
    _ = _ := by rw [pow_add];ring

theorem progression {k : ℕ} (hk : 2100 ≤ k) :
    ∃ c₀, ∀ j < 2^(k+k/2), ∃ q, Relaxed k (c₀+729*2^(40*k-k/2)*j) q := by
  have c1 : Nat.Coprime (2^(64*k)) 729 := (show Nat.Coprime 2 729 by decide).pow_left _
  have c2 : Nat.Coprime (3^(64*k+2)) (2^(40*k-k/2)) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have c3 : Nat.Coprime 729 (2^(40*k-k/2)) := (show Nat.Coprime 729 2 by decide).pow_right _
  have gt : 1 < 2^(40*k-k/2) := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨u,_,hu⟩:=Nat.exists_mul_mod_eq_one_of_coprime c1 (by decide)
  obtain ⟨v,_,hv⟩:=Nat.exists_mul_mod_eq_one_of_coprime c2 gt
  let r := Nat.chineseRemainder c3 (u*104) v
  have small : r.val < 729*2^(40*k-k/2) :=
    Nat.chineseRemainder_lt_mul c3 (u*104) v (by decide) (by omega)
  refine ⟨r.val,?_⟩
  intro j hj
  let c := r.val+729*2^(40*k-k/2)*j
  have cle : c < 2^(41*k+10) := by
    calc
      c < 729*2^(40*k-k/2)*(j+1) := by unfold c;rw [Nat.mul_add,Nat.mul_one];omega
      _ ≤ 729*2^(40*k-k/2)*2^(k+k/2) := Nat.mul_le_mul_left _ hj
      _ ≤ 2^10*2^(40*k-k/2)*2^(k+k/2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  have e1 : c ≡ u*104 [MOD 729] := by
    apply Nat.ModEq.trans _ r.property.1
    show (r.val+729*2^(40*k-k/2)*j)%729=r.val%729
    rw [Nat.mul_assoc 729,Nat.add_mul_mod_self_left]
  have e2 : c ≡ v [MOD 2^(40*k-k/2)] := by
    apply Nat.ModEq.trans _ r.property.2
    show (r.val+729*2^(40*k-k/2)*j)%2^(40*k-k/2)=r.val%2^(40*k-k/2)
    rw [Nat.mul_comm 729,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have lo : 2^(64*k)*c % 729 = 104 := by
    have a : 2^(64*k)*u ≡ 1 [MOD 729] := hu
    have b := e1.mul_left (2^(64*k))
    rw [←Nat.mul_assoc] at b
    exact b.trans (a.mul_right 104)
  have hi : 3^(64*k+2)*c ≡ 1 [MOD 2^(40*k-k/2)] :=
    (e2.mul_left _).trans (by unfold Nat.ModEq;rw [hv,Nat.mod_eq_of_lt gt])
  have cp : 0<c := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at lo;contradiction)
  refine ⟨2^(64*k)*c/729,of_dvd hk cle ?_ ?_⟩
  · have e := Nat.mod_add_div (2^(64*k)*c) 729
    rw [lo] at e;exact e.symm
  · exact (Nat.modEq_iff_dvd' (show 1≤3^(64*k+2)*c by exact Nat.succ_le_of_lt (by positivity))).mp hi.symm

/-- `2^(k+⌊k/2⌋)` distinct Hard buyers per `k ≥ 2100`, all Entered (compare `Row314HeavyEscape.many`,
which gives `2^k`). -/
theorem many {k : ℕ} (hk : 2100≤k) :
    ∃ f : ℕ → ℕ, Set.InjOn f (Set.Iio (2^(k+k/2))) ∧
    ∀ j < 2^(k+k/2), RelaxedEscape (f j) ∧ Hard (f j) ∧ Entered (buyer (f j)) := by
  obtain ⟨c₀,h⟩:=progression hk
  choose! f hf using h
  refine ⟨f,?_,fun j hj => ⟨⟨k,_,hf j hj⟩,Or.inr (relaxed_persistent (hf j hj)),
    relaxed_paid (hf j hj)⟩⟩
  intro i hi j hj eq
  have a := (hf i hi).2.2.1
  have b := (hf j hj).2.2.1
  rw [eq] at a
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<729*2^(40*k-k/2))
    (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) (a.trans b.symm)))

#print axioms of_pattern
#print axioms relaxed_persistent
#print axioms relaxed_paid
#print axioms iterate_le_of_count
#print axioms of_count
#print axioms of_dvd
#print axioms progression
#print axioms many
end CollatzConjecture.Row314HeavyRelaxed
