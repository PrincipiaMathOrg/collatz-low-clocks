import Collatz.Community.Ledger.TriplingLowerFirstEvenFour

/-! The entire fourth-clock row has paid ordinary neighbours on both sides.
For an odd middle value, the adjacent free phase identifies it with one of them. -/
namespace CollatzConjecture.TriplingLowerFirstFourthClock
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open Function
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

/-- An odd site's label agrees with at least one of its two adjacent odd-run grades. -/
theorem of_neighbours {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x)) {w : ℕ}
    (odd : Odd w) (left : P ((w-1)/2) ↔ P 1) (right : P (2*w+1) ↔ P 1) : P w ↔ P 1 := by
  obtain ⟨s,hs⟩:=odd
  have low : (w-1)/2=s := by omega
  rw [low] at left
  obtain ⟨g,d,shape,od⟩:=adaptive_exists_odd_part (s+1) (by omega)
  have dp : 0<d := by obtain ⟨a,ha⟩:=od;omega
  let z:=3^g*d
  have lo := label hp (adaptive_odd_shift g d dp)
  have mi := label hp (adaptive_odd_shift (g+1) d dp)
  have hi := label hp (adaptive_odd_shift (g+1+1) d dp)
  have a : 2^g*d-1=s := by rw [←shape];omega
  have b : 2^(g+1)*d-1=w := by rw [pow_succ',Nat.mul_assoc,←shape];omega
  have c : 2^(g+1+1)*d-1=2*w+1 := by rw [pow_succ',pow_succ',Nat.mul_assoc,Nat.mul_assoc,←shape];omega
  rw [a] at lo;rw [b,pow_succ',Nat.mul_assoc] at mi
  rw [c,pow_succ',pow_succ',Nat.mul_assoc,Nat.mul_assoc] at hi
  change P s ↔ P (z-1) at lo
  change P w ↔ P (3*z-1) at mi
  change P (2*w+1) ↔ P (3*(3*z)-1) at hi
  have oz : Odd z := (Odd.pow (by decide : Odd (3:ℕ))).mul od
  obtain ⟨e,he⟩:=oz
  by_cases q : z%4=3
  · exact mi.trans ((adaptive_free_phase hp q).symm.trans (lo.symm.trans left))
  · have t : (3*z)%4=3 := by omega
    exact mi.trans ((adaptive_free_phase hp t).trans (hi.symm.trans right))

private theorem stable {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)

private theorem sibling {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {u B m w : ℕ} (vp : 0<u)
    (parent : 2048*(2^40*u)=81*B+509) (inner : 3^29*u=1+4*m)
    (clock : 9*m=1+16*w) (wo : Odd w) (below : TriplingAgreementBelowWith W P B) :
    P (2*w+1) ↔ P 1 := by
  have fee : 38*(2^29*u-1)<B := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 38 (Nat.sub_le _ _))
    linarith only [parent,vp]
  have paid:=TriplingInitialInterval38.initial_interval hp hw below
    (show 0<2^29*u-1 by clear * -vp;omega) (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have d:=stable hp 29 (2^29*u-1)
  rw [adaptive_odd_shift 29 u vp,inner,show 1+4*m-1=2^2*m by clear * -m;omega] at d
  have h:=stable hp 2 (2^2*m)
  rw [shortcutFork_halvings] at h
  let t:=m/32
  have rep : m=9+32*t := by obtain ⟨b,hb⟩:=wo;dsimp [t];clear * -clock hb;omega
  clear_value t
  have wr : 2*w+1=11+2^2*(9*t) := by linarith only [clock,rep]
  have ml : shortcutStep^[5] m=26+81*t := by
    rw [show m=9+2^5*t from rep,shortcutIterate_add_pow,show shortcutStep^[5] 9=26 by decide,
        show shortcutSlope 5 9=81 by decide]
  have wl : shortcutStep^[2] (2*w+1)=26+81*t := by
    rw [wr,shortcutIterate_add_pow,show shortcutStep^[2] 11=26 by decide,
        show shortcutSlope 2 11=9 by decide];ring
  have one:=stable hp 5 m
  have two:=stable hp 2 (2*w+1)
  rw [ml] at one
  rw [wl] at two
  exact two.trans (one.symm.trans (h.symm.trans (d.symm.trans paid)))

private abbrev donor (n : ℕ) := 6064453664891519+2^54*n

private theorem block (a b n r x p : ℕ) (base : shortcutStep^[9] r=x) (slope : shortcutSlope 9 r=p) :
    shortcutStep^[9] (r+512*(a+b*n))=x+p*(a+b*n) := by
  simpa only [show (2:ℕ)^9=512 by decide,base,slope] using shortcutIterate_add_pow 9 r (a+b*n)

private theorem visit (n : ℕ) : shortcutStep^[54] (donor n)=50528579160071945+150094635296999121*n := by
  have h0 : shortcutStep^[9] (donor n)=77712657217486841+230844665274826752*n := by
    rw [show (donor n)=127+512*(11844636064241+35184372088832*n) by unfold donor;ring,
      block 11844636064241 35184372088832 n 127 1640 6561 (by decide) (by decide)];ring
  have h1 : shortcutStep^[9] (77712657217486841+230844665274826752*n)=110649467014742009+328683126924509184*n := by
    rw [show (77712657217486841+230844665274826752*n)=505+512*(151782533627903+450868486864896*n) by ring,
      block 151782533627903 450868486864896 n 505 722 729 (by decide) (by decide)];ring
  have h2 : shortcutStep^[9] (110649467014742009+328683126924509184*n)=157545823151849465+467988280328060928*n := by
    rw [show (110649467014742009+328683126924509184*n)=505+512*(216112240263167+641959232274432*n) by ring,
      block 216112240263167 641959232274432 n 505 722 729 (by decide) (by decide)];ring
  have h3 : shortcutStep^[9] (157545823151849465+467988280328060928*n)=224318173979879417+666334875701477376*n := by
    rw [show (157545823151849465+467988280328060928*n)=505+512*(307706685843455+914039610015744*n) by ring,
      block 307706685843455 914039610015744 n 505 722 729 (by decide) (by decide)];ring
  have h4 : shortcutStep^[9] (224318173979879417+666334875701477376*n)=319390525061195501+948746336692142592*n := by
    rw [show (224318173979879417+666334875701477376*n)=505+512*(438121433554451+1301435304104448*n) by ring,
      block 438121433554451 1301435304104448 n 505 722 729 (by decide) (by decide)];ring
  have h5 : shortcutStep^[9] (319390525061195501+948746336692142592*n)=50528579160071945+150094635296999121*n := by
    rw [show (319390525061195501+948746336692142592*n)=237+512*(623809619260147+1853020188851841*n) by ring,
      block 623809619260147 1853020188851841 n 237 38 81 (by decide) (by decide)];ring
  rw [show 54=9+(9+(9+(9+(9+9)))) by decide]
  simp only [iterate_add_apply,h0,h1,h2,h3,h4,h5]

/-- Every admitted fourth-clock parent pays its middle label. The inverse
visitor reaches the lower neighbouring grade after 54 ordinary steps. -/
theorem paid_of_admission {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {u B m w : ℕ}
    (admitted : B%3=1) (parent : 2048*(2^40*u)=81*B+509)
    (inner : 3^29*u=1+4*m) (fourth : 9*m=1+16*w) (odd : Odd w)
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  obtain ⟨s,hs⟩:=odd
  have pm : 2^51*u ≡ 2^51*10471 [MOD 243] := by
    have ba : B=1+3*(B/3) := by clear * -admitted;omega
    have he : 2^51*u=590+243*(B/3) := by linarith only [parent,ba]
    change _%243=_%243
    rw [he,Nat.add_mul_mod_self_left];decide
  have dm : 3^31*u ≡ 3^31*10471 [MOD 128] := by
    have eq : 3^31*u=77+128*s := by linarith only [inner,fourth,hs]
    change _%128=_%128
    rw [eq,Nat.add_mul_mod_self_left];decide
  have c:=Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 243 (2^51)=1) pm
  have d:=Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 128 (3^31)=1) dm
  have rep:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 243 128)).mp ⟨c,d⟩
  change u%31104=10471 at rep
  let n:=u/31104
  have eq_u : u=10471+31104*n := by dsimp [n];clear * -rep;omega
  clear_value n
  have bc : B=291093775914792979+864691128455135232*n := by linarith only [parent,eq_u]
  have wc : w=101057158320143891+300189270593998242*n := by linarith only [inner,fourth,eq_u]
  have right:=sibling hp hw (by rw [eq_u];positivity) parent inner fourth ⟨s,hs⟩ below
  have fee : 38*donor n<B := by rw [bc];unfold donor;clear * -n;omega
  have paid:=TriplingInitialInterval38.initial_interval hp hw below
    (show 0<donor n by unfold donor;positivity)
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have lo:=(label hp (visit n)).symm.trans paid
  have ll : (w-1)/2=50528579160071945+150094635296999121*n := by rw [wc];clear * -n;omega
  exact of_neighbours hp ⟨s,hs⟩ (ll ▸ lo) right

/-- Application to the deep charged physical progression. -/
theorem paid {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {u B m w j : ℕ}
    (physical : u=935833603+1549681956*j) (parent : 2048*(2^40*u)=81*B+509)
    (inner : 3^29*u=1+4*m) (fourth : 9*m=1+16*w) (odd : Odd w)
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  have id : B=26016172010812275849235+43081154812249267765248*j := by linarith only [physical,parent]
  exact paid_of_admission hp hw (by rw [id];clear * -j;omega) parent inner fourth odd below

#print axioms of_neighbours
#print axioms paid_of_admission
#print axioms paid
end CollatzConjecture.TriplingLowerFirstFourthClock
