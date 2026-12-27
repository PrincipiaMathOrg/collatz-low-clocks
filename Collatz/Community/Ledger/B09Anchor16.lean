import Collatz.Community.Ledger.B09RankInterval
import Collatz.Community.Ledger.B09OddPrice

/-! A short endpoint at W/16 with only a single sparse extra progression. -/
namespace CollatzConjecture.B09Anchor16
open AdjacentSmoothTransport B09BottomDescent B09RankInterval
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 8000

def cut (W : ℕ) := W/16+2
def Spike (P : ℕ → Prop) (W : ℕ) :=
  ∀ z, W=12*z+2 → z%8=5 → (P (3*z) ↔ P z)

def Flat (W n : ℕ) := ∀ (P : ℕ → Prop), (∀ a, P a ↔ P (shortcutStep a)) →
  (P W ↔ P (3*W-1)) → Through P (cut W) → Spike P W → (P n ↔ P 1)

def Equal (W : ℕ) := ∀ (P : ℕ → Prop), (∀ a, P a ↔ P (shortcutStep a)) →
  (P W ↔ P (3*W-1)) → (P (W-1) ↔ P W)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t
/-- One preimage serves both binary progressions, with no earlier Q. -/
theorem preimage {j W : ℕ} (eq : W=48341+59049*j)
    (r : W%16=8 ∨ W%32=4) :
    P W ↔ P (3*(2829+3456*j)) := by
  rcases r with h|h
  · obtain ⟨i,e⟩ : ∃ i, j=11+16*i := ⟨j/16,by omega⟩
    rw [show W=697880+2^4*59049*i by norm_num;omega,
        show 3*(2829+3456*j)=122535+2^11*81*i by norm_num;omega,
        nf inv 4 697880 59049 130853 177147 i (by decide +kernel),
        nf inv 11 122535 81 130853 177147 i (by decide +kernel)]
  · obtain ⟨i,e⟩ : ∃ i, j=23+32*i := ⟨j/32,by omega⟩
    rw [show W=1406468+2^5*59049*i by norm_num;omega,
        show 3*(2829+3456*j)=246951+2^12*81*i by norm_num;omega,
        nf inv 5 1406468 59049 395570 531441 i (by decide +kernel),
        nf inv 12 246951 81 395570 531441 i (by decide +kernel)]

theorem small {W n : ℕ} (t : Through P (cut W)) (p : 0 < n)
    (cost : 12*n ≤ W+16 ∨ (n%3=1 ∧ 32*n ≤ 3*W+32) ∨
      (n%3=2 ∧ 8*n ≤ W+8)) : P n ↔ P 1 := by
  unfold cut at t
  rcases cost with a|⟨a,b⟩|⟨a,b⟩
  · exact B09RankInterval.interval inv t p (Or.inl (by omega))
  · exact B09RankInterval.interval inv t p (Or.inr ⟨a,by omega⟩)
  · refine (odd_label inv (x:=(2*n-1)/3) (y:=n) (by omega) (by omega)).symm.trans ?_
    exact B09RankInterval.interval inv t (by omega) (Or.inl (by omega))

/- The split is adapted from C9's B09SixPair.six, keeping the trit of the small arm. -/
omit inv in
theorem sparse {W : ℕ} (big : 1000 ≤ W) (tr : W%3=2) (r : W%8=6) :
    Equal W ∨ Flat W (W-1) := by
  obtain ⟨s,e⟩ : ∃ s, W=4*s+2 := ⟨W/4,by omega⟩
  have left (P : ℕ → Prop) (inv : ∀ a, P a ↔ P (shortcutStep a)) : P (W-1) ↔ P s := by
    rw [odd_label inv (x:=W-1) (y:=2*(3*s+1)) (by omega) (by omega), double_label inv,
        show 3*s+1=2*((3*s+1)/2) by omega,double_label inv]
    exact (odd_label inv (by omega) (by omega)).symm
  have right (P : ℕ → Prop) (inv : ∀ a, P a ↔ P (shortcutStep a)) : P W ↔ P (2*s+1) := by
    rw [show W=2*(2*s+1) by omega,double_label inv]
  rcases show s%8=1 ∨ s%16=11 ∨ s%16=3 ∨ s%8=5 ∨ s%8=7 by omega with h|h|h|h|h
  · obtain ⟨t,ht⟩ : ∃ t, s=1+8*t := ⟨s/8,by omega⟩
    left
    intro P inv _
    rw [left P inv,right P inv,show 2*s+1=3+2^4*1*t by norm_num;omega,
        show s=1+2^3*1*t by norm_num;omega,
        nf inv 3 1 1 2 9 t (by decide +kernel),nf inv 4 3 1 2 9 t (by decide +kernel)]
  · obtain ⟨t,ht⟩ : ∃ t, s=11+16*t := ⟨s/16,by omega⟩
    left
    intro P inv _
    rw [left P inv,right P inv,show 2*s+1=23+2^5*1*t by norm_num;omega,
        show s=11+2^4*1*t by norm_num;omega,
        nf inv 4 11 1 20 27 t (by decide +kernel),nf inv 5 23 1 20 27 t (by decide +kernel)]
  · obtain ⟨t,ht⟩ : ∃ t, s=3+16*t := ⟨s/16,by omega⟩
    right
    intro P inv _ base _
    rw [left P inv,show s=3+2^4*1*t by norm_num;omega,
        nf inv 4 3 1 2 9 t (by decide +kernel)]
    refine (odd_label inv (x:=1+6*t) (by omega) (by omega)).symm.trans ?_
    exact small inv base (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩))
  · obtain ⟨t,ht⟩ : ∃ t, s=5+8*t := ⟨s/8,by omega⟩
    right
    intro P inv _ base _
    rw [left P inv,show s=5+2^3*1*t by norm_num;omega,
        nf inv 3 5 1 2 3 t (by decide +kernel)]
    exact small inv base (by omega) (Or.inr (Or.inr ⟨by omega,by omega⟩))
  · right
    intro P inv _ t spike
    let z := s/3
    have hz : s=3*z ∧ z%8=5 := by unfold z;omega
    rw [left P inv,hz.1,spike z (by omega) hz.2]
    exact small inv t (by omega) (Or.inl (by omega))

/- Two automatic residues of C9's B09PointPair.linked. -/
omit inv in
theorem linked {W : ℕ} (big : 1000 ≤ W) (b : W%8=2 ∨ W%16=12) : Equal W := by
  intro P inv swap
  refine Iff.trans ?_ swap.symm
  have pair {u : ℕ} (ok : u%4=3) : P (u-1) ↔ P (3*u-1) := by
    have eq : shortcutStep (shortcutStep (3*u-1))=shortcutStep (shortcutStep (u-1)) := by
      simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
    exact ((inv _).trans (inv _)).trans
      ((iff_of_eq (congrArg P eq.symm)).trans ((inv _).trans (inv _)).symm)
  rcases b with b|b
  · obtain ⟨q,rfl,h⟩ : ∃ q, W=2^1*q ∧ q%4=1 := ⟨W/2,by omega⟩
    rw [show 3*(2^1*q)=2^1*(3*q) by ring,shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul_sub_one inv,mul_left_comm (3^1) 3]
    exact pair (by omega)
  · obtain ⟨q,rfl,h⟩ : ∃ q, W=2^2*q ∧ q%4=3 := ⟨W/4,by omega⟩
    rw [show 3*(2^2*q)=2^2*(3*q) by ring,shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul_sub_one inv,mul_left_comm (3^2) 3]
    exact pair (by omega)



omit inv in
theorem anchor {j W : ℕ} (eq : W=48341+59049*j) :
    Equal W ∨ Flat W (W-1) ∨ Flat W W := by
  have big : 1000 ≤ W := by omega
  have tr : W%3=2 := by omega
  by_cases easy : W%8=2 ∨ W%16=12
  · exact Or.inl (linked big easy)
  by_cases odd : W%2=1
  · by_cases bit : W%8=1
    · refine Or.inr (Or.inl ?_)
      intro P inv _ t _
      clear eq easy odd
      rw [show W-1=2^3*(W/8) by clear * - bit;omega,shortcutLabel_two_pow_mul inv]
      exact small inv t (by omega) (Or.inr (Or.inr ⟨by omega,by omega⟩))
    exact Or.inl (fun P inv swap => B09OddPrice.immediate inv swap (by clear * - odd bit;omega))
  by_cases six : W%8=6
  · exact (sparse big tr six).imp id Or.inl
  refine Or.inr (Or.inr ?_)
  intro P inv _ t _
  by_cases bit : W%16=8 ∨ W%32=4
  · clear easy six odd
    rw [preimage inv eq bit, t (2829+3456*j) (by omega) (by unfold cut;omega)]
    exact small inv t (by omega) (Or.inl (by omega))
  by_cases zero : W%16=0
  · clear eq easy six odd bit
    rw [show W=2^4*(W/16) by clear * - zero;omega,shortcutLabel_two_pow_mul inv]
    exact small inv t (by omega) (Or.inl (by omega))
  clear eq
  have rem : W%32=20 := by clear * - easy six odd bit zero;omega
  clear easy six odd bit zero
  let n := (3*W+4)/32
  have rel : 32*n=3*W+4 := by unfold n;omega
  rw [show W=2^2*(W/4) by norm_num;omega,shortcutLabel_two_pow_mul inv,
    odd_label inv (x:=W/4) (y:=2^2*n) (by omega) (by norm_num;omega),
    shortcutLabel_two_pow_mul inv]
  exact small inv t (by omega) (Or.inr (Or.inr ⟨by omega,by omega⟩))

#print axioms preimage
#print axioms sparse
#print axioms anchor
end CollatzConjecture.B09Anchor16
