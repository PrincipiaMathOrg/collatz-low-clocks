import Collatz.Community.Ledger.B09Reentry

/-! A known neighbor after a signed expansion at four entrance depths. -/
namespace CollatzConjecture.B09OneContraction
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


private theorem advance (m a : ℕ) (ha : 5≤a) :
    P (8^m*a-5) ↔ P (9^m*a-5) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Nat.mul_assoc,pow_succ,Nat.mul_assoc]
    refine Iff.trans ?_ (ih (9*a) (by omega))
    have hp : 0<8^m*a := by
      have : 0<a := by omega
      positivity
    obtain ⟨x,hx⟩ : ∃ x, 8^m*a=x+1 := ⟨8^m*a-1,by omega⟩
    rw [show 8^m*(9*a)=9*(8^m*a) by ring,hx,
      show 8*(x+1)-5=3+2^3*1*x by omega,
      nf inv 3 3 1 4 9 x (by decide +kernel),
      show 9*(x+1)-5=4+9*x by omega]

omit inv in
private theorem index {A B C j R : ℕ} (J : ℕ) (eq : A*R=B*j+C)
    (cop : Nat.Coprime A B) (div : A ∣ B*J+C) (lt : J<A) :
    ∃ n, j=J+A*n := by
  have h : A ∣ B*j+C := ⟨R,eq.symm⟩
  have e : B*j ≡ B*J [MOD A] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl C)
    ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr div).symm)
  have he : j ≡ J [MOD A] := Nat.ModEq.cancel_left_of_coprime cop e
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt lt] at he
  exact ⟨j/A,by rw [←he]; exact (Nat.mod_add_div j A).symm⟩

private theorem level2 {j q g R : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^2*q) (run : 3^(2+1)*q+1=8*g)
    (entry : 9*g+25=2^35*R) : P (3^21*R-5) ↔ P 1 := by
  have h : 1099511627776*R=14348907*j+11747699 := by
    norm_num at scale run entry
    linarith only [scale,run,entry]
  obtain ⟨n,rfl⟩ := index 450773647591 h
    (((show Nat.Coprime 2 3 by decide).pow_left 40).pow_right 15 : Nat.Coprime 1099511627776 14348907) (by decide +kernel) (by decide)
  clear scale run entry
  have hr : R=5882711+14348907*n := by linarith only [h]
  clear h
  rw [hr]
  clear * - n paid inv
  rw [show 3^21*(5882711+14348907*n)-5=61535234851173328+150094635296999121*n by omega]
  have p0 := paid (70980621644398132+2^43*19683*n) (by positivity)
    (Or.inr (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide)))) (by unfold b9; linarith only [Nat.zero_le n])
  rw [show 9*(70980621644398132+2^43*19683*n)-1=638825594799583187+2^43*177147*n by omega,
    nf inv 43 70980621644398132 19683 9378941449655 22876792454961 n (by decide +kernel),
    nf inv 43 638825594799583187 177147 61535234851173328 150094635296999121 n (by decide +kernel)] at p0
  refine Iff.trans p0.symm ?_
  exact interval inv paid (by positivity) (by unfold b9; linarith only [Nat.zero_le n])

private theorem level3 {j q g R : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^3*q) (run : 3^(3+1)*q+1=8*g)
    (entry : 9*g+25=2^35*R) : P (3^21*R-5) ↔ P 1 := by
  have h : 2199023255552*R=43046721*j+35242261 := by
    norm_num at scale run entry
    linarith only [scale,run,entry]
  obtain ⟨n,rfl⟩ := index 940843947819 h
    (((show Nat.Coprime 2 3 by decide).pow_left 41).pow_right 16 : Nat.Coprime 2199023255552 43046721) (by decide +kernel) (by decide)
  clear scale run entry
  have hr : R=18417380+43046721*n := by linarith only [h]
  clear h
  rw [hr]
  clear * - n paid inv
  rw [show 3^21*(18417380+43046721*n)-5=192652299873868135+450283905890997363*n by omega]
  have p0 := paid (58528020305975275+2^49*243*n) (by positivity)
    (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide))) (by unfold b9; linarith only [Nat.zero_le n])
  rw [show 9*(58528020305975275+2^49*243*n)-1=526752182753777474+2^49*2187*n by omega,
    nf inv 49 58528020305975275 243 1263991739472448866539 2954312706550833698643 n (by decide +kernel),
    nf inv 49 526752182753777474 2187 192652299873868135 450283905890997363 n (by decide +kernel)] at p0
  have p1 := paid (234112081223901106+2^51*243*n) (by positivity)
    (Or.inr (Or.inr (test_mod _ _ _ _ _ (by decide) (by decide)))) (by unfold b9; linarith only [Nat.zero_le n])
  rw [show 9*(234112081223901106+2^51*243*n)-1=2107008731015109953+2^51*2187*n by omega,
    nf inv 51 234112081223901106 243 88089757601222 205891132094649 n (by decide +kernel),
    nf inv 51 2107008731015109953 2187 1263991739472448866539 2954312706550833698643 n (by decide +kernel)] at p1
  refine Iff.trans p0.symm ?_
  refine Iff.trans p1.symm ?_
  exact interval inv paid (by positivity) (by unfold b9; linarith only [Nat.zero_le n])

private theorem level4 {j q g R : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^4*q) (run : 3^(4+1)*q+1=8*g)
    (entry : 9*g+25=2^35*R) : P (3^21*R-5) ↔ P 1 := by
  have h : 4398046511104*R=129140163*j+105725111 := by
    norm_num at scale run entry
    linarith only [scale,run,entry]
  obtain ⟨n,rfl⟩ := index 2000565233155 h
    (((show Nat.Coprime 2 3 by decide).pow_left 42).pow_right 17 : Nat.Coprime 4398046511104 129140163) (by decide +kernel) (by decide)
  clear scale run entry
  have hr : R=58742744+129140163*n := by linarith only [h]
  clear h
  rw [hr]
  clear * - n paid inv
  rw [show 3^21*(58742744+129140163*n)-5=614469850353409027+1350851717672992089*n by omega]
  have p0 := paid (497804648096628658+2^52*243*n) (by positivity)
    (Or.inr (Or.inr (test_mod _ _ _ _ _ (by decide) (by decide)))) (by unfold b9; linarith only [Nat.zero_le n])
  rw [show 9*(497804648096628658+2^52*243*n)-1=4480241832869657921+2^52*2187*n by omega,
    nf inv 52 497804648096628658 243 280964723526938 617673396283947 n (by decide +kernel),
    nf inv 52 4480241832869657921 2187 614469850353409027 1350851717672992089 n (by decide +kernel)] at p0
  refine Iff.trans p0.symm ?_
  exact interval inv paid (by positivity) (by unfold b9; linarith only [Nat.zero_le n])

private theorem level8 {j q g R : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^8*q) (run : 3^(8+1)*q+1=8*g)
    (entry : 9*g+25=2^35*R) : P (3^21*R-5) ↔ P 1 := by
  have h : 70368744177664*R=10460353203*j+8563516631 := by
    norm_num at scale run entry
    linarith only [scale,run,entry]
  obtain ⟨n,rfl⟩ := index 13909164136627 h
    (((show Nat.Coprime 2 3 by decide).pow_left 46).pow_right 21 : Nat.Coprime 70368744177664 10460353203) (by decide +kernel) (by decide)
  clear scale run entry
  have hr : R=2067605033+10460353203*n := by linarith only [h]
  clear h
  rw [hr]
  clear * - n paid inv
  rw [show 3^21*(2067605033+10460353203*n)-5=21627878929480470694+109418989131512359209*n by omega]
  have p0 := paid (2190192621609962836+2^49*19683*n) (by positivity)
    (Or.inr (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide)))) (by unfold b9; linarith only [Nat.zero_le n])
  rw [show 9*(2190192621609962836+2^49*19683*n)-1=19711733594489665523+2^49*177147*n by omega,
    nf inv 49 2190192621609962836 19683 4521852207173 22876792454961 n (by decide +kernel),
    nf inv 49 19711733594489665523 177147 21627878929480470694 109418989131512359209 n (by decide +kernel)] at p0
  refine Iff.trans p0.symm ?_
  exact interval inv paid (by positivity) (by unfold b9; linarith only [Nat.zero_le n])

private theorem finish {w A : ℕ} (eq : 8*w+5=3*A) (base : P (A-5) ↔ P 1) :
    P (w-1) ↔ P 1 := by
  obtain ⟨a,hw⟩ : ∃ a, w=3*a+2 := ⟨w/3,by omega⟩
  have e : A-5=2+2^3*1*a := by omega
  rw [e,nf inv 3 2 1 1 3 a (by decide +kernel)] at base
  rw [show w-1=1+3*a by omega]
  exact base

/-- No requirement on the bits after the expansion. -/
theorem neighbor {j b q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (dep : b=2 ∨ b=3 ∨ b=4 ∨ b=8) (large : 9≤h) :
    P (w-1) ↔ P 1 := by
  obtain ⟨m,rfl⟩ : ∃ m, h=9+m := ⟨h-9,by clear * - large;omega⟩
  rw [pow_add,Nat.mul_assoc (8^9)] at entry
  have ent : 9*g+25=2^35*(8^m*t) := by rw [←Nat.mul_assoc 256] at entry; exact entry
  have base : P (3^21*(8^m*t)-5) ↔ P 1 := by
    rcases dep with rfl|rfl|rfl|rfl
    · exact level2 inv paid scale run ent
    · exact level3 inv paid scale run ent
    · exact level4 inv paid scale run ent
    · exact level8 inv paid scale run ent
  have ht : 0<t := by
    clear * - out
    by_contra! e
    rw [show t=0 by omega,mul_zero] at out
    omega
  have cyc := advance inv m (3^21*t) (by clear * - ht;omega)
  rw [show 8^m*(3^21*t)=3^21*(8^m*t) by ring,
      show 9^m*(3^21*t)=3^21*(9^m*t) by ring] at cyc
  rw [pow_add,Nat.mul_assoc (9^9)] at out
  rw [cyc] at base
  exact finish inv (A:=3^21*(9^m*t)) (by rw [out];ring) base

/-- The one-contraction caller. This applies to any shortcut-invariant P. -/
theorem close {j b q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (dep : b=2 ∨ b=3 ∨ b=4 ∨ b=8) (large : 9≤h) (one : w%8=5) :
    Q P (b9 j) := by
  have n := neighbor inv paid scale run entry out dep large
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,
      B09Reentry.arm inv paid scale run entry large (by clear * - dep;omega)]
  obtain ⟨a,hw⟩ : ∃ a, w=5+8*a := ⟨w/8,by clear * - one;omega⟩
  rw [show w-1=4+2^3*1*a by clear * - hw;omega,nf inv 3 4 1 2 3 a (by decide +kernel)] at n
  rw [show w=5+2^3*1*a by clear * - hw;omega,nf inv 3 5 1 2 3 a (by decide +kernel)]
  exact n

#print axioms neighbor
#print axioms close
end CollatzConjecture.B09OneContraction
