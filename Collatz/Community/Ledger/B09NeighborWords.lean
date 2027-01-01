import Collatz.Community.Ledger.B09MixedNeighbor
import Collatz.Community.Ledger.B09QuarterRay

/-! Arbitrary concatenations preserving the 3x-11 label between signed expansions. -/
namespace CollatzConjecture.B09NeighborWords
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
/-- The constructor row2815 is expanding. The reset constructor allows an arbitrary signed block and a new entrance after eight steps. -/
inductive Path : ℕ → ℕ → Prop where
  | stop (x : ℕ) : Path x x
  | row19 (t z : ℕ) : Path (17+27*t) z → Path (19+32*t) z
  | row56 (t z : ℕ) : Path (26+27*t) z → Path (56+64*t) z
  | row18 (t z : ℕ) : Path (13+81*t) z → Path (18+128*t) z
  | row86 (t z : ℕ) : Path (56+81*t) z → Path (86+128*t) z
  | row109 (t z : ℕ) : Path (71+81*t) z → Path (109+128*t) z
  | row244 (t z : ℕ) : Path (80+81*t) z → Path (244+256*t) z
  | row2815 (t z : ℕ) : Path (3383+19683*t) z → Path (2815+16384*t) z

  | reset (x k a u z : ℕ) (entry : 9*x+25=256*(8^k*a))
      (out : 8*(156+256*u)+5=81*(9^k*a)) :
      Path (152+243*u) z → Path x z

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


theorem carry {x z : ℕ} (p : Path x z) :
    (P x ↔ P z) ∧ (P (3*x-11) ↔ P (3*z-11)) := by
  induction p with
  | stop => exact ⟨Iff.rfl,Iff.rfl⟩
  | reset x k a u z entry out tail ih =>
    have l := B09TritEscape.left inv entry out
    have r := B09MixedNeighbor.second inv entry out
    rw [show 156+256*u=156+2^8*1*u by omega,
        nf inv 8 156 1 152 243 u (by decide +kernel)] at l
    rw [show 156+256*u-1=155+2^8*1*u by omega,
        nf inv 8 155 1 445 729 u (by decide +kernel),
        show 445+729*u=3*(152+243*u)-11 by omega] at r
    exact ⟨l.trans ih.1, r.trans ih.2⟩
  | row19 t z tail ih =>
    rw [show 3*(19+32*t)-11=46+2^5*3*t by omega,
        nf inv 5 46 3 40 81 t (by decide +kernel),
        show 19+32*t=19+2^5*1*t by omega,
        nf inv 5 19 1 17 27 t (by decide +kernel),
        show 40+81*t=3*(17+27*t)-11 by omega]
    exact ih
  | row56 t z tail ih =>
    rw [show 3*(56+64*t)-11=157+2^6*3*t by omega,
        nf inv 6 157 3 67 81 t (by decide +kernel),
        show 56+64*t=56+2^6*1*t by omega,
        nf inv 6 56 1 26 27 t (by decide +kernel),
        show 67+81*t=3*(26+27*t)-11 by omega]
    exact ih
  | row18 t z tail ih =>
    rw [show 3*(18+128*t)-11=43+2^7*3*t by omega,
        nf inv 7 43 3 28 243 t (by decide +kernel),
        show 18+128*t=18+2^7*1*t by omega,
        nf inv 7 18 1 13 81 t (by decide +kernel),
        show 28+243*t=3*(13+81*t)-11 by omega]
    exact ih
  | row86 t z tail ih =>
    rw [show 3*(86+128*t)-11=247+2^7*3*t by omega,
        nf inv 7 247 3 157 243 t (by decide +kernel),
        show 86+128*t=86+2^7*1*t by omega,
        nf inv 7 86 1 56 81 t (by decide +kernel),
        show 157+243*t=3*(56+81*t)-11 by omega]
    exact ih
  | row109 t z tail ih =>
    rw [show 3*(109+128*t)-11=316+2^7*3*t by omega,
        nf inv 7 316 3 202 243 t (by decide +kernel),
        show 109+128*t=109+2^7*1*t by omega,
        nf inv 7 109 1 71 81 t (by decide +kernel),
        show 202+243*t=3*(71+81*t)-11 by omega]
    exact ih
  | row244 t z tail ih =>
    rw [show 3*(244+256*t)-11=721+2^8*3*t by omega,
        nf inv 8 721 3 229 243 t (by decide +kernel),
        show 244+256*t=244+2^8*1*t by omega,
        nf inv 8 244 1 80 81 t (by decide +kernel),
        show 229+243*t=3*(80+81*t)-11 by omega]
    exact ih
  | row2815 t z tail ih =>
    rw [show 3*(2815+16384*t)-11=8434+2^14*3*t by omega,
        nf inv 14 8434 3 10138 59049 t (by decide +kernel),
        show 2815+16384*t=2815+2^14*1*t by omega,
        nf inv 14 2815 1 3383 19683 t (by decide +kernel),
        show 10138+59049*t=3*(3383+19683*t)-11 by omega]
    exact ih

/-- The first contraction provides the transported label. A path of any
length connects the two signed expansions. -/
theorem mixed {j b q g h t w x v k a y : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 3≤b) (hi : b≤15) (large : 9≤h) (step : 3*w+1=8*x)
    (path : Path x v)
    (entry' : 9*v+25=256*(8^k*a)) (out' : 8*y+5=81*(9^k*a))
    (again : y%8=5) : Q P (b9 j) := by
  have p := B09MixedNeighbor.first inv paid scale run entry out lo hi large step
  obtain ⟨f1,f2⟩ := carry inv path
  rw [f2,B09MixedNeighbor.second inv entry' out'] at p
  have f : P w ↔ P x := by
    obtain ⟨m,hm⟩ : ∃ m, w=5+8*m := ⟨w/8,by clear * - step;omega⟩
    rw [show w=5+2^3*1*m by clear * - hm;omega,
      nf inv 3 5 1 2 3 m (by decide +kernel),
      show x=2+3*m by clear * - step hm;omega]
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,f,f1,
      B09TritEscape.left inv entry' out',
      B09Reentry.arm inv paid scale run entry large (by omega)]
  obtain ⟨n,hn⟩ : ∃ n, y=5+8*n := ⟨y/8,by clear * - again;omega⟩
  rw [show y-1=4+2^3*1*n by clear * - hn;omega,nf inv 3 4 1 2 3 n (by decide +kernel)] at p
  rw [show y=5+2^3*1*n by clear * - hn;omega,nf inv 3 5 1 2 3 n (by decide +kernel)]
  exact p

theorem unrestricted {j b q g h t w x v k a y : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 3≤b) (hi : b≤15) (large : 9≤h) (step : 3*w+1=8*x)
    (path : Path x v)
    (entry' : 9*v+25=256*(8^k*a)) (out' : 8*y+5=81*(9^k*a))
    (nextLarge : 9≤k) (price : 6*(8^k*a)≤b9 j) : Q P (b9 j) := by
  have p := B09MixedNeighbor.first inv paid scale run entry out lo hi large step
  obtain ⟨f1,f2⟩ := carry inv path
  rw [f2,B09MixedNeighbor.second inv entry' out'] at p
  have f : P w ↔ P x := by
    obtain ⟨m,hm⟩ : ∃ m, w=5+8*m := ⟨w/8,by clear * - step;omega⟩
    rw [show w=5+2^3*1*m by clear * - hm;omega,
      nf inv 3 5 1 2 3 m (by decide +kernel),
      show x=2+3*m by clear * - step hm;omega]
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,f,f1,
      B09TritEscape.left inv entry' out',
      B09Reentry.arm inv paid scale run entry large (by omega)]
  exact B09QuarterRay.exitAt inv paid entry' out' nextLarge price p

omit inv in
theorem price28 {j b q g h t w v M : ℕ} (scale : 48341+59049*j=2^b*q)
    (run : 3^(b+1)*q+1=8*g) (entry : 9*g+25=256*(8^h*t))
    (out : 8*w+5=81*(9^h*t)) (step : 3*w+1=8*v)
    (again : 9*v+25=256*M) (depth : b≤7) (short : h≤28) :
    6*M≤b9 j := by
  have growth : 3^(b+1)≤52*2^b := by
    apply le_of_mul_le_mul_right _ (show 0<2^(7-b) by positivity)
    calc
      _ ≤ 3^(b+1)*3^(7-b) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3^8 := by rw [←pow_add,show b+1+(7-b)=8 by omega]
      _ ≤ 52*2^7 := by decide
      _ = _ := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le depth]
  have length : 10*9^h≤271*8^h := by
    apply le_of_mul_le_mul_right _ (show 0<8^(28-h) by positivity)
    calc
      _ ≤ 10*9^h*9^(28-h) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 10*9^28 := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le short]
      _ ≤ 271*8^28 := by decide
      _ = _ := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le short]
  have p := Nat.mul_le_mul_right q growth
  rw [Nat.mul_assoc 52,←scale] at p
  have r := Nat.mul_le_mul_right t length
  rw [Nat.mul_assoc 10, Nat.mul_assoc 271] at r
  unfold b9
  linarith only [p,run,entry,r,out,step,again,Nat.zero_le j]

/-- In particular at depth seven this removes every terminal restriction
after a first growth block of length 18 and any second signed expansion. -/
theorem depth_seven {j b q g h t w v k a y : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 3≤b) (hi : b≤7) (large : 9≤h) (short : h≤28) (step : 3*w+1=8*v)
    (entry' : 9*v+25=256*(8^k*a)) (out' : 8*y+5=81*(9^k*a))
    (nextLarge : 9≤k) : Q P (b9 j) := by
  exact unrestricted inv paid scale run entry out lo (by omega) large step (Path.stop v)
    entry' out' nextLarge (price28 scale run entry out step entry' hi short)

#print axioms depth_seven

#print axioms unrestricted
#print axioms carry
#print axioms mixed
end CollatzConjecture.B09NeighborWords
