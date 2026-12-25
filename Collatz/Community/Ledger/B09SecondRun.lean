import Collatz.Community.Ledger.B09NextBands
import Collatz.Community.Ledger.B09Shallow

/-! Cover the low depths of the second run using earlier row comparisons.
Only divisibility is required, so every longer run is included. -/
namespace CollatzConjecture.B09SecondRun
open AdjacentSmoothTransport B09BottomDescent B09DoubleGap B09Order B09Transfer
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 40000

private theorem residue {j b m q a : ℕ}
    (scale : 48341+59049*j=2^b*q) (run : 2^m ∣ 3^(b+1)*q+1)
    (small : a<2^(b+m))
    (seed : 2^(b+m) ∣ 3^(b+1)*(48341+59049*a)+2^b) :
    ∃ t, j=a+2^(b+m)*t := by
  have h : 2^(b+m) ∣ 3^(b+1)*(48341+59049*j)+2^b := by
    rw [scale,pow_add]
    convert Nat.mul_dvd_mul_left (2^b) run using 1
    ring
  have eq := (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr seed).symm
  rw [Nat.mul_add, Nat.mul_add (3^(b+1)) 48341 (59049*a)] at eq
  have eq' := Nat.ModEq.add_left_cancel' (3^(b+1)*48341) (Nat.ModEq.add_right_cancel' (2^b) eq)
  have e := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left (b+m)).pow_right (b+1)) eq'
  have f := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 2 59049).pow_left (b+m)) e
  have rem : j%2^(b+m)=a := by simpa [Nat.ModEq,Nat.mod_eq_of_lt small] using f
  exact ⟨j/2^(b+m),by simpa [rem] using (Nat.mod_add_div j (2^(b+m))).symm⟩

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


theorem depth1 {j q : ℕ} (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^1*q)
    (run : 2^11 ∣ 3^(1+1)*q+1) : Q P (b9 j) := by
  obtain ⟨t,ht⟩ := residue (a:=2449) scale run (by decide) (by decide)
  subst j
  clear scale run q
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(2449+2^(1+11)*t))=144659341+2^12*59049*t by omega,
      show 2+(48339+59049*(2449+2^(1+11)*t))=144659342+2^12*59049*t by omega,
      nf inv 12 144659341 59049 317855 531441 t (by decide +kernel),
      nf inv 12 144659342 59049 77238767 129140163 t (by decide +kernel)]
  have e00 := paid (342896203+573308928*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(342896203+573308928*t)-1=3086065826+2^18*19683*t by omega,
      show 342896203+573308928*t=342896203+2^18*2187*t by omega,
      nf inv 18 342896203 2187 317855 531441 t (by decide +kernel),
      nf inv 18 3086065826 19683 77238764 129140163 t (by decide +kernel)] at e00
  have e10 := paid (514344340+859963392*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(514344340+859963392*t)-1=4629099059+2^17*59049*t by omega,
      show 514344340+859963392*t=514344340+2^17*6561*t by omega,
      nf inv 17 514344340 6561 8582087 14348907 t (by decide +kernel),
      nf inv 17 4629099059 59049 77238767 129140163 t (by decide +kernel)] at e10
  have e11 := paid (361240507+603979776*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(361240507+603979776*t)-1=3251164562+2^26*81*t by omega,
      show 361240507+603979776*t=361240507+2^26*9*t by omega,
      nf inv 26 361240507 9 2860697 4782969 t (by decide +kernel),
      nf inv 26 3251164562 81 8582087 14348907 t (by decide +kernel)] at e11
  have e12 := paid (33866290+56623104*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(33866290+56623104*t)-1=304796609+2^21*243*t by omega,
      show 33866290+56623104*t=33866290+2^21*27*t by omega,
      nf inv 21 33866290 27 2860697 4782969 t (by decide +kernel),
      nf inv 21 304796609 243 77238764 129140163 t (by decide +kernel)] at e12
  exact e00.trans ((e10.symm.trans e11.symm).trans e12).symm

private theorem part6 (t : ℕ) (paid : Paid P (b9 (71+2^8*t))) :
    Q P (b9 (71+2^8*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(71+2^8*t))=4240819+2^8*59049*t by omega,
      show 2+(48339+59049*(71+2^8*t))=4240820+2^8*59049*t by omega,
      nf inv 8 4240819 59049 447274 1594323 t (by decide +kernel),
      nf inv 8 4240820 59049 447275 1594323 t (by decide +kernel)]
  have e00 := paid (4467691+15925248*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(4467691+15925248*t)-1=40209218+2^16*2187*t by omega,
      show 4467691+15925248*t=4467691+2^16*243*t by omega,
      nf inv 16 4467691 243 447274 1594323 t (by decide +kernel),
      nf inv 16 40209218 2187 1341821 4782969 t (by decide +kernel)] at e00
  have e10 := paid (265051+944784*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(265051+944784*t)-1=2385458+2^4*531441*t by omega,
      show 265051+944784*t=265051+2^4*59049*t by omega,
      nf inv 4 265051 59049 447275 1594323 t (by decide +kernel),
      nf inv 4 2385458 531441 1341821 4782969 t (by decide +kernel)] at e10
  exact e00.trans e10.symm

private theorem part5 (t : ℕ) (paid : Paid P (b9 (199+2^8*t))) :
    Q P (b9 (199+2^8*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(199+2^8*t))=11799091+2^8*59049*t by omega,
      show 2+(48339+59049*(199+2^8*t))=11799092+2^8*59049*t by omega,
      nf inv 8 11799091 59049 3733307 4782969 t (by decide +kernel),
      nf inv 8 11799092 59049 414812 531441 t (by decide +kernel)]
  have e00 := paid (49721266+63700992*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(49721266+63700992*t)-1=447491393+2^18*2187*t by omega,
      show 49721266+63700992*t=49721266+2^18*243*t by omega,
      nf inv 18 49721266 243 138271 177147 t (by decide +kernel),
      nf inv 18 447491393 2187 3733307 4782969 t (by decide +kernel)] at e00
  have e10 := paid (2762290+3538944*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(2762290+3538944*t)-1=24860609+2^17*243*t by omega,
      show 2762290+3538944*t=2762290+2^17*27*t by omega,
      nf inv 17 2762290 27 138271 177147 t (by decide +kernel),
      nf inv 17 24860609 243 414812 531441 t (by decide +kernel)] at e10
  exact e00.symm.trans e10.symm.symm

theorem depth3 {j q : ℕ} (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^3*q)
    (run : 2^13 ∣ 3^(3+1)*q+1) : Q P (b9 j) := by
  obtain ⟨t,ht⟩ := residue (a:=3435) scale run (by decide) (by decide)
  subst j
  clear scale run q
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(3435+2^(3+13)*t))=202881655+2^16*59049*t by omega,
      show 2+(48339+59049*(3435+2^(3+13)*t))=202881656+2^16*59049*t by omega,
      nf inv 16 202881655 59049 250754 4782969 t (by decide +kernel),
      nf inv 16 202881656 59049 20311076 387420489 t (by decide +kernel)]
  have e00 := paid (961809202+18345885696*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(961809202+18345885696*t)-1=8656282817+2^23*19683*t by omega,
      show 961809202+18345885696*t=961809202+2^23*2187*t by omega,
      nf inv 23 961809202 2187 250754 4782969 t (by decide +kernel),
      nf inv 23 8656282817 19683 60933215 1162261467 t (by decide +kernel)] at e00
  have e10 := paid (76080628+1451188224*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(76080628+1451188224*t)-1=684725651+2^13*1594323*t by omega,
      show 76080628+1451188224*t=76080628+2^13*177147*t by omega,
      nf inv 13 76080628 177147 6770360 129140163 t (by decide +kernel),
      nf inv 13 684725651 1594323 20311076 387420489 t (by decide +kernel)] at e10
  have e11 := paid (20037691+382205952*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(20037691+382205952*t)-1=180339218+2^19*6561*t by omega,
      show 20037691+382205952*t=20037691+2^19*729*t by omega,
      nf inv 19 20037691 729 6770360 129140163 t (by decide +kernel),
      nf inv 19 180339218 6561 60933215 1162261467 t (by decide +kernel)] at e11
  exact e00.trans (e10.symm.trans e11).symm

theorem depth5 {j q : ℕ} (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^5*q)
    (run : 2^10 ∣ 3^(5+1)*q+1) : Q P (b9 j) := by
  obtain ⟨t,ht⟩ := residue (a:=27539) scale run (by decide) (by decide)
  subst j
  clear scale run q
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(27539+2^(5+10)*t))=1626198751+2^15*59049*t by omega,
      show 2+(48339+59049*(27539+2^(5+10)*t))=1626198752+2^15*59049*t by omega,
      nf inv 15 1626198751 59049 36178555 43046721 t (by decide +kernel),
      nf inv 15 1626198752 59049 4019840 4782969 t (by decide +kernel)]
  have e00 := paid (2891019979+3439853568*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(2891019979+3439853568*t)-1=26019179810+2^19*59049*t by omega,
      show 2891019979+3439853568*t=2891019979+2^19*6561*t by omega,
      nf inv 19 2891019979 6561 36178555 43046721 t (by decide +kernel),
      nf inv 19 26019179810 59049 976820978 1162261467 t (by decide +kernel)] at e00
  have e01 := paid (1829473579+2176782336*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(1829473579+2176782336*t)-1=16465262210+2^12*4782969*t by omega,
      show 1829473579+2176782336*t=1829473579+2^12*531441*t by omega,
      nf inv 12 1829473579 531441 976820978 1162261467 t (by decide +kernel),
      nf inv 12 16465262210 4782969 108535664 129140163 t (by decide +kernel)] at e01
  have e10 := paid (642448882+764411904*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(642448882+764411904*t)-1=5782039937+2^20*6561*t by omega,
      show 642448882+764411904*t=642448882+2^20*729*t by omega,
      nf inv 20 642448882 729 4019840 4782969 t (by decide +kernel),
      nf inv 20 5782039937 6561 108535664 129140163 t (by decide +kernel)] at e10
  exact (e00.trans e01).trans e10.symm

theorem depth2 {j q : ℕ} (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^2*q)
    (run : 2^5 ∣ 3^(2+1)*q+1) : Q P (b9 j) := by
  obtain ⟨u,h⟩ := residue (a:=71) scale run (by decide) (by decide)
  clear scale run q
  rcases show j=71+2^8*(u/2) ∨ j=199+2^8*(u/2) by clear * - h;omega with e|e
  · rw [e] at paid ⊢
    exact part6 inv _ paid
  · rw [e] at paid ⊢
    exact part5 inv _ paid

theorem low {j b q : ℕ} (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^13 ∣ 3^(b+1)*q+1) (hi : b≤5) : Q P (b9 j) := by
  interval_cases b
  · obtain ⟨x,hx⟩ := run
    clear paid hi
    norm_num at scale hx
    have hv : q%8=5 := by clear * - hx; omega
    exact B09Shallow.zero inv (v:=(q-1)/4) (by clear * - scale hv;omega) (by clear * - hv;omega)
  · exact depth1 inv paid scale ((pow_dvd_pow 2 (by decide : 11≤13)).trans run)
  · exact depth2 inv paid scale ((pow_dvd_pow 2 (by decide : 5≤13)).trans run)
  · exact depth3 inv paid scale run
  · exact B09Shallow.depth_four inv paid scale ((pow_dvd_pow 2 (by decide : 9≤13)).trans run)
  · exact depth5 inv paid scale ((pow_dvd_pow 2 (by decide : 10≤13)).trans run)

theorem bands {j b q : ℕ} (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : (b≤18 ∧ 2^15 ∣ 3^(b+1)*q+1) ∨
      (b≤31 ∧ 2^21 ∣ 3^(b+1)*q+1) ∨ (b≤54 ∧ 2^35 ∣ 3^(b+1)*q+1)) : Q P (b9 j) := by
  by_cases hi : b≤5
  · apply low inv paid scale _ hi
    rcases run with h|h|h
    · exact (pow_dvd_pow 2 (by decide : 13≤15)).trans h.2
    · exact (pow_dvd_pow 2 (by decide : 13≤21)).trans h.2
    · exact (pow_dvd_pow 2 (by decide : 13≤35)).trans h.2
  rcases run with h|h|h
  · exact B09NextBands.through18 inv paid scale h.2 (by clear * - hi; omega) h.1
  · exact B09NextBands.through31 inv paid scale h.2 (by clear * - hi; omega) h.1
  · exact B09NextBands.through54 inv paid scale h.2 (by clear * - hi; omega) h.1

#print axioms bands
end CollatzConjecture.B09SecondRun
