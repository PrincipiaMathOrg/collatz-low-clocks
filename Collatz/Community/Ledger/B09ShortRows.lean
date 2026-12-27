import Collatz.Community.Ledger.B09Shallow

/-! Additional arithmetic progressions at depth two. -/
namespace CollatzConjecture.B09ShortRows
open AdjacentSmoothTransport B09BottomDescent B09DoubleGap B09Order B09Transfer
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 40000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


theorem row295 (t : ℕ) (paid : Paid P (b9 (295+1024*t))) :
    Q P (b9 (295+1024*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(295+1024*t))=17467795+2^10*59049*t by omega,
      show 2+(48339+59049*(295+1024*t))=17467796+2^10*59049*t by omega,
      nf inv 10 17467795 59049 1381730 4782969 t (by decide +kernel),
      nf inv 10 17467796 59049 460577 1594323 t (by decide +kernel)]
  have e00 := paid (73609138+254803968*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(73609138+254803968*t)-1=662482241+2^20*2187*t by omega,
      show 73609138+254803968*t=73609138+2^20*243*t by omega,
      nf inv 20 73609138 243 153526 531441 t (by decide +kernel),
      nf inv 20 662482241 2187 1381730 4782969 t (by decide +kernel)] at e00
  have e10 := paid (4089394+14155776*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(4089394+14155776*t)-1=36804545+2^19*243*t by omega,
      show 4089394+14155776*t=4089394+2^19*27*t by omega,
      nf inv 19 4089394 27 153526 531441 t (by decide +kernel),
      nf inv 19 36804545 243 460577 1594323 t (by decide +kernel)] at e10
  exact e00.symm.trans e10.symm.symm

theorem row807 (t : ℕ) (paid : Paid P (b9 (807+1024*t))) :
    Q P (b9 (807+1024*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(807+1024*t))=47700883+2^10*59049*t by omega,
      show 2+(48339+59049*(807+1024*t))=47700884+2^10*59049*t by omega,
      nf inv 10 47700883 59049 11319644 14348907 t (by decide +kernel),
      nf inv 10 47700884 59049 3773216 4782969 t (by decide +kernel)]
  have e00 := paid (2235979+2834352*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(2235979+2834352*t)-1=20123810+2^4*1594323*t by omega,
      show 2235979+2834352*t=2235979+2^4*177147*t by omega,
      nf inv 4 2235979 177147 3773216 4782969 t (by decide +kernel),
      nf inv 4 20123810 1594323 11319644 14348907 t (by decide +kernel)] at e00
  exact e00.symm

theorem row103 (t : ℕ) (paid : Paid P (b9 (103+1024*t))) :
    Q P (b9 (103+1024*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(103+1024*t))=6130387+2^10*59049*t by omega,
      show 2+(48339+59049*(103+1024*t))=6130388+2^10*59049*t by omega,
      nf inv 10 6130387 59049 1454770 14348907 t (by decide +kernel),
      nf inv 10 6130388 59049 161642 1594323 t (by decide +kernel)]
  have e00 := paid (25833394+254803968*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(25833394+254803968*t)-1=232500545+2^20*2187*t by omega,
      show 25833394+254803968*t=25833394+2^20*243*t by omega,
      nf inv 20 25833394 243 161642 1594323 t (by decide +kernel),
      nf inv 20 232500545 2187 1454770 14348907 t (by decide +kernel)] at e00
  exact e00.symm

theorem row615 (t : ℕ) (paid : Paid P (b9 (615+1024*t))) :
    Q P (b9 (615+1024*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(615+1024*t))=36363475+2^10*59049*t by omega,
      show 2+(48339+59049*(615+1024*t))=36363476+2^10*59049*t by omega,
      nf inv 10 36363475 59049 25887671 43046721 t (by decide +kernel),
      nf inv 10 36363476 59049 319601 531441 t (by decide +kernel)]
  have e00 := paid (153235378+254803968*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(153235378+254803968*t)-1=1379118401+2^20*2187*t by omega,
      show 153235378+254803968*t=153235378+2^20*243*t by omega,
      nf inv 20 153235378 243 2876411 4782969 t (by decide +kernel),
      nf inv 20 1379118401 2187 25887671 43046721 t (by decide +kernel)] at e00
  have e01 := paid (2128267+3538944*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(2128267+3538944*t)-1=19154402+2^17*243*t by omega,
      show 2128267+3538944*t=2128267+2^17*27*t by omega,
      nf inv 17 2128267 27 2876411 4782969 t (by decide +kernel),
      nf inv 17 19154402 243 106535 177147 t (by decide +kernel)] at e01
  have e02 := paid (45402994+75497472*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(45402994+75497472*t)-1=408626945+2^23*81*t by omega,
      show 45402994+75497472*t=45402994+2^23*9*t by omega,
      nf inv 23 45402994 9 106535 177147 t (by decide +kernel),
      nf inv 23 408626945 81 25887626 43046721 t (by decide +kernel)] at e02
  have e10 := paid (11350747+18874368*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(11350747+18874368*t)-1=102156722+2^21*81*t by omega,
      show 11350747+18874368*t=11350747+2^21*9*t by omega,
      nf inv 21 11350747 9 25887626 43046721 t (by decide +kernel),
      nf inv 21 102156722 81 319601 531441 t (by decide +kernel)] at e10
  exact ((e00.symm.trans e01).trans e02).trans e10.symm.symm

theorem row999 (t : ℕ) (paid : Paid P (b9 (999+1024*t))) :
    Q P (b9 (999+1024*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(999+1024*t))=59038291+2^10*59049*t by omega,
      show 2+(48339+59049*(999+1024*t))=59038292+2^10*59049*t by omega,
      nf inv 10 59038291 59049 42030191 43046721 t (by decide +kernel),
      nf inv 10 59038292 59049 1556675 1594323 t (by decide +kernel)]
  have e00 := paid (248786866+254803968*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(248786866+254803968*t)-1=2239081793+2^20*2187*t by omega,
      show 248786866+254803968*t=248786866+2^20*243*t by omega,
      nf inv 20 248786866 243 1556675 1594323 t (by decide +kernel),
      nf inv 20 2239081793 2187 42030191 43046721 t (by decide +kernel)] at e00
  exact e00.symm

theorem row7 (t : ℕ) (paid : Paid P (b9 (7+2048*t))) :
    Q P (b9 (7+2048*t)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(7+2048*t))=461683+2^11*59049*t by omega,
      show 2+(48339+59049*(7+2048*t))=461684+2^11*59049*t by omega,
      nf inv 11 461683 59049 18260 4782969 t (by decide +kernel),
      nf inv 11 461684 59049 54782 14348907 t (by decide +kernel)]
  have e00 := paid (324244+84934656*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(324244+84934656*t)-1=2918195+2^20*729*t by omega,
      show 324244+84934656*t=324244+2^20*81*t by omega,
      nf inv 20 324244 81 6088 1594323 t (by decide +kernel),
      nf inv 20 2918195 729 18260 4782969 t (by decide +kernel)] at e00
  have e10 := paid (108082+28311552*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(108082+28311552*t)-1=972737+2^20*243*t by omega,
      show 108082+28311552*t=108082+2^20*27*t by omega,
      nf inv 20 108082 27 6088 1594323 t (by decide +kernel),
      nf inv 20 972737 243 54782 14348907 t (by decide +kernel)] at e10
  exact e00.symm.trans e10.symm.symm

#print axioms row615
end CollatzConjecture.B09ShortRows
