import Collatz.Community.Ledger.Original54HeightOneBook
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.Remaining729Words
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

structure Row where
  n : ℕ
  ns : ℕ
  k : ℕ
  ks : ℕ
  c : ℕ
  cs : ℕ
  lo : ℕ
  hi : ℕ
  t : ℕ
  j : ℕ
  u : ℕ
  h : ℕ
  s : ℕ
  period : ℕ

def row : Fin 12 → Row := ![
  ⟨3354880,3779136,11648,13122,2094427,2359296,8,16,15,0,17,1,162,729⟩,
  ⟨1395328,11337408,4844,39366,1161451,9437184,8,16,17,0,19,1,27,2187⟩,
  ⟨8611456,11337408,29900,39366,1792027,2359296,8,16,16,1,17,1,501,2187⟩,
  ⟨11198272,11337408,38882,39366,9321355,9437184,16,8,19,1,17,0,577,2187⟩,
  ⟨9207616,11337408,31970,39366,7664347,9437184,16,8,19,1,17,0,706,2187⟩,
  ⟨8901760,11337408,30908,39366,7409755,9437184,16,8,19,1,17,0,1439,2187⟩,
  ⟨6045376,11337408,20990,39366,2516059,4718592,16,8,18,1,16,0,1869,2187⟩,
  ⟨8290048,11337408,28784,39366,6900571,9437184,8,16,17,0,19,1,1933,2187⟩,
  ⟨3188992,34012224,11072,118098,884827,9437184,16,8,19,1,17,0,1489,6561⟩,
  ⟨2732800,34012224,9488,118098,758251,9437184,8,16,18,1,19,1,2283,6561⟩,
  ⟨8704768,34012224,30224,118098,2415259,9437184,16,8,19,1,17,0,5541,6561⟩,
  ⟨15143296,34012224,52580,118098,4201723,9437184,8,16,18,1,19,1,5568,6561⟩]
def N (i : Fin 12) (q : ℕ) := (row i).n+(row i).ns*q
def K (i : Fin 12) (q : ℕ) := (row i).k+(row i).ks*q
def C (i : Fin 12) (q : ℕ) := (row i).c+(row i).cs*q

private theorem cert (i : Fin 12) : let r:=row i
    pair r.t r.j r.c (r.n/r.lo-1) r.cs (r.ns/r.lo) ∧
    pair r.u r.h (9*r.c-1) (r.n/r.hi-1) (9*r.cs) (r.ns/r.hi) := by revert i;decide +kernel

theorem geometry (i : Fin 12) (q : ℕ) :
    N i q=256+288*K i q ∧ K i q%2=0 ∧ 0<C i q ∧ C i q%144=91 ∧
    ¬2^23∣3*C i q-1 ∧ C i q/144%8≠5 ∧ C i q<N i q-12 := by
  fin_cases i
  · change (3354880+3779136*q)=256+288*(11648+13122*q) ∧ (11648+13122*q)%2=0 ∧ 0<(2094427+2359296*q) ∧ (2094427+2359296*q)%144=91 ∧ ¬2^23∣3*(2094427+2359296*q)-1 ∧ (2094427+2359296*q)/144%8≠5 ∧ (2094427+2359296*q)<(3354880+3779136*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (1395328+11337408*q)=256+288*(4844+39366*q) ∧ (4844+39366*q)%2=0 ∧ 0<(1161451+9437184*q) ∧ (1161451+9437184*q)%144=91 ∧ ¬2^23∣3*(1161451+9437184*q)-1 ∧ (1161451+9437184*q)/144%8≠5 ∧ (1161451+9437184*q)<(1395328+11337408*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (8611456+11337408*q)=256+288*(29900+39366*q) ∧ (29900+39366*q)%2=0 ∧ 0<(1792027+2359296*q) ∧ (1792027+2359296*q)%144=91 ∧ ¬2^23∣3*(1792027+2359296*q)-1 ∧ (1792027+2359296*q)/144%8≠5 ∧ (1792027+2359296*q)<(8611456+11337408*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (11198272+11337408*q)=256+288*(38882+39366*q) ∧ (38882+39366*q)%2=0 ∧ 0<(9321355+9437184*q) ∧ (9321355+9437184*q)%144=91 ∧ ¬2^23∣3*(9321355+9437184*q)-1 ∧ (9321355+9437184*q)/144%8≠5 ∧ (9321355+9437184*q)<(11198272+11337408*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (9207616+11337408*q)=256+288*(31970+39366*q) ∧ (31970+39366*q)%2=0 ∧ 0<(7664347+9437184*q) ∧ (7664347+9437184*q)%144=91 ∧ ¬2^23∣3*(7664347+9437184*q)-1 ∧ (7664347+9437184*q)/144%8≠5 ∧ (7664347+9437184*q)<(9207616+11337408*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (8901760+11337408*q)=256+288*(30908+39366*q) ∧ (30908+39366*q)%2=0 ∧ 0<(7409755+9437184*q) ∧ (7409755+9437184*q)%144=91 ∧ ¬2^23∣3*(7409755+9437184*q)-1 ∧ (7409755+9437184*q)/144%8≠5 ∧ (7409755+9437184*q)<(8901760+11337408*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (6045376+11337408*q)=256+288*(20990+39366*q) ∧ (20990+39366*q)%2=0 ∧ 0<(2516059+4718592*q) ∧ (2516059+4718592*q)%144=91 ∧ ¬2^23∣3*(2516059+4718592*q)-1 ∧ (2516059+4718592*q)/144%8≠5 ∧ (2516059+4718592*q)<(6045376+11337408*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (8290048+11337408*q)=256+288*(28784+39366*q) ∧ (28784+39366*q)%2=0 ∧ 0<(6900571+9437184*q) ∧ (6900571+9437184*q)%144=91 ∧ ¬2^23∣3*(6900571+9437184*q)-1 ∧ (6900571+9437184*q)/144%8≠5 ∧ (6900571+9437184*q)<(8290048+11337408*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (3188992+34012224*q)=256+288*(11072+118098*q) ∧ (11072+118098*q)%2=0 ∧ 0<(884827+9437184*q) ∧ (884827+9437184*q)%144=91 ∧ ¬2^23∣3*(884827+9437184*q)-1 ∧ (884827+9437184*q)/144%8≠5 ∧ (884827+9437184*q)<(3188992+34012224*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (2732800+34012224*q)=256+288*(9488+118098*q) ∧ (9488+118098*q)%2=0 ∧ 0<(758251+9437184*q) ∧ (758251+9437184*q)%144=91 ∧ ¬2^23∣3*(758251+9437184*q)-1 ∧ (758251+9437184*q)/144%8≠5 ∧ (758251+9437184*q)<(2732800+34012224*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (8704768+34012224*q)=256+288*(30224+118098*q) ∧ (30224+118098*q)%2=0 ∧ 0<(2415259+9437184*q) ∧ (2415259+9437184*q)%144=91 ∧ ¬2^23∣3*(2415259+9437184*q)-1 ∧ (2415259+9437184*q)/144%8≠5 ∧ (2415259+9437184*q)<(8704768+34012224*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega
  · change (15143296+34012224*q)=256+288*(52580+118098*q) ∧ (52580+118098*q)%2=0 ∧ 0<(4201723+9437184*q) ∧ (4201723+9437184*q)%144=91 ∧ ¬2^23∣3*(4201723+9437184*q)-1 ∧ (4201723+9437184*q)/144%8≠5 ∧ (4201723+9437184*q)<(15143296+34012224*q)-12
    refine ⟨by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
    rintro ⟨m,hm⟩;omega

theorem contacts (i : Fin 12) (q : ℕ) : let r:=row i
    shortcutStep^[r.t] (C i q)=shortcutStep^[r.j] (N i q/r.lo-1) ∧
    shortcutStep^[r.u] (9*C i q-1)=shortcutStep^[r.h] (N i q/r.hi-1) := by
  dsimp only
  obtain ⟨a,b⟩:=cert i
  have hl:=lift a q
  have hu:=lift b q
  have ar : N i q/(row i).lo-1=(row i).n/(row i).lo-1+((row i).ns/(row i).lo)*q ∧
      N i q/(row i).hi-1=(row i).n/(row i).hi-1+((row i).ns/(row i).hi)*q ∧
      9*C i q-1=9*(row i).c-1+(9*(row i).cs)*q := by
    fin_cases i
    · change (3354880+3779136*q)/8-1=419359+472392*q ∧ (3354880+3779136*q)/16-1=209679+236196*q ∧ 9*(2094427+2359296*q)-1=18849842+21233664*q
      omega
    · change (1395328+11337408*q)/8-1=174415+1417176*q ∧ (1395328+11337408*q)/16-1=87207+708588*q ∧ 9*(1161451+9437184*q)-1=10453058+84934656*q
      omega
    · change (8611456+11337408*q)/8-1=1076431+1417176*q ∧ (8611456+11337408*q)/16-1=538215+708588*q ∧ 9*(1792027+2359296*q)-1=16128242+21233664*q
      omega
    · change (11198272+11337408*q)/16-1=699891+708588*q ∧ (11198272+11337408*q)/8-1=1399783+1417176*q ∧ 9*(9321355+9437184*q)-1=83892194+84934656*q
      omega
    · change (9207616+11337408*q)/16-1=575475+708588*q ∧ (9207616+11337408*q)/8-1=1150951+1417176*q ∧ 9*(7664347+9437184*q)-1=68979122+84934656*q
      omega
    · change (8901760+11337408*q)/16-1=556359+708588*q ∧ (8901760+11337408*q)/8-1=1112719+1417176*q ∧ 9*(7409755+9437184*q)-1=66687794+84934656*q
      omega
    · change (6045376+11337408*q)/16-1=377835+708588*q ∧ (6045376+11337408*q)/8-1=755671+1417176*q ∧ 9*(2516059+4718592*q)-1=22644530+42467328*q
      omega
    · change (8290048+11337408*q)/8-1=1036255+1417176*q ∧ (8290048+11337408*q)/16-1=518127+708588*q ∧ 9*(6900571+9437184*q)-1=62105138+84934656*q
      omega
    · change (3188992+34012224*q)/16-1=199311+2125764*q ∧ (3188992+34012224*q)/8-1=398623+4251528*q ∧ 9*(884827+9437184*q)-1=7963442+84934656*q
      omega
    · change (2732800+34012224*q)/8-1=341599+4251528*q ∧ (2732800+34012224*q)/16-1=170799+2125764*q ∧ 9*(758251+9437184*q)-1=6824258+84934656*q
      omega
    · change (8704768+34012224*q)/16-1=544047+2125764*q ∧ (8704768+34012224*q)/8-1=1088095+4251528*q ∧ 9*(2415259+9437184*q)-1=21737330+84934656*q
      omega
    · change (15143296+34012224*q)/8-1=1892911+4251528*q ∧ (15143296+34012224*q)/16-1=946455+2125764*q ∧ 9*(4201723+9437184*q)-1=37815506+84934656*q
      omega

  rw [ar.1,ar.2.1,ar.2.2]
  exact ⟨hl,hu⟩

theorem orientation (i : Fin 12) :
    ((row i).lo=16 ∧ (row i).hi=8) ∨ ((row i).lo=8 ∧ (row i).hi=16) := by revert i;decide +kernel

private theorem from_modular {e r m : ℕ} (checked : Nat.powMod 2 e m=r%m) :
    (2:ℕ)^e ≡ r [MOD m] := (Nat.powMod_def 2 e m).symm.trans checked

private theorem pow_cert (i : Fin 12) : let r:=row i
    Nat.powMod 2 (770+54*r.s) r.ns=r.n%r.ns ∧
    (r.n*Nat.powMod 2 (54*r.period) r.ns)%r.ns=r.n%r.ns ∧ r.n<r.ns := by revert i;decide +kernel

theorem powers (i : Fin 12) (z : ℕ) : ∃ q,2^(770+54*((row i).s+(row i).period*z))=N i q := by
  let r:=row i
  obtain ⟨first,period,small⟩:=pow_cert i
  have base : (2:ℕ)^(770+54*r.s) ≡ r.n [MOD r.ns] := from_modular first
  have step : r.n*2^(54*r.period) ≡ r.n [MOD r.ns] := by
    change (_*_)%_=_;rw [Nat.mul_mod,←Nat.powMod_def,Nat.mod_mul_mod]
    exact period
  have gen (u : ℕ) : (2:ℕ)^(770+54*r.s+(54*r.period)*u) ≡ r.n [MOD r.ns] := by
    induction u with
    | zero => simpa using base
    | succ u ih=>rw [Nat.mul_succ,←Nat.add_assoc,pow_add];exact (ih.mul_right _).trans step
  let x:=2^(770+54*(r.s+r.period*z))
  have h:=gen z
  rw [show 770+54*r.s+54*r.period*z=770+54*(r.s+r.period*z) by ring] at h
  change x%r.ns=r.n%r.ns at h
  rw [Nat.mod_eq_of_lt small] at h
  refine ⟨x/r.ns,?_⟩
  have eq:=(Nat.mod_add_div x r.ns).symm
  rw [h] at eq
  exact eq

#print axioms contacts
#print axioms geometry
#print axioms powers
end CollatzConjecture.Remaining729Words
