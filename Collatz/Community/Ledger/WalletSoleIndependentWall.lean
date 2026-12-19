import Collatz.Community.Ledger.WalletSoleFixedPorts
namespace CollatzConjecture.WalletSoleIndependentWall
open WalletSoleSignedFloor (Y)
open WalletSoleLockPurchases (O)
local notation "T" =>shortcutStep
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

def positive (n : ℕ) := if Even n then n/2 else (3*n+6561)/2
def negative (n : ℕ) := if Even n then n/2 else (3*n-1)/2

private theorem positive_step {x n k w : ℕ} (start : 6561*x=n+2^(k+1)*w) :
    ∃ v,6561*T x=positive n+2^k*v :=by
  have eq : 6561*x=n+2*(2^k*w) :=by rw [start,pow_succ];ring
  have parity : Even x ↔ Even n :=by simp only [Nat.even_iff];omega
  by_cases hx : Even x
  · refine ⟨w,?_⟩
    simp only [shortcutStep,positive,if_pos hx,if_pos (parity.mp hx)]
    have a:=Nat.even_iff.mp hx;have b:=Nat.even_iff.mp (parity.mp hx);omega
  · refine ⟨3*w,?_⟩
    simp only [shortcutStep,positive,if_neg hx,if_neg (fun hn=>hx (parity.mpr hn))]
    rw [show 2^k*(3*w)=3*(2^k*w) by ring]
    have a : x%2≠0 :=fun h=>hx (Nat.even_iff.mpr h)
    have b : n%2≠0 :=fun h=>hx (parity.mpr (Nat.even_iff.mpr h))
    omega

private theorem negative_step {x n k w : ℕ} (np : 0<n) (start : x+n=2^(k+1)*w) :
    ∃ v,T x+negative n=2^k*v :=by
  have eq : x+n=2*(2^k*w) :=by rw [start,pow_succ];ring
  have parity : Even x ↔ Even n :=by simp only [Nat.even_iff];omega
  by_cases hx : Even x
  · refine ⟨w,?_⟩
    simp only [shortcutStep,negative,if_pos hx,if_pos (parity.mp hx)]
    have a:=Nat.even_iff.mp hx;have b:=Nat.even_iff.mp (parity.mp hx);omega
  · refine ⟨3*w,?_⟩
    simp only [shortcutStep,negative,if_neg hx,if_neg (fun hn=>hx (parity.mpr hn))]
    rw [show 2^k*(3*w)=3*(2^k*w) by ring]
    have a : x%2≠0 :=fun h=>hx (Nat.even_iff.mpr h)
    have b : n%2≠0 :=fun h=>hx (parity.mpr (Nat.even_iff.mpr h))
    omega

private theorem positive_track (j : ℕ) {x n k w : ℕ} (start : 6561*x=n+2^(k+j)*w) :
    ∃ v,6561*T^[j] x=positive^[j] n+2^k*v :=by
  induction j generalizing x n w with
  | zero =>exact ⟨w,start⟩
  | succ j ih =>
    obtain ⟨v,hit⟩:=positive_step (k:=k+j) start
    simpa only [Function.iterate_succ_apply] using ih hit

private theorem negative_pos {n : ℕ} (p : 0<n) : 0<negative n :=by
  unfold negative;split
  next h=>have a:=Nat.even_iff.mp h;omega
  next=>omega

private theorem negative_track (j : ℕ) {x n k w : ℕ} (np : 0<n) (start : x+n=2^(k+j)*w) :
    ∃ v,T^[j] x+negative^[j] n=2^k*v :=by
  induction j generalizing x n w with
  | zero =>exact ⟨w,start⟩
  | succ j ih =>
    obtain ⟨v,hit⟩:=negative_step (k:=k+j) np start
    simpa only [Function.iterate_succ_apply] using ih (negative_pos np) hit

private def positives : List ℕ := [13385,23358,11679,20799,34479,54999,85779,131949,201204,
  100602,50301,78732,39366,19683,32805,52488,26244,13122,6561]
private def negatives : List ℕ := [17,25,37,55,82,41,61,91,136,68,34,31,46,23]
private theorem orbit {f : ℕ→ℕ} {L : List ℕ} (closed : L.all (fun n=>decide (f n∈L))=true)
    {n : ℕ} (inside : n∈L) (i : ℕ) : f^[i] n∈L :=by
  induction i with
  | zero=>exact inside
  | succ i ih=>rw [Function.iterate_succ_apply']; exact of_decide_eq_true (List.all_eq_true.mp closed _ ih)
private theorem separate {n : ℕ} (hn : n∈negatives) (i j : ℕ) :
    ¬128∣positive^[i] 13385+6561*negative^[j] n :=by
  have ai:=orbit (f:=positive) (L:=positives) (by decide +kernel) (n:=13385) (by decide +kernel) i
  have bj:=orbit (f:=negative) (L:=negatives) (by decide +kernel) hn j
  have test : positives.all (fun x=>negatives.all (fun y=>decide (¬128∣x+6561*y)))=true :=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test _ ai) _ bj)

private theorem shrink {k l a : ℕ} (big : l≤k) (hd : 2^k∣a) : 2^l∣a :=
  (pow_dvd_pow 2 big).trans hd

def A (u : ℕ) :=112492388+10460353203*u
private theorem comm (a b x : ℕ) : T^[a] (T^[b] x)=T^[b] (T^[a] x) :=by
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm a b]

private theorem refuse {u y n H : ℕ} (np : 0<n) (inside : n∈negatives)
    (lockA : 2^(7+H)∣Y u+17) (lockY : 2^(7+H)∣y+n) (i j : ℕ) (il : i≤H) (jl : j≤H) :
    T^[i] (A u)≠T^[j] y :=by
  intro meet
  have base : 6561*A u=13385+(Y u+17) :=by dsimp [A,Y];ring
  obtain ⟨w,hw⟩:=shrink (l:=7+i) (by omega) lockA
  obtain ⟨z,hz⟩:=shrink (l:=7+j) (by omega) lockY
  obtain ⟨b,hb⟩:=positive_track i (base.trans (by rw [hw]))
  obtain ⟨d,hd⟩:=negative_track j np hz
  change 6561*T^[i] (A u)=positive^[i] 13385+128*b at hb
  change T^[j] y+negative^[j] n=128*d at hd
  let U:=positive^[i] 13385+6561*negative^[j] n
  have equ : U+128*b=128*(6561*d) :=by
    calc
      _=6561*(T^[j] y+negative^[j] n) :=by dsimp [U];rw [meet] at hb;omega
      _=_ :=by rw [hd];ring
  have triv : (U+128*b)%128=0 :=by rw [equ,Nat.mul_mod_right]
  have modU : U%128=0 :=by simpa only [Nat.add_mul_mod_self_left] using triv
  exact separate inside i j (Nat.dvd_of_mod_eq_zero modU)

theorem independent (u H : ℕ) (locked : 2^(7+H)∣Y u+17) (i j : ℕ) (il : i≤H) (jl : j≤H) :
    T^[i] (O u)≠T^[j] (9*O u-1) :=by
  intro unlikely
  have meet:=congrArg (T^[30]) unlikely
  rw [comm 30 i,comm 30 j,WalletSoleFixedPorts.lower,WalletSoleLockPurchases.upper] at meet
  exact refuse (by decide : 0<17) (by decide +kernel) locked locked i j il jl meet

open WalletSoleSignedFloor (m)
open private normal from Collatz.Community.Ledger.WalletSoleSignedFloor
private theorem lower (u : ℕ) : T^[24] (m u)=A u :=by
  unfold m;rw [WalletSoleSignedFloor.lift _ _ _ _ (by decide +kernel)]
  rfl

theorem tripling (u H : ℕ) (locked : 2^(7+H)∣Y u+17) (i j : ℕ) (il : i≤H) (jl : j≤H) :
    T^[i] (m u)≠T^[j] (3*m u) ∧ T^[i] (m u)≠T^[j] (9*m u) :=by
  obtain ⟨lo,hi⟩:=normal u
  constructor
  · intro hit
    have meet:=congrArg (T^[24]) hit
    rw [comm 24 i,comm 24 j,lower,lo] at meet
    have lockMid : 2^(7+H)∣(3*Y u+20)+31 :=by
      rw [show (3*Y u+20)+31=(Y u+17)*3 by ring]
      exact locked.trans (dvd_mul_right ..)
    exact refuse (by decide : 0<31) (by decide +kernel) locked lockMid i j il jl meet
  · intro hit
    have meet:=congrArg (T^[24]) hit
    rw [comm 24 i,comm 24 j,lower,hi] at meet
    exact refuse (by decide : 0<17) (by decide +kernel) locked locked i j il jl meet

private def syn : List (ℕ×ℕ) := [(31,17),(46,25),(23,37),(34,55),(17,82),(25,41),(37,61),(55,91),(82,136),(41,68),(61,34),(91,17),(136,25),(68,37)]
private theorem async_shadows (i : ℕ) : negative^[i] 31≠negative^[i] 17 :=by
  have orbit (k : ℕ) : (negative^[k] 31,negative^[k] 17)∈syn :=by
    induction k with
    | zero=>decide +kernel
    | succ k ih=>
      have test : syn.all (fun p=>decide ((negative p.1,negative p.2)∈syn))=true :=by decide +kernel
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact of_decide_eq_true (List.all_eq_true.mp test _ ih)
  have test : syn.all (fun p=>decide (p.1≠p.2))=true :=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test _ (orbit i))

private theorem factor (j : ℕ) {x n : ℕ} (hp : 0<n) (div : 2^j∣x+n) :
    ∃ z,Odd z ∧ 2^j*(T^[j] x+negative^[j] n)=z*(x+n) :=by
  induction j generalizing x n with
  | zero =>exact ⟨1,by decide,rfl⟩
  | succ j ih=>
    obtain ⟨w,hw⟩:=div
    obtain ⟨r,hr⟩:=negative_step hp hw
    obtain ⟨f,odd,ind⟩:=ih (negative_pos hp) ⟨r,hr⟩
    have eq : x+n=2*(2^j*w) :=by rw [hw,pow_succ];ring
    have parity : Even x ↔ Even n :=by simp only [Nat.even_iff];omega
    let g:=if Even x then 1 else 3
    have go : Odd g :=by dsimp [g];split <;> decide
    have ft : 2*(T x+negative n)=g*(x+n) :=by
      by_cases hx : Even x
      · simp only [shortcutStep,negative,g,if_pos hx,if_pos (parity.mp hx),Nat.one_mul]
        have a:=Nat.even_iff.mp hx;have b:=Nat.even_iff.mp (parity.mp hx);omega
      · simp only [shortcutStep,negative,g,if_neg hx,if_neg (fun hn=>hx (parity.mpr hn))]
        have a : x%2≠0 :=fun h=>hx (Nat.even_iff.mpr h)
        have b : n%2≠0 :=fun h=>hx (parity.mpr (Nat.even_iff.mpr h))
        omega
    refine ⟨f*g,odd.mul go,?_⟩
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,pow_succ]
    calc
      _=2*(2^j*(T^[j] (T x)+negative^[j] (negative n))) :=by ring
      _=f*(2*(T x+negative n)) :=by rw [ind];ring
      _=_ :=by rw [ft];ring

private theorem unique_power {i j p q : ℕ} (po : Odd p) (qo : Odd q)
    (eq : 2^i*p=2^j*q) : i=j :=by
  have not_less {i j p q : ℕ} (po : Odd p) (eq : 2^i*p=2^j*q) (less : i<j) : False :=by
    obtain ⟨e,he⟩:=Nat.exists_eq_add_of_le (show i+1≤j by omega)
    have split : 2^j*q=2^i*(2*(2^e*q)) :=by rw [he,pow_add,pow_succ];ring
    rw [split] at eq
    have val:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i) eq
    obtain ⟨v,hv⟩:=po;omega
  exact le_antisymm (le_of_not_gt (not_less qo eq.symm)) (le_of_not_gt (not_less po eq))

theorem remaining (u H : ℕ) (locked : 2^(7+H)∣Y u+17) (i j : ℕ) (il : i≤H) (jl : j≤H) :
    T^[i] (3*m u)≠T^[j] (9*m u) :=by
  intro bad
  have meet:=congrArg (T^[24]) bad
  obtain ⟨lo,hi⟩:=normal u
  rw [comm 24 i,comm 24 j,lo,hi] at meet
  have start : (3*Y u+20)+31=3*(Y u+17) :=by ring
  have locked' : 2^(7+H)∣(3*Y u+20)+31 :=by rw [start];exact locked.trans (dvd_mul_left ..)
  obtain ⟨a,ha⟩:=shrink (l:=7+i) (by omega) locked'
  obtain ⟨b,hb⟩:=shrink (l:=7+j) (by omega) locked
  obtain ⟨a',ha'⟩:=negative_track i (by decide : 0<31) ha
  obtain ⟨b',hb'⟩:=negative_track j (by decide : 0<17) hb
  rw [meet] at ha'
  have stay (n k : ℕ) (inside : n∈negatives) : 17≤negative^[k] n ∧ negative^[k] n≤136 :=by
    have here:=orbit (f:=negative) (L:=negatives) (by decide +kernel) inside k
    have tbl : negatives.all (fun y=>decide (17≤y ∧ y≤136))=true :=by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp tbl _ here)
  have r1:=stay 31 i (by decide +kernel)
  have r2:=stay 17 j (by decide +kernel)
  have e : negative^[i] 31=negative^[j] 17 :=by omega
  obtain ⟨p,po,hp⟩:=factor i (by decide : 0<31) (shrink (l:=i) (by omega) locked')
  obtain ⟨q,qo,hq⟩:=factor j (by decide : 0<17) (shrink (l:=j) (by omega) locked)
  rw [meet,e,start] at hp
  have pow : 2^i*q=2^j*(3*p) :=by
    apply Nat.eq_of_mul_eq_mul_right (show 0<Y u+17 by omega)
    calc
      _=2^i*(q*(Y u+17)) :=by ring
      _=2^j*(2^i*(T^[j] (Y u)+negative^[j] 17)) :=by rw [←hq];ring
      _=_ :=by rw [hp];ring
  have ij:=unique_power qo ((show Odd 3 by decide).mul po) pow
  subst j
  exact async_shadows i e
#print axioms remaining

#print axioms independent
#print axioms tripling
end CollatzConjecture.WalletSoleIndependentWall
