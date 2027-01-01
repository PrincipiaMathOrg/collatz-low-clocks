import Collatz.Community.Ledger.ClockSevenUnitMatch

/-!
# An early match on clock seven, depth four, phase six
Fabian Franz with ChatGPT, 23 December 2026.

The input A=(q+1)/2 from fundSeven supplies a partner at 27M−5.
At M=254+512k the two paths become adjacent and meet after nine steps.
The original comparison is returned at R6. No induction on reduced inputs.
Uses the low-clock reduction by Hou, Kolpakov, Kudeba, Shakov, Ullrich
and the other contributors to the Collatz project on Principia.
https://github.com/PrincipiaMathOrg/collatz-low-clocks
-/
namespace CollatzConjecture.ClockSevenEarly
open ClockSevenUnitMatch (T run run_add along)
open TriplingClockSevenPair (R6 u v q b)
open SquareTriplingDepthSevenPriceBank
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def scale : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, x => if x%2=0 then scale k (T x) else scale k (T x)*3

theorem shift (k x j : Nat) :
    run k (x+2^k*j) = run k x + scale k x*j := by
  induction k generalizing x j with
  | zero => simp [run, scale]
  | succ k ih =>
    rw [run, run, scale, Nat.pow_succ]
    have h : 2^k*2*j = 2*(2^k*j) := by
      rw [Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    rw [h]
    split
    · have hT : T (x+2*(2^k*j)) = T x + 2^k*j := by
        unfold T
        split <;> omega
      rw [hT, ih]
    · have hT : T (x+2*(2^k*j)) = T x + 2^k*(3*j) := by
        rw [← Nat.mul_assoc (2^k) 3 j, Nat.mul_comm (2^k) 3, Nat.mul_assoc 3]
        unfold T
        split <;> omega
      rw [hT, ih, Nat.mul_assoc]

def input (t : Nat) := 11548+11664*t

theorem form (t : Nat) :
    0 < input t ∧ input t % 9 = 1 ∧ 9*input t-1=16*(6496+6561*t)-5 := by
  unfold input
  omega

/-- Left arm at +1. It reaches the original cheap interval after 18 steps. -/
theorem lower {m w t : Nat} (gm : 5 ≤ m) (shape : 6496+6561*t=8^m*w) :
    ∃ d, 6496+6561*t=16384*d ∧ run 18 (input t)=1+2187*d ∧
         38*(1+2187*d) < 36496+36864*t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le gm
  rw [Nat.pow_add,Nat.mul_assoc] at shape
  let d := 2*(8^k*w)
  have e : 6496+6561*t=16384*d := by unfold d; omega
  have a : run 4 (input t)=1+4^7*d := by
    rw [show input t=11548+2^4*(729*t) by unfold input; omega,shift]
    change 6497+9*(729*t)=1+4^7*d
    omega
  have b := (ClockSevenUnitMatch.triple 7 d).1
  refine ⟨d,e,?_,by omega⟩
  rw [show 18=4+2*7 by decide, run_add,a,b,show (3:Nat)^7=2187 by decide]

theorem tile (u : Nat) (hu : 0 < u) : run 3 (8*u-5)=9*u-5 := by
  change T (T (T _)) = _
  rw [show T (8*u-5)=12*u-7 by unfold T; split <;> omega]
  rw [show T (12*u-7)=18*u-10 by unfold T; split <;> omega]
  unfold T
  split <;> omega

theorem tiles (m u : Nat) (hu : 0 < u) :
    run (3*m) (8^m*u-5)=9^m*u-5 := by
  induction m generalizing u with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm, run_add, Nat.pow_succ',Nat.mul_assoc,
        tile _ (Nat.mul_pos (Nat.pow_pos (by decide)) hu),Nat.mul_left_comm 9]
    rw [ih _ (by omega),Nat.pow_succ, Nat.mul_assoc]

theorem eight {K M : Nat} (level : 9*K+1=16*M) :
    run 8 (16*K-5)=27*M-5 := by
  have pos : 0 < K := by omega
  have mpos : 0 < M := by omega
  rw [show 8=4+4 by decide,run_add,
      show 16*K-5=11+2^4*(K-1) by omega,shift]
  change run 4 (20+27*(K-1))=_
  rw [show 20+27*(K-1)=38+2^4*(3*(M-1)) by omega,shift]
  change 22+9*(3*(M-1))=_
  omega

theorem upper {t m w M : Nat} (pos : 0 < w)
    (shape : 6496+6561*t=8^m*w) (lev : 9^(m+1)*w+1=16*M) :
    run (3*m+8) (9*input t-1) = 27*M-5 := by
  rw [run_add,(form t).2.2,shape,Nat.mul_left_comm 16,tiles _ _ (by omega),
    Nat.mul_left_comm (9^m) 16]
  rw [Nat.pow_succ',Nat.mul_assoc] at lev
  exact eight lev

variable {P : Nat → Prop} (step : ∀ i, P i ↔ P (T i))

include step in
theorem paid {t m w M : Nat} (gm : 5 ≤ m) (pos : 0 < w)
    (shape : 6496+6561*t=8^m*w) (lev : 9^(m+1)*w+1=16*M)
    (gate : ClockSevenUnitMatch.Gate P (input t))
    (small : ∀ i, 0 < i → 38*i < 36496+36864*t → P i) : P (27*M-5) := by
  obtain ⟨d,_,eq,cheap⟩ := lower gm shape
  have l := along step 18 (input t)
  rw [eq] at l
  have p := gate.mp (l.mpr (small _ (by omega) cheap))
  have e := (along step (3*m+8) _).mp p
  rw [upper pos shape lev] at e
  exact e

/-- The target becomes the first coordinate of C, with the second known. -/
theorem reverseC (k : Nat) :
    run 3 (3*(8*k+6)-1)=27*k+20 ∧ run 3 (27*(8*k+6)-5)=3*(27*k+20)-1 := by
  rw [show 3*(8*k+6)-1=17+2^3*(3*k) by omega,
      show 27*(8*k+6)-5=157+2^3*(27*k) by omega,shift,shift]
  change 20+9*(3*k)=_ ∧ 59+3*(27*k)=_
  omega

theorem adjacent (k : Nat) :
    run 4 (3*(16*k+14)-1)=3*(27*k+24)-1 ∧
    run 4 (27*(16*k+14)-5)=3*(27*k+24)-2 := by
  rw [show 3*(16*k+14)-1=41+2^4*(3*k) by omega,
      show 27*(16*k+14)-5=373+2^4*(27*k) by omega,shift,shift]
  change 71+27*(3*k)=_ ∧ 70+3*(27*k)=_
  omega

theorem centers (k : Nat) :
    let X := 429+864*k
    let L := 161+324*k
    X=1+4*(107+216*k) ∧ 1+3*(107+216*k)=2*L ∧ L%4=1 ∧
    run 4 (3*(254+512*k)-1)=3*X-1 ∧ run 4 (27*(254+512*k)-5)=3*X-2 ∧
    run 7 (3*(254+512*k)-1)=9*L-1 ∧ run 7 (27*(254+512*k)-5)=3*L-1 := by
  dsimp only
  have ⟨a,b⟩ := adjacent (15+32*k)
  rw [show 16*(15+32*k)+14=254+512*k by omega,
      show 27*(15+32*k)+24=429+864*k by omega] at a b
  refine ⟨by omega,by omega,by omega,a,b,?_,?_⟩
  · rw [show 7=4+3 by decide,run_add,a,show 3*(429+864*k)-1=1286+2^3*(324*k) by omega,shift]
    change 1448+9*(324*k)=_
    omega
  · rw [show 7=4+3 by decide,run_add,b,show 3*(429+864*k)-2=1285+2^3*(324*k) by omega,shift]
    change 482+3*(324*k)=_
    omega

theorem meet (k : Nat) :
    run 9 (3*(254+512*k)-1)=362+729*k ∧ run 9 (27*(254+512*k)-5)=362+729*k := by
  obtain ⟨_,_,_,_,_,a,b⟩ := centers k
  rw [show 9=7+2 by decide,run_add,run_add 7,a,b,
      show 9*(161+324*k)-1=1448+2^2*(729*k) by omega,
      show 3*(161+324*k)-1=482+2^2*(243*k) by omega,shift,shift]
  change 362+1*(729*k)=_ ∧ 362+3*(243*k)=_
  omega

theorem firstRow {M z j : Nat} (d : M=2*z) (h : 3*z=7293+16384*j) :
    M=254+512*(M/512) := by omega

def table : List (Nat × Nat) :=
  [(7,31),(7,110),(8,125),(8,184),(8,191),(8,206),
   (9,79),(9,127),(9,254),(9,270),(9,317),(9,504)]
def good (p : Nat × Nat) : Bool :=
  let k := p.1
  let r := p.2
  0 < r && run k (3*r-1) == run k (27*r-5) &&
    scale k (3*r-1)*3 == scale k (27*r-5)*27

theorem verified : table.all good = true := by decide +kernel

def Short (M : Nat) : Prop := ∃ p ∈ table, M % 2^p.1 = p.2

theorem shortMeet {M : Nat} (hit : Short M) :
    ∃ k ≤ 9, run k (3*M-1) = run k (27*M-5) := by
  obtain ⟨⟨k,r⟩,hp,hr⟩ := hit
  have hk : k ≤ 9 := by
    have dates : table.all (fun p => decide (p.1 ≤ 9)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp dates _ hp)
  have hv := List.all_eq_true.mp verified _ hp
  simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨hpos,eq⟩,slope⟩ := hv
  change M % 2^k = r at hr
  let j := M / 2^k
  have E : M = r + 2^k*j := by rw [←hr]; exact (Nat.mod_add_div M _).symm
  have e3 : 3*M-1 = 3*r-1+2^k*(3*j) := by
    rw [← Nat.mul_assoc (2^k) 3 j, Nat.mul_comm (2^k) 3, Nat.mul_assoc]
    omega
  have e27 : 27*M-5 = 27*r-5+2^k*(27*j) := by
    rw [← Nat.mul_assoc (2^k) 27 j, Nat.mul_comm (2^k) 27, Nat.mul_assoc]
    omega
  refine ⟨k,hk,?_⟩
  rw [e3,e27,shift,shift,←Nat.mul_assoc,←Nat.mul_assoc, slope, eq]

private theorem compat : TriplingRaisedWeightCompatible extendedTriplingWeight := by
  refine ⟨fun _ => le_rfl, ?_, fun _ he _ _ => he.le⟩
  intro n
  unfold extendedTriplingWeight
  split_ifs <;> omega

private theorem floorR (a : ℕ) : a ≤ R6 a :=
  (extendedTriplingWeight_ge a).trans (bounds compat a).1

theorem alternateRank {t : ℕ} (ht : 16 ∣ t) :
    R6 (3844+3888*t) = 3844+3888*t ∧
    32652+32976*t ≤ R6 (b t) - R6 (3844+3888*t) := by
  obtain ⟨j,rfl⟩ := ht
  have fee := prices compat (3844,62208) j (by decide +kernel)
  rw [show rule.fee (3844,62208) = 1 by decide +kernel,Nat.one_mul] at fee
  change R6 (3844+62208*j) ≤ 3844+62208*j at fee
  have ag : R6 (3844+3888*(16*j))=3844+3888*(16*j) := by
    rw [show 3844+3888*(16*j)=3844+62208*j by omega]
    exact Nat.le_antisymm fee (floorR _)
  have low := floorR (b (16*j))
  refine ⟨ag,?_⟩
  rw [ag]
  unfold b at low ⊢
  omega

theorem fourthRank {t : ℕ} (ht : 16 ∣ t) :
    2*input t=q t+1 ∧ R6 (input t)=input t ∧
    24948+25200*t ≤ R6 (b t) - R6 (input t) := by
  refine ⟨by unfold input q; omega,?_⟩
  unfold input
  obtain ⟨j,rfl⟩ := ht
  have fee := prices compat (11548,186624) j (by decide +kernel)
  rw [show rule.fee (11548,186624) = 1 by decide +kernel,Nat.one_mul] at fee
  change R6 (11548+186624*j) ≤ 11548+186624*j at fee
  have ag : R6 (11548+11664*(16*j))=11548+11664*(16*j) := by
    rw [show 11548+11664*(16*j)=11548+186624*j by omega]
    exact Nat.le_antisymm fee (floorR _)
  have low := floorR (b (16*j))
  refine ⟨ag,?_⟩
  rw [ag]
  unfold b at low ⊢
  omega

def Margins (t : ℕ) :=
  13401+13536*t ≤ R6 (b t)-R6 (q t) ∧
  32166+32490*t ≤ R6 (b t)-R6 (4330+4374*t) ∧
  32652+32976*t ≤ R6 (b t)-R6 (3844+3888*t) ∧
  24948+25200*t ≤ R6 (b t)-R6 (input t)

theorem earlyComparison {t m w M : ℕ} (gm : 5 ≤ m) (hw : 0 < w)
    (shape : 6496+6561*t=8^m*w) (level : 9^(m+1)*w+1=16*M)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (ok : Short M) :
    Margins t ∧ (ReachesOne (u t) ↔ ReachesOne (v t)) := by
  have nextStep (a : Nat) : ReachesOne a ↔ ReachesOne (shortcutStep a) := by
    rw [reachesOne_iff_shortcut a, reachesOne_iff_shortcut (shortcutStep a)]
    exact (shortcutReachesOne_step_iff a).symm
  have step (a : Nat) : ReachesOne a ↔ ReachesOne (T a) := by
    simpa only [T, shortcutStep, Nat.even_iff] using nextStep a
  have h := TriplingClockSevenPair.profile t
  have left : ReachesOne (u t) := by
    have ag := below
    rw [h.1] at ag
    exact (TriplingClockSevenLeft.all_left nextStep compat
      (d := 4) (D := 6) (v := v t) (by decide) (Or.inl rfl)
      (by unfold u; omega) h.2.2.2.2.1
      (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact h.2.1) ag).mpr ⟨0,rfl⟩
  have small : ∀ i, 0 < i → 38*i < 36496+36864*t → ReachesOne i :=
    fun i hi e => (initial_interval nextStep (prices compat) below hi
      (Nat.lt_of_lt_of_le e (floorR (b t)))).mpr ⟨0,rfl⟩
  have dt : 16 ∣ t := by
    have D : 8^2 ∣ 8^m*w := dvd_mul_of_dvd_left (pow_dvd_pow 8 (by omega : 2 ≤ m)) _
    omega
  have gap := (TriplingClockSevenPair.budgets t).2.2.1
  change 13401+13536*t ≤ R6 (b t)-R6 (q t) at gap
  have newGap := (fourthRank dt).2.2
  have gq : ClockSevenTwelve.Gate ReachesOne (ClockSevenTwelve.q t) :=
    below (q t) (by unfold q; omega) (by unfold q; omega) (by omega)
  have anchor := paid step gm hw shape level
    (below _ (form t).1 (form t).2.1 (by omega)) small
  have mid := ClockSevenTwelve.middleExit (P:=ReachesOne) (t:=t) (m:=m)
    step (by omega) hw shape level gq
  obtain ⟨k,_,e⟩ := shortMeet ok
  rw [along step k (3*M-1),e,← along step k (27*M-5)] at mid
  exact ⟨⟨gap,(ClockSevenTwelve.secondMargin dt).2,(alternateRank dt).2,newGap⟩,
    fun _ => mid.mpr anchor,fun _ => left⟩

theorem sharedOne {t m w M z j : ℕ} (gm : 5 ≤ m) (hw : 0 < w)
    (shape : 6496+6561*t=8^m*w) (level : 9^(m+1)*w+1=16*M)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (d : M=2*z) (h : 3*z=7293+16384*j) :
    Margins t ∧ (ReachesOne (u t) ↔ ReachesOne (v t)) :=
  earlyComparison gm hw shape level below
    ⟨(9,254),by decide,by change M%512=254; have := firstRow d h; omega⟩

theorem beforeCut {t m w : ℕ} (gm : 5 ≤ m) (hw : 0 < w)
    (shape : 6496+6561*t=8^m*w)
    (res : (9^(m+1)*w+33)%8192=4096)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    Margins t ∧ (ReachesOne (u t) ↔ ReachesOne (v t)) := by
  let M := (9^(m+1)*w+1)/16
  have level : 9^(m+1)*w+1=16*M := by unfold M; omega
  have test : M%512=254 := by unfold M; omega
  exact earlyComparison gm hw shape level below ⟨(9,254),by decide,test⟩

theorem early44 {n t : ℕ} (h : n%512=21)
    (shape : 6496+6561*t=8^44*(93751+104976*n))
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    Margins t ∧ (ReachesOne (u t) ↔ ReachesOne (v t)) := by
  apply beforeCut (m:=44) (t:=t) (Nat.le_of_lt (by decide))
    (Nat.add_pos_left (by decide) _) shape _ below
  have e : n = 21+512*(n/512) := by omega
  rw [e]
  omega

end CollatzConjecture.ClockSevenEarly
