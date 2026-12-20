import Collatz.Community.Ledger.TriplingNegativeSeventeenSurvival
import Collatz.Community.Ledger.TriplingOneFamilyWitnessRecord

/-!
Concrete survival and original-support funding for the first signed chart.
The two literal row incidences remain explicit because the canonical useAt API
is abstract. All source, parity, full-horizon, CRT and price calculations below
are kernel proofs. Original data: "Collatz reduces to one profile" (9 Dec2026).
-/
namespace CollatzConjecture.TriplingSignedFirstSources
open Function TriplingBinarySurvivalRays TriplingOneFamilySourceExcision
open TriplingOneFamilyWitnessRecord
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

private theorem step0 (t : ℕ) : shortcutStep (6394695+33554432*t)=9592043+50331648*t := by
  have he : ¬ Even (6394695+33554432*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step1 (t : ℕ) : shortcutStep (9592043+50331648*t)=14388065+75497472*t := by
  have he : ¬ Even (9592043+50331648*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step2 (t : ℕ) : shortcutStep (14388065+75497472*t)=21582098+113246208*t := by
  have he : ¬ Even (14388065+75497472*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step3 (t : ℕ) : shortcutStep (21582098+113246208*t)=10791049+56623104*t := by
  have he : Even (21582098+113246208*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem step4 (t : ℕ) : shortcutStep (10791049+56623104*t)=16186574+84934656*t := by
  have he : ¬ Even (10791049+56623104*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step5 (t : ℕ) : shortcutStep (16186574+84934656*t)=8093287+42467328*t := by
  have he : Even (16186574+84934656*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem step6 (t : ℕ) : shortcutStep (8093287+42467328*t)=12139931+63700992*t := by
  have he : ¬ Even (8093287+42467328*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step7 (t : ℕ) : shortcutStep (12139931+63700992*t)=18209897+95551488*t := by
  have he : ¬ Even (12139931+63700992*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step8 (t : ℕ) : shortcutStep (18209897+95551488*t)=27314846+143327232*t := by
  have he : ¬ Even (18209897+95551488*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step9 (t : ℕ) : shortcutStep (27314846+143327232*t)=13657423+71663616*t := by
  have he : Even (27314846+143327232*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem step10 (t : ℕ) : shortcutStep (13657423+71663616*t)=20486135+107495424*t := by
  have he : ¬ Even (13657423+71663616*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step11 (t : ℕ) : shortcutStep (20486135+107495424*t)=30729203+161243136*t := by
  have he : ¬ Even (20486135+107495424*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step12 (t : ℕ) : shortcutStep (30729203+161243136*t)=46093805+241864704*t := by
  have he : ¬ Even (30729203+161243136*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step13 (t : ℕ) : shortcutStep (46093805+241864704*t)=69140708+362797056*t := by
  have he : ¬ Even (46093805+241864704*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step14 (t : ℕ) : shortcutStep (69140708+362797056*t)=34570354+181398528*t := by
  have he : Even (69140708+362797056*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem step15 (t : ℕ) : shortcutStep (34570354+181398528*t)=17285177+90699264*t := by
  have he : Even (34570354+181398528*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem step16 (t : ℕ) : shortcutStep (17285177+90699264*t)=25927766+136048896*t := by
  have he : ¬ Even (17285177+90699264*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step17 (t : ℕ) : shortcutStep (25927766+136048896*t)=12963883+68024448*t := by
  have he : Even (25927766+136048896*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem step18 (t : ℕ) : shortcutStep (12963883+68024448*t)=19445825+102036672*t := by
  have he : ¬ Even (12963883+68024448*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step19 (t : ℕ) : shortcutStep (19445825+102036672*t)=29168738+153055008*t := by
  have he : ¬ Even (19445825+102036672*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step20 (t : ℕ) : shortcutStep (29168738+153055008*t)=14584369+76527504*t := by
  have he : Even (29168738+153055008*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem step21 (t : ℕ) : shortcutStep (14584369+76527504*t)=21876554+114791256*t := by
  have he : ¬ Even (14584369+76527504*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step22 (t : ℕ) : shortcutStep (21876554+114791256*t)=10938277+57395628*t := by
  have he : Even (21876554+114791256*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem step23 (t : ℕ) : shortcutStep (10938277+57395628*t)=16407416+86093442*t := by
  have he : ¬ Even (10938277+57395628*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

private theorem step24 (t : ℕ) : shortcutStep (16407416+86093442*t)=8203708+43046721*t := by
  have he : Even (16407416+86093442*t) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem prefix_cell (t : ℕ) :
    shortcutStep^[25] (6394695+33554432*t)=8203708+43046721*t ∧
    ∀ i ≤ 25, 6394695+33554432*t ≤ shortcutStep^[i] (6394695+33554432*t) := by
  have e0 : shortcutStep^[0] (6394695+33554432*t)=6394695+33554432*t := rfl
  have e1 : shortcutStep^[1] (6394695+33554432*t)=9592043+50331648*t := by rw [iterate_succ_apply',e0,step0]
  have e2 : shortcutStep^[2] (6394695+33554432*t)=14388065+75497472*t := by rw [iterate_succ_apply',e1,step1]
  have e3 : shortcutStep^[3] (6394695+33554432*t)=21582098+113246208*t := by rw [iterate_succ_apply',e2,step2]
  have e4 : shortcutStep^[4] (6394695+33554432*t)=10791049+56623104*t := by rw [iterate_succ_apply',e3,step3]
  have e5 : shortcutStep^[5] (6394695+33554432*t)=16186574+84934656*t := by rw [iterate_succ_apply',e4,step4]
  have e6 : shortcutStep^[6] (6394695+33554432*t)=8093287+42467328*t := by rw [iterate_succ_apply',e5,step5]
  have e7 : shortcutStep^[7] (6394695+33554432*t)=12139931+63700992*t := by rw [iterate_succ_apply',e6,step6]
  have e8 : shortcutStep^[8] (6394695+33554432*t)=18209897+95551488*t := by rw [iterate_succ_apply',e7,step7]
  have e9 : shortcutStep^[9] (6394695+33554432*t)=27314846+143327232*t := by rw [iterate_succ_apply',e8,step8]
  have e10 : shortcutStep^[10] (6394695+33554432*t)=13657423+71663616*t := by rw [iterate_succ_apply',e9,step9]
  have e11 : shortcutStep^[11] (6394695+33554432*t)=20486135+107495424*t := by rw [iterate_succ_apply',e10,step10]
  have e12 : shortcutStep^[12] (6394695+33554432*t)=30729203+161243136*t := by rw [iterate_succ_apply',e11,step11]
  have e13 : shortcutStep^[13] (6394695+33554432*t)=46093805+241864704*t := by rw [iterate_succ_apply',e12,step12]
  have e14 : shortcutStep^[14] (6394695+33554432*t)=69140708+362797056*t := by rw [iterate_succ_apply',e13,step13]
  have e15 : shortcutStep^[15] (6394695+33554432*t)=34570354+181398528*t := by rw [iterate_succ_apply',e14,step14]
  have e16 : shortcutStep^[16] (6394695+33554432*t)=17285177+90699264*t := by rw [iterate_succ_apply',e15,step15]
  have e17 : shortcutStep^[17] (6394695+33554432*t)=25927766+136048896*t := by rw [iterate_succ_apply',e16,step16]
  have e18 : shortcutStep^[18] (6394695+33554432*t)=12963883+68024448*t := by rw [iterate_succ_apply',e17,step17]
  have e19 : shortcutStep^[19] (6394695+33554432*t)=19445825+102036672*t := by rw [iterate_succ_apply',e18,step18]
  have e20 : shortcutStep^[20] (6394695+33554432*t)=29168738+153055008*t := by rw [iterate_succ_apply',e19,step19]
  have e21 : shortcutStep^[21] (6394695+33554432*t)=14584369+76527504*t := by rw [iterate_succ_apply',e20,step20]
  have e22 : shortcutStep^[22] (6394695+33554432*t)=21876554+114791256*t := by rw [iterate_succ_apply',e21,step21]
  have e23 : shortcutStep^[23] (6394695+33554432*t)=10938277+57395628*t := by rw [iterate_succ_apply',e22,step22]
  have e24 : shortcutStep^[24] (6394695+33554432*t)=16407416+86093442*t := by rw [iterate_succ_apply',e23,step23]
  have e25 : shortcutStep^[25] (6394695+33554432*t)=8203708+43046721*t := by rw [iterate_succ_apply',e24,step24]
  refine ⟨e25,?_⟩
  intro i hi
  interval_cases i
  · simp only [iterate_zero_apply,le_refl]
  · rw [e1]
    exact Nat.add_le_add (by decide : 6394695 ≤ 9592043) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 50331648))
  · rw [e2]
    exact Nat.add_le_add (by decide : 6394695 ≤ 14388065) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 75497472))
  · rw [e3]
    exact Nat.add_le_add (by decide : 6394695 ≤ 21582098) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 113246208))
  · rw [e4]
    exact Nat.add_le_add (by decide : 6394695 ≤ 10791049) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 56623104))
  · rw [e5]
    exact Nat.add_le_add (by decide : 6394695 ≤ 16186574) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 84934656))
  · rw [e6]
    exact Nat.add_le_add (by decide : 6394695 ≤ 8093287) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 42467328))
  · rw [e7]
    exact Nat.add_le_add (by decide : 6394695 ≤ 12139931) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 63700992))
  · rw [e8]
    exact Nat.add_le_add (by decide : 6394695 ≤ 18209897) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 95551488))
  · rw [e9]
    exact Nat.add_le_add (by decide : 6394695 ≤ 27314846) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 143327232))
  · rw [e10]
    exact Nat.add_le_add (by decide : 6394695 ≤ 13657423) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 71663616))
  · rw [e11]
    exact Nat.add_le_add (by decide : 6394695 ≤ 20486135) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 107495424))
  · rw [e12]
    exact Nat.add_le_add (by decide : 6394695 ≤ 30729203) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 161243136))
  · rw [e13]
    exact Nat.add_le_add (by decide : 6394695 ≤ 46093805) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 241864704))
  · rw [e14]
    exact Nat.add_le_add (by decide : 6394695 ≤ 69140708) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 362797056))
  · rw [e15]
    exact Nat.add_le_add (by decide : 6394695 ≤ 34570354) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 181398528))
  · rw [e16]
    exact Nat.add_le_add (by decide : 6394695 ≤ 17285177) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 90699264))
  · rw [e17]
    exact Nat.add_le_add (by decide : 6394695 ≤ 25927766) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 136048896))
  · rw [e18]
    exact Nat.add_le_add (by decide : 6394695 ≤ 12963883) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 68024448))
  · rw [e19]
    exact Nat.add_le_add (by decide : 6394695 ≤ 19445825) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 102036672))
  · rw [e20]
    exact Nat.add_le_add (by decide : 6394695 ≤ 29168738) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 153055008))
  · rw [e21]
    exact Nat.add_le_add (by decide : 6394695 ≤ 14584369) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 76527504))
  · rw [e22]
    exact Nat.add_le_add (by decide : 6394695 ≤ 21876554) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 114791256))
  · rw [e23]
    exact Nat.add_le_add (by decide : 6394695 ≤ 10938277) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 57395628))
  · rw [e24]
    exact Nat.add_le_add (by decide : 6394695 ≤ 16407416) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 86093442))
  · rw [e25]
    exact Nat.add_le_add (by decide : 6394695 ≤ 8203708) (Nat.mul_le_mul_right t (by decide : 33554432 ≤ 43046721))

/-- The original helper source's exact25-step entry, including all prefix bounds. -/
theorem helper_prefix {m y : ℕ}
    (relation : 4782969*m+75679345=67108864*y) :
    shortcutStep^[25] m=18*y-17 ∧ ∀ i ≤ 25, m ≤ shortcutStep^[i] m := by
  have residue : m%33554432=6394695 := by
    have scaled : 6737830608897*m+106610477132985=94537129132032*y := by omega
    have hc := congrArg (fun a : ℕ => a%33554432) scaled
    norm_num [Nat.add_mod,Nat.mul_mod] at hc
    clear * - hc
    omega
  obtain ⟨t,ht⟩ : ∃ t, m=6394695+33554432*t := ⟨m/33554432,by clear * - residue; omega⟩
  rw [ht]
  have p := prefix_cell t
  constructor
  · rw [p.1]
    have scaled : 67108864*(18*y)=67108864*(8203725+43046721*t) := by
      calc
        67108864*(18*y)=18*(67108864*y) := by ring
        _=18*(4782969*m+75679345) := by rw [relation]
        _=67108864*(8203725+43046721*t) := by rw [ht]; ring
    have endpoint : 18*y=8203725+43046721*t :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0<67108864) scaled
    rw [endpoint]
    clear * - t
    omega
  · exact p.2

private theorem powers_budget {h d : ℕ} (hd : 2*d ≤ h) : 2^(h+d) ≤ 3^h := by
  have a := Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) d
  have b := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (h-2*d)
  have c := Nat.mul_le_mul a b
  have e1 : 3*d+(h-2*d)=h+d := by omega
  have e2 : 2*d+(h-2*d)=h := by omega
  simpa only [←pow_mul,←pow_add,e1,e2] using c

/-- A bounded odd cofactor need not itself be a Mersenne number. -/
theorem minus_one_survives {h u : ℕ} (hu : 0<u) (budget : 2*u.size ≤ h) :
    Survives (2^h*u-1) := by
  let d := u.size
  have ub : u<2^d := Nat.size_le.mp (le_refl u.size)
  have gain : 2^(h+d) ≤ 3^h := powers_budget budget
  have positive : 1 ≤ 2^h*u := Nat.succ_le_of_lt (by positivity : 0<2^h*u)
  have one : 1 ≤ 2^d := Nat.succ_le_of_lt (by positivity : 0<2^d)
  have buffer : 2^d*(2^h*u-1) ≤ 3^h*u-1 := by
    have b : 2^d*(2^h*u-1)+1 ≤ 3^h*u := by
      calc
        2^d*(2^h*u-1)+1 ≤ 2^d*(2^h*u-1)+2^d*1 := by omega
        _ = 2^d*(2^h*u) := by rw [←Nat.mul_add,Nat.sub_add_cancel positive]
        _ ≤ 3^h*u := by
          have g := Nat.mul_le_mul_right u gain
          simpa only [pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using g
    omega
  apply TriplingBinarySurvivalRays.survives_crest (m:=0) (h:=h) (d:=d) (q:=u) hu
  · intro i hi
    have : i=0 := by omega
    subst i
    simp
  · rfl
  · rw [pow_add]
    exact (Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_pos_left ub (by positivity))
  · exact buffer

/-- Survival of the row233 source, at a fixed physical y and full source horizon. -/
theorem helper_survives {H u m : ℕ} (hu : 0<u)
    (relation : 4782969*m+75679345=67108864*(2^H*u))
    (horizon : H+u.size+4 ≤ 25+11*((H+1)/11)+((H+1)/11)/11) : Survives m := by
  let L := (H+1)/11
  let r := (H+1)%11
  let v := 2^r*(9*u)
  have eqH : 11*L+r=H+1 := by dsimp [L,r]; clear * - H; omega
  have poweq : 2048^L*2^r=2^(H+1) := by
    rw [show (2048:ℕ)=2^11 by decide,←pow_mul,←pow_add,eqH]
  have centre : 2048^L*v=18*(2^H*u) := by
    dsimp [v]
    rw [←Nat.mul_assoc,poweq,pow_succ]
    ring
  have hy : 0<2^H*u := by positivity
  have p := helper_prefix relation
  have mv : m<16*(2^H*u) := by clear * - relation; omega
  have ub : u<2^u.size := Nat.size_le.mp (le_refl u.size)
  have cap : m<2^(H+u.size+4) := by
    have larger := Nat.mul_lt_mul_of_pos_left ub (by positivity : 0<16*2^H)
    have form : 16*2^H*2^u.size=2^(H+u.size+4) := by rw [pow_add,pow_add]; norm_num; ring
    rw [←form]
    exact mv.trans (by simpa only [Nat.mul_assoc] using larger)
  apply TriplingNegativeSeventeenSurvival.survives_crest (m:=25) (L:=L) (v:=v)
  · dsimp [v]; positivity
  · rw [centre]; clear * - hy; omega
  · exact p.2
  · rw [p.1,centre]
  · exact cap.trans_le (Nat.pow_le_pow_right (by decide : 0<2) horizon)

/-- The requested all-height cone, with its source-integrality equation explicit. -/
theorem requested_cone {H u m : ℕ} (height : 4096 ≤ H) (hu : 0<u)
    (cofactor : u.size ≤ (H+2)/121)
    (relation : 4782969*m+75679345=67108864*(2^H*u)) :
    Survives (2^(H-1)*u-1) ∧ Survives m := by
  constructor
  · exact minus_one_survives hu (by clear relation; omega)
  · exact helper_survives hu relation (by clear relation; omega)

/-- The sharper cofactor window provided by the same cycle buffer. -/
theorem stronger_cone {H u m : ℕ} (height : 2177 ≤ H) (hu : 0<u)
    (cofactor : u.size ≤ (H+1)/121+22-(H+1)%11)
    (relation : 4782969*m+75679345=67108864*(2^H*u)) :
    Survives (2^(H-1)*u-1) ∧ Survives m := by
  constructor
  · exact minus_one_survives hu (by clear relation; omega)
  · exact helper_survives hu relation (by clear relation; omega)

/-- The exact CRT condition supplies nonnegative literal parameters in both rows. -/
theorem source_parameters {y : ℕ} (large : 1761280 ≤ y)
    (binary : 4096 ∣ y) (ternary : (524288*y)%387420489=2595613496%387420489) :
    ∃ t s, y=1761280+995328*t ∧ 524288*y=2595613496+1549681956*s := by
  obtain ⟨z,hz⟩ := binary
  let q := (524288*y)/387420489
  have hq : 271090562+387420489*q=524288*y := by
    have h := Nat.mod_add_div (524288*y) 387420489
    rw [ternary] at h
    norm_num at h
    simpa only [q] using h
  have hy243 : y%243=16 := by
    have scaled : 40392493738+57725652861*q=78118912*y := by clear * - hq; omega
    have hc := congrArg (fun a : ℕ => a%243) scaled
    norm_num [Nat.add_mod,Nat.mul_mod] at hc
    exact hc.symm
  have hz243 : z%243=187 := by
    have h : 16+243*(y/243)=4096*z := by
      have h := Nat.mod_add_div y 243
      clear * - h hy243 hz
      omega
    have scaled : 1888+28674*(y/243)=483328*z := by clear * - h; omega
    have hc := congrArg (fun a : ℕ => a%243) scaled
    norm_num [Nat.add_mod,Nat.mul_mod] at hc
    exact hc.symm
  have hq4 : q%4=2 := by
    have hc := congrArg (fun a : ℕ => a%4) hq
    norm_num [Nat.add_mod,Nat.mul_mod] at hc
    clear * - hc
    omega
  refine ⟨(z-430)/243,(q-6)/4,?_,?_⟩
  · clear * - large hz hz243; omega
  · clear * - large hq hq4; omega

#print axioms helper_prefix
#print axioms minus_one_survives
#print axioms helper_survives
#print axioms requested_cone
#print axioms stronger_cone
#print axioms source_parameters

/-- Both original sparse prices, using precisely the two literal source incidences.
No survival, strengthened induction hypothesis, or changed support is assumed. -/
theorem original_prices {useAt : ℕ → ℕ → Prop}
    (row9013 : ∀ t, useAt (880639+497664*t) (253624186+143327232*t))
    (row233 : ∀ s, useAt (69447+41472*s) (703162+419904*s))
    {H u : ℕ} (height : 2177 ≤ H) (hu : 0<u)
    (cofactor : u.size ≤ (H+1)/121+22-(H+1)%11)
    (ternary : (524288*(2^H*u))%387420489=2595613496%387420489) :
    let B := 10+144*(2^H*u-1)
    let C := 10+144*((524288*(2^H*u)-587093)/531441)
    supportRank (OriginalSupport useAt Survives) B=B ∧
    supportRank (OriginalSupport useAt Survives) C=C ∧ C<B := by
  have large : 1761280 ≤ 2^H*u := by
    have p : 1761280 ≤ 2^H := calc
      1761280 ≤ (2:ℕ)^21 := by norm_num
      _ ≤ 2^H := Nat.pow_le_pow_right (by decide : 0<2) (by clear * - height; omega)
    exact p.trans (Nat.le_mul_of_pos_right _ hu)
  have fact : 2^H=4096*2^(H-12) := by
    rw [show (4096:ℕ)=2^12 by decide,←pow_add]
    congr 1
    clear * - height
    omega
  have binary : 4096 ∣ 2^H*u := ⟨2^(H-12)*u,by rw [fact]; ring⟩
  obtain ⟨t,s,yt,ys⟩ := source_parameters large binary ternary
  have relation : 4782969*(69447+41472*s)+75679345=67108864*(2^H*u) := by clear * - ys; omega
  have survives := stronger_cone height hu cofactor relation
  have power : 2*2^(H-1)=2^H := by
    calc
      2*2^(H-1)=2^((H-1)+1) := by rw [pow_succ]; ring
      _=2^H := by congr 1; clear * - height; omega
  have twice : 2*(2^(H-1)*u)=2^H*u := by rw [←Nat.mul_assoc,power]
  have sourceN : 880639+497664*t=2^(H-1)*u-1 := by clear * - yt twice; omega
  have survivesN : Survives (880639+497664*t) := by rw [sourceN]; exact survives.1
  have rankN := original_source_rank (E:=Survives) (by clear * - t; omega : 1<880639+497664*t) survivesN (row9013 t)
  have rankM := original_source_rank (E:=Survives) (by clear * - s; omega : 1<69447+41472*s) survives.2 (row233 s)
  have eqB : 10+144*(2^H*u-1)=253624186+143327232*t := by clear * - yt; omega
  have eqC : 10+144*((524288*(2^H*u)-587093)/531441)=703162+419904*s := by clear * - ys; omega
  dsimp only
  rw [eqB,eqC]
  exact ⟨rankN,rankM,by clear * - yt ys; omega⟩

/-- The initially proposed narrower cone follows from the stronger checked one. -/
theorem requested_prices {useAt : ℕ → ℕ → Prop}
    (row9013 : ∀ t, useAt (880639+497664*t) (253624186+143327232*t))
    (row233 : ∀ s, useAt (69447+41472*s) (703162+419904*s))
    {H u : ℕ} (height : 4096 ≤ H) (hu : 0<u)
    (cofactor : u.size ≤ (H+2)/121)
    (ternary : (524288*(2^H*u))%387420489=2595613496%387420489) :
    let B := 10+144*(2^H*u-1)
    let C := 10+144*((524288*(2^H*u)-587093)/531441)
    supportRank (OriginalSupport useAt Survives) B=B ∧
    supportRank (OriginalSupport useAt Survives) C=C ∧ C<B :=
  original_prices row9013 row233 (by clear * - height; omega) hu (by clear * - height cofactor; omega) ternary

#print axioms original_prices
#print axioms requested_prices

end CollatzConjecture.TriplingSignedFirstSources
