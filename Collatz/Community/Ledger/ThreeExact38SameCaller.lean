import Collatz.Community.Ledger.ThreeSaturated303ResidueRank
import Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
import Collatz.Community.Ledger.TriplingFullHorizonProgression

/-! The exact-height-38 row-303 comparison at the unchanged saturated caller. -/
namespace CollatzConjecture.ThreeExact38SameCaller
open Function TriplingNineStackedThree ThreeSaturated303ResidueRank
open private saturated_low from Collatz.Community.Ledger.ThreeSaturated303ResidueRank
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def caller (t : ℕ) := 4947802324992*t+3756664728235

private theorem callerPrice (t : ℕ) : W303 (caller t)=384*caller t := by
  have bot : Bottom (caller t) := Or.inr (Or.inl (by unfold caller; omega))
  obtain ⟨fr,_,tier0⟩ := bottom_data _ bot
  have mark : caller t%144=91 ∧ 2^8 ∣ 3*caller t-1 := by
    unfold caller
    norm_num
    omega
  simp only [W303,ite_eq_left (Or.inr mark),rank,ite_eq_left fr,tier0,weight,one_mul]

private theorem trace {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k a b A C t : ℕ) (factor : a=2^k*(a/2^k))
    (slope : shortcutSlope k b*(a/2^k)=A) (last : shortcutStep^[k] b=C) :
    P (a*t+b) ↔ P (A*t+C) := by
  have start : a*t+b=b+2^k*((a/2^k)*t) := by
    calc a*t+b = (2^k*(a/2^k))*t+b := congrArg (fun z => z*t+b) factor
         _ = _ := by ring
  have ev : shortcutStep^[k] (a*t+b)=A*t+C := by
    rw [start,shortcutIterate_add_pow,last,←Nat.mul_assoc,slope,Nat.add_comm]
  simpa only [ev] using TriplingR3NativeAdapter.labels hp k (a*t+b)

variable {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
include hp

private theorem gate1 (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (1162261467*t+882457781) ↔ P (2541865828329*t+1929935166031) := by
  have tariff : W303 (4947802324992*t+3756664728379) ≤ 81*(4947802324992*t+3756664728379) := by
    rw [saturated_low (by omega) (by omega)]
    have eqn : (4947802324992*t+3756664728379)=91+144*(34359738368*t+26087949502) := by omega
    rw [eqn,residueRank_303]
    split_ifs <;> omega
  have cheap : 81*(4947802324992*t+3756664728379)<384*caller t := by unfold caller; omega
  have price := tariff.trans_lt cheap
  rw [←callerPrice] at price
  have bought := below (4947802324992*t+3756664728379) (by omega) (by omega) price
  rw [show 9*(4947802324992*t+3756664728379)-1=44530220924928*t+33809982555410 by omega] at bought
  exact (trace hp 39 4947802324992 3756664728379 1162261467 882457781 t (by decide) (by decide +kernel) (by decide +kernel)).symm.trans (bought.trans (trace hp 39 44530220924928 33809982555410 2541865828329 1929935166031 t (by decide) (by decide +kernel) (by decide +kernel)))

private theorem gate2 (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (1162261467*t+882457781) ↔ P (7625597484987*t+5789805498170) := by
  have tariff : W303 (6262062317568*t+4754528796916) ≤ 81*(6262062317568*t+4754528796916) := by
    rw [saturated_low (by omega) (by omega)]
    have eqn : (6262062317568*t+4754528796916)=244+288*(21743271936*t+16508780544) := by omega
    rw [eqn,residueRank_224]
    split_ifs <;> omega
  have cheap : 81*(6262062317568*t+4754528796916)<384*caller t := by unfold caller; omega
  have price := tariff.trans_lt cheap
  rw [←callerPrice] at price
  have bought := below (6262062317568*t+4754528796916) (by omega) (by omega) price
  rw [show 9*(6262062317568*t+4754528796916)-1=56358560858112*t+42790759172243 by omega] at bought
  exact (trace hp 33 6262062317568 4754528796916 1162261467 882457781 t (by decide) (by decide +kernel) (by decide +kernel)).symm.trans (bought.trans (trace hp 33 56358560858112 42790759172243 7625597484987 5789805498170 t (by decide) (by decide +kernel) (by decide +kernel)))

private theorem gate3 (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (7625597484987*t+5789805498170) ↔ P (31381059609*t+23826360077) := by
  have tariff : W303 (16698832846848*t+12678743458459) ≤ 81*(16698832846848*t+12678743458459) := by
    rw [saturated_low (by omega) (by omega)]
    have eqn : (16698832846848*t+12678743458459)=91+144*(115964116992*t+88046829572) := by omega
    rw [eqn,residueRank_303]
    split_ifs <;> omega
  have cheap : 81*(16698832846848*t+12678743458459)<384*caller t := by unfold caller; omega
  have price := tariff.trans_lt cheap
  rw [←callerPrice] at price
  have bought := below (16698832846848*t+12678743458459) (by omega) (by omega) price
  rw [show 9*(16698832846848*t+12678743458459)-1=150289495621632*t+114108691126130 by omega] at bought
  exact (trace hp 36 16698832846848 12678743458459 7625597484987 5789805498170 t (by decide) (by decide +kernel) (by decide +kernel)).symm.trans (bought.trans (trace hp 36 150289495621632 114108691126130 31381059609 23826360077 t (by decide) (by decide +kernel) (by decide +kernel)))

private theorem gate4 (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (1162261467*t+882457781) ↔ P (94143178827*t+71479080224) := by
  have tariff : W303 (9895604649984*t+7513329456532) ≤ 128*(9895604649984*t+7513329456532) := by
    rw [saturated_low (by omega) (by omega)]
    have eqn : (9895604649984*t+7513329456532)=244+288*(34359738368*t+26087949501) := by omega
    rw [eqn,residueRank_224]
    split_ifs <;> omega
  have cheap : 128*(9895604649984*t+7513329456532)<384*caller t := by unfold caller; omega
  have price := tariff.trans_lt cheap
  rw [←callerPrice] at price
  have bought := below (9895604649984*t+7513329456532) (by omega) (by omega) price
  rw [show 9*(9895604649984*t+7513329456532)-1=89060441849856*t+67619965108787 by omega] at bought
  exact (trace hp 40 9895604649984 7513329456532 1162261467 882457781 t (by decide) (by decide +kernel) (by decide +kernel)).symm.trans (bought.trans (trace hp 40 89060441849856 67619965108787 94143178827 71479080224 t (by decide) (by decide +kernel) (by decide +kernel)))

private theorem gate5 (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (31381059609*t+23826360077) ↔ P (22876792454961*t+17369416493855) := by
  have tariff : W303 (21134460321792*t+16046534689012) ≤ 81*(21134460321792*t+16046534689012) := by
    rw [saturated_low (by omega) (by omega)]
    have eqn : (21134460321792*t+16046534689012)=244+288*(73383542784*t+55717134336) := by omega
    rw [eqn,residueRank_224]
    split_ifs <;> omega
  have cheap : 81*(21134460321792*t+16046534689012)<384*caller t := by unfold caller; omega
  have price := tariff.trans_lt cheap
  rw [←callerPrice] at price
  have bought := below (21134460321792*t+16046534689012) (by omega) (by omega) price
  rw [show 9*(21134460321792*t+16046534689012)-1=190210142896128*t+144418812201107 by omega] at bought
  exact (trace hp 30 21134460321792 16046534689012 31381059609 23826360077 t (by decide) (by decide +kernel) (by decide +kernel)).symm.trans (bought.trans (trace hp 30 190210142896128 144418812201107 22876792454961 17369416493855 t (by decide) (by decide +kernel) (by decide +kernel)))

private theorem gate6 (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (68630377364883*t+52108249481594) ↔ P (22876792454961*t+17369416493855) := by
  have tariff : W303 (7044820107264*t+5348844896338) ≤ 243*(7044820107264*t+5348844896338) := by
    rw [saturated_low (by omega) (by omega)]
    have eqn : (7044820107264*t+5348844896338)=82+288*(24461180928*t+18572378112) := by omega
    rw [eqn,residueRank_314]
    split_ifs <;> omega
  have cheap : 243*(7044820107264*t+5348844896338)<384*caller t := by unfold caller; omega
  have price := tariff.trans_lt cheap
  rw [←callerPrice] at price
  have bought := below (7044820107264*t+5348844896338) (by omega) (by omega) price
  rw [show 9*(7044820107264*t+5348844896338)-1=63403380965376*t+48139604067041 by omega] at bought
  exact (trace hp 30 7044820107264 5348844896338 68630377364883 52108249481594 t (by decide) (by decide +kernel) (by decide +kernel)).symm.trans (bought.trans (trace hp 30 63403380965376 48139604067041 22876792454961 17369416493855 t (by decide) (by decide +kernel) (by decide +kernel)))

private theorem gate7 (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (68630377364883*t+52108249481594) ↔ P (282429536481*t+214437240665) := by
  have tariff : W303 (7522959753216*t+5711876849755) ≤ 81*(7522959753216*t+5711876849755) := by
    rw [saturated_low (by omega) (by omega)]
    have eqn : (7522959753216*t+5711876849755)=91+144*(52242776064*t+39665811456) := by omega
    rw [eqn,residueRank_303]
    split_ifs <;> omega
  have cheap : 81*(7522959753216*t+5711876849755)<384*caller t := by unfold caller; omega
  have price := tariff.trans_lt cheap
  rw [←callerPrice] at price
  have bought := below (7522959753216*t+5711876849755) (by omega) (by omega) price
  rw [show 9*(7522959753216*t+5711876849755)-1=67706637778944*t+51406891647794 by omega] at bought
  exact (trace hp 19 7522959753216 5711876849755 68630377364883 52108249481594 t (by decide) (by decide +kernel) (by decide +kernel)).symm.trans (bought.trans (trace hp 19 67706637778944 51406891647794 282429536481 214437240665 t (by decide) (by decide +kernel) (by decide +kernel)))

theorem residual (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (155+3^23*(41+54*t)) ↔ P (7+3^19*(41+54*t)) := by
  have leftEq : 155+3^23*(41+54*t)=5083731656658*t+3859870332062 := by norm_num <;> omega
  have rightEq : 7+3^19*(41+54*t)=62762119218*t+47652720154 := by norm_num <;> omega
  rw [rightEq,leftEq]
  calc P (5083731656658*t+3859870332062) ↔ P (2541865828329*t+1929935166031) := trace hp 1 5083731656658 3859870332062 2541865828329 1929935166031 t (by decide) (by decide +kernel) (by decide +kernel)
       _ ↔ P (1162261467*t+882457781) := (gate1 hp t below).symm
       _ ↔ P (7625597484987*t+5789805498170) := (gate2 hp t below)
       _ ↔ P (31381059609*t+23826360077) := (gate3 hp t below)
       _ ↔ P (62762119218*t+47652720154) := (trace hp 1 62762119218 47652720154 31381059609 23826360077 t (by decide) (by decide +kernel) (by decide +kernel)).symm

theorem physical (t : ℕ) (below : TriplingAgreementBelowWith W303 P (caller t)) :
    P (caller t) ↔ P (9*caller t-1) := by
  have leftEq : caller t=4947802324992*t+3756664728235 := by unfold caller; norm_num <;> omega
  have rightEq : 9*caller t-1=44530220924928*t+33809982554114 := by unfold caller; norm_num <;> omega
  rw [rightEq,leftEq]
  calc P (4947802324992*t+3756664728235) ↔ P (94143178827*t+71479080224) := trace hp 39 4947802324992 3756664728235 94143178827 71479080224 t (by decide) (by decide +kernel) (by decide +kernel)
       _ ↔ P (1162261467*t+882457781) := (gate4 hp t below).symm
       _ ↔ P (7625597484987*t+5789805498170) := (gate2 hp t below)
       _ ↔ P (31381059609*t+23826360077) := (gate3 hp t below)
       _ ↔ P (22876792454961*t+17369416493855) := (gate5 hp t below)
       _ ↔ P (68630377364883*t+52108249481594) := (gate6 hp t below).symm
       _ ↔ P (282429536481*t+214437240665) := (gate7 hp t below)
       _ ↔ P (44530220924928*t+33809982554114) := (trace hp 39 44530220924928 33809982554114 282429536481 214437240665 t (by decide) (by decide +kernel) (by decide +kernel)).symm

/-- Exact height 38 on the original row, with only its same-caller Below. -/
theorem exact38 (i n : ℕ) (odd : n%2=1) (eqn : 272+432*i=2^38*n)
    (below : TriplingAgreementBelowWith W303 P (91+144*i)) :
    P (91+144*i) ↔ P (9*(91+144*i)-1) := by
  let r : Fin 54 := ⟨n%54,Nat.mod_lt _ (by decide)⟩
  have test : ∀ r : Fin 54, r.val%2=1 → (2^38*r.val)%432=272 → r.val=41 := by decide +kernel
  have modE : (2^38*r.val)%432=272 := by
    have hz := Nat.mod_add_div n 54
    have hz' : 2^38*n=2^38*r.val+432*(34359738368*(n/54)) := by
      dsimp [r]
      omega
    have m := congrArg (fun z : ℕ => z%432) eqn
    change (272+432*i)%432=(2^38*n)%432 at m
    rw [hz', Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at m
    exact m.symm
  have good := test r (by dsimp [r]; omega) modE
  change n%54=41 at good
  have parent : 91+144*i=caller (n/54) := by
    unfold caller
    have h := Nat.mod_add_div n 54
    omega
  rw [parent] at below ⊢
  exact physical hp _ below

end CollatzConjecture.ThreeExact38SameCaller
