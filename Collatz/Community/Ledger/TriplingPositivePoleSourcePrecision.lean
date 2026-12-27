import Collatz.Community.Ledger.TriplingPositivePoleSourceSurvival

/-! Independent height and shadow precision for the positive-pole source.
This companion reuses the checked fixed head and positive-cycle formulas.
It asserts ordinary source survival, not a two-arm profile comparison. -/
namespace CollatzConjecture.TriplingPositivePoleSourcePrecision
open Function TriplingBinarySurvivalRays TriplingSurvivingSourceTransfer
open TriplingPositivePoleSourceSurvival
open private cycle_power crest_room forced_head climb append_safe from
  Collatz.Community.Ledger.TriplingPositivePoleSourceSurvival
open private odd_run from Collatz.Community.Ledger.TriplingBinarySurvivalRays
open private period_of_odd from Collatz.Community.Ledger.TriplingOriginal214Receiver83Source

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem growth_even (j : ℕ) : 512*2^(192+4*j)  ≤  3^(140+3*j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 192+4*(j+1)=(192+4*j)+4 by omega,
      show 140+3*(j+1)=(140+3*j)+3 by omega,
      pow_add (2:ℕ) (192+4*j) 4,pow_add (3:ℕ) (140+3*j) 3]
    norm_num only [Nat.reducePow]
    nlinarith only [ih,Nat.zero_le (3^(140+3*j))]

private theorem growth_full {H : ℕ} (large : 96 ≤ H) :
    512*2^(2*H)  ≤  3^(H+2+(H-11)/2) := by
  let j := (H-96)/2
  have cases : H=96+2*j ∨ H=97+2*j := by dsimp [j]; omega
  rcases cases with even | odd
  · have be : 2*H=192+4*j := by omega
    have te : H+2+(H-11)/2=140+3*j := by omega
    rw [be,te]
    exact growth_even j
  · have be : 2*H=(192+4*j)+2 := by omega
    have te : H+2+(H-11)/2=(140+3*j)+2 := by omega
    rw [be,te,pow_add (2:ℕ) (192+4*j) 2,pow_add (3:ℕ) (140+3*j) 2]
    norm_num only [Nat.reducePow]
    have old := growth_even j
    nlinarith only [old,Nat.zero_le (3^(140+3*j))]


/-- The one possible floor-parity loss is paid by the extra factor two in
`growth_full`; precision may be anywhere from 11 to the physical height. -/
private theorem growth {H P : ℕ} (large : 96 ≤ H) (enough : 11 ≤ P)
    (short : P ≤ H) : 256*2^(H+P) ≤ 3^(H+2+(P-11)/2) := by
  let a := (H-11)/2
  let b := (P-11)/2
  have order : b ≤ a := by dsimp [a,b]; omega
  have exp : 2*(a-b) ≤ H-P+1 := by dsimp [a,b]; omega
  have ternary : 3^a ≤ 2^(H-P+1)*3^b := by
    calc
      3^a=3^(a-b)*3^b := by rw [←pow_add]; congr 1; omega
      _ ≤ 2^(2*(a-b))*3^b := Nat.mul_le_mul_right _ (cycle_power _)
      _ ≤ 2^(H-P+1)*3^b := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0<2) exp)
  have major : 3^(H+2+a) ≤ (2*2^(H-P))*3^(H+2+b) := by
    calc
      3^(H+2+a)=3^(H+2)*3^a := pow_add _ _ _
      _ ≤ 3^(H+2)*(2^(H-P+1)*3^b) := Nat.mul_le_mul_left _ ternary
      _=(2*2^(H-P))*3^(H+2+b) := by rw [pow_succ (2:ℕ) (H-P),pow_add (3:ℕ) (H+2) b]; ring
  have minor : (2*2^(H-P))*(256*2^(H+P))=512*2^(2*H) := by
    calc
      (2*2^(H-P))*(256*2^(H+P))=512*(2^(H-P)*2^(H+P)) := by ring
      _=512*2^(2*H) := by rw [←pow_add]; congr 2; omega
  have total : (2*2^(H-P))*(256*2^(H+P)) ≤
      (2*2^(H-P))*3^(H+2+b) := by
    rw [minor]
    exact (growth_full large).trans major
  exact Nat.le_of_mul_le_mul_left total (by positivity)

private theorem cycle_room {H P w q : ℕ} (large : 96 ≤ H) (enough : 11 ≤ P)
    (short : P ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w=1+2^P*q) :
    256*(2^(H-2)*w-1)  ≤  3^((P-11)/2)*q := by
  have three : 3  ≤  3^(H+2) := by
    have hh : 1 ≤ H+2 := by omega
    simpa using Nat.pow_le_pow_right (by decide : 0<3) hh
  have big : 3  ≤  3^(H+2)*w := three.trans (Nat.le_mul_of_pos_right _ positive)
  have qp : 0<q := by
    by_contra bad
    have : q=0 := by omega
    rw [this,Nat.mul_zero,Nat.add_zero] at phase
    omega
  have one : 1 ≤ 2^P*q := Nat.mul_pos (by positivity) qp
  have upper : 1+2^P*q  ≤  2^(P+1)*q := by
    rw [pow_succ]
    nlinarith only [one]
  have binary : 2^(P+1)*2^(H-2)  ≤  2^(H+P) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have comparison :
      2^(P+1)*(256*(2^(H-2)*w-1))  ≤  2^(P+1)*(3^((P-11)/2)*q) := by
    calc
      2^(P+1)*(256*(2^(H-2)*w-1))
         ≤  2^(P+1)*(256*(2^(H-2)*w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 256 (Nat.sub_le _ _))
      _ = (256*(2^(P+1)*2^(H-2)))*w := by ring
      _  ≤  (256*2^(H+P))*w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 256 binary)
      _  ≤  3^(H+2+(P-11)/2)*w := Nat.mul_le_mul_right w (growth large enough short)
      _ = 3^((P-11)/2)*(3^(H+2)*w) := by rw [pow_add]; ring
      _ = 3^((P-11)/2)*(1+2^P*q) := by rw [phase]
      _  ≤  3^((P-11)/2)*(2^(P+1)*q) := Nat.mul_le_mul_left _ upper
      _ = 2^(P+1)*(3^((P-11)/2)*q) := by ring
  exact Nat.le_of_mul_le_mul_left comparison (by positivity)

/-- Height H and precision P give H-2+P nonfalling ordinary steps and a
256-fold endpoint buffer, uniformly over all compatible positive cofactors. -/
theorem nonfalling_prefix {H P w q : ℕ} (large : 96 ≤ H) (enough : 11 ≤ P)
    (short : P ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w=1+2^P*q) :
    (∀ i ≤ H-2+P,2^(H-2)*w-1 ≤ shortcutStep^[i] (2^(H-2)*w-1)) ∧
    shortcutStep^[H-2+P] (2^(H-2)*w-1)=
      1+(P-11)%2+3^((P-10)/2)*q ∧
    256*(2^(H-2)*w-1) ≤ shortcutStep^[H-2+P] (2^(H-2)*w-1) := by
  let n := 2^(H-2)*w-1
  let crest := 3^(H-2)*w-1
  have cp : 0<3^(H-2)*w := by positivity
  have coeff : 3^(H+2)=81*3^(H-2) := by
    calc
      3^(H+2)=3^(4+(H-2)) := by congr 1; omega
      _=81*3^(H-2) := by rw [pow_add]; norm_num
  have forced : 81*crest+80=2^P*q := by
    dsimp only [crest]
    rw [coeff] at phase
    have sub : 3^(H-2)*w-1+1=3^(H-2)*w := by omega
    nlinarith only [phase,sub]
  have first : shortcutStep^[H-2] n=crest := odd_run _ _ positive
  have head_result := forced_head enough forced
  have head_safe : ∀ i ≤ 11,n ≤ shortcutStep^[i] crest := by
    intro i hi
    have cap : 64*n ≤ crest := crest_room large
    have lower := head_result.1 i hi
    omega
  have tail := cycles (P-11) q
  have room : 256*n ≤ 3^((P-11)/2)*q := cycle_room large enough short positive phase
  have tail_safe : ∀ i ≤ P-11,n ≤ shortcutStep^[i] (1+2^(P-11)*q) := by
    intro i hi
    have lower := tail.1 i hi
    omega
  have middle : ∀ i ≤ P,n ≤ shortcutStep^[i] crest := by
    have both := append_safe head_result.2 head_safe tail_safe
    simpa only [show 11+(P-11)=P by omega] using both
  have endpoint : shortcutStep^[P] crest=1+(P-11)%2+3^((P-10)/2)*q := by
    calc
      shortcutStep^[P] crest = shortcutStep^[P-11] (shortcutStep^[11] crest) := by
        rw [←iterate_add_apply]
        congr 1
        omega
      _ = _ := by
        rw [head_result.2]
        simpa only [show P-11+1=P-10 by omega] using tail.2
  have whole := append_safe first (fun i hi => climb positive i hi) middle
  have last : shortcutStep^[H-2+P] n=1+(P-11)%2+3^((P-10)/2)*q := by
    rw [show H-2+P=P+(H-2) by omega,iterate_add_apply,first,endpoint]
  refine ⟨whole,last,?_⟩
  rw [last]
  have end_lower := tail.1 (P-11) le_rfl
  rw [tail.2,show P-11+1=P-10 by omega] at end_lower
  exact room.trans end_lower

/-- A safe incoming ordinary prefix may be appended without changing its source. -/
theorem source_prefix {H P w q n m : ℕ} (large : 96 ≤ H) (enough : 11 ≤ P)
    (short : P ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w=1+2^P*q)
    (reach : shortcutStep^[m] n=2^(H-2)*w-1)
    (safe : ∀ i ≤ m,n ≤ shortcutStep^[i] n) :
    (∀ i ≤ m+(H-2+P),n ≤ shortcutStep^[i] n) ∧
    shortcutStep^[m+(H-2+P)] n=1+(P-11)%2+3^((P-10)/2)*q := by
  have block := nonfalling_prefix large enough short positive phase
  have bound := safe m le_rfl
  rw [reach] at bound
  refine ⟨append_safe reach safe (fun i hi => bound.trans (block.1 i hi)),?_⟩
  rw [Nat.add_comm m,iterate_add_apply,reach]
  exact block.2.1

private theorem phase_coordinate {H P w : ℕ} (large : 0<P)
    (phase : 3^(H+2)*w ≡ 1 [MOD 2^P]) :
    ∃ q,3^(H+2)*w=1+2^P*q := by
  have modulus : 1<2^P := Nat.one_lt_pow large.ne' (by decide)
  change (3^(H+2)*w)%(2^P)=1%(2^P) at phase
  rw [Nat.mod_eq_of_lt modulus] at phase
  refine ⟨(3^(H+2)*w)/(2^P),?_⟩
  calc
    3^(H+2)*w=(3^(H+2)*w)%(2^P)+2^P*((3^(H+2)*w)/(2^P)) :=
      (Nat.mod_add_div _ _).symm
    _=_ := by rw [phase]

/-- For every fixed height and odd cofactor stride, arbitrarily large common
parameters make every source with a safe prefix to the same receiver survive
its complete binary horizon.  No rank or table membership is assumed. -/
theorem cofinal_sources {H P w s : ℕ} (large : 96 ≤ H) (enough : 11 ≤ P)
    (short : P ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w ≡ 1 [MOD 2^P]) (odd : Odd s) :
    ∀ N,∃ v,N ≤ v ∧ ∀ n m : ℕ,
      shortcutStep^[m] n=2^(H-2)*(w+2^P*s*v)-1 →
      (∀ i ≤ m,n ≤ shortcutStep^[i] n) → Survives n := by
  obtain ⟨q,hq⟩ := phase_coordinate (by omega : 0<P) phase
  let x := 1+(P-11)%2+3^((P-10)/2)*q
  let stride := 3^((P-10)/2)*3^(H+2)*s
  have oe : Odd (3^((P-10)/2) : ℕ) := (show Odd (3:ℕ) by decide).pow
  have oh : Odd (3^(H+2) : ℕ) := (show Odd (3:ℕ) by decide).pow
  have sd : Odd stride := (oe.mul oh).mul odd
  have sp : 0<stride := by obtain ⟨t,ht⟩ := sd; omega
  obtain ⟨p,z,pp,period⟩ := period_of_odd sd
  have many : ∀ N,∃ v,N ≤ v ∧ Survives (x+stride*v) := by
    apply infinitely_many (a:=x) (b:=stride) (m:=0) (u:=x) (v:=stride)
      (start:=0) sp pp period
    · intro v; rfl
    · intro v _ i hi
      have step : i=0 := by omega
      subst i; rfl
  intro N
  obtain ⟨v,larger,live⟩ := many N
  refine ⟨v,larger,?_⟩
  intro n m reach safe
  have shifted : 3^(H+2)*(w+2^P*s*v)=1+2^P*(q+3^(H+2)*s*v) := by
    rw [Nat.mul_add,hq]
    ring
  have wp : 0<w+2^P*s*v := Nat.add_pos_left positive _
  have block := source_prefix large enough short wp shifted reach safe
  have endpoint : 1+(P-11)%2+3^((P-10)/2)*(q+3^(H+2)*s*v)=x+stride*v := by
    dsimp only [x,stride]
    ring
  exact survives_predecessor (block.2.trans endpoint) block.1 live

/-- Literal original row 8677, with its table occurrence kept explicit.  One
common unbounded parameter gives both full-horizon source survival and Needed
support.  This does not assert the occurrence in any particular encoded table. -/
theorem cofinal_row8677 {useAt : ℕ→ℕ→Prop}
    (record : ∀ t,useAt (561151+497664*t) (1330138+1179648*t))
    {H P w s a A : ℕ} (large : 96 ≤ H) (enough : 11 ≤ P)
    (short : P ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w ≡ 1 [MOD 2^P]) (odd : Odd s)
    (base : 2^H*w=243*(9237+8192*a)+17)
    (stride : 2^(H+P)*s=243*8192*A) :
    ∀ N,∃ v,N ≤ v ∧
      Survives (561151+497664*(a+A*v)) ∧
      TriplingOneFamilySourceExcision.Needed useAt (fun n => ¬Survives n)
        (1330138+1179648*(a+A*v)) := by
  intro N
  obtain ⟨v,hv,all⟩ := cofinal_sources large enough short positive phase odd N
  have binary : 2^H=4*2^(H-2) := by
    calc
      2^H=2^(2+(H-2)) := by congr 1; omega
      _=4*2^(H-2) := by rw [pow_add]; norm_num
  have coord : 2^H*(w+2^P*s*v)=243*(9237+8192*(a+A*v))+17 := by
    calc
      2^H*(w+2^P*s*v)=2^H*w+(2^(H+P)*s)*v := by
        rw [pow_add (2:ℕ) H P]; ring
      _=_ := by rw [base,stride]; ring
  have receiver : 561151+497664*(a+A*v)=2^(H-2)*(w+2^P*s*v)-1 := by
    nth_rw 1 [binary] at coord
    have raw : 2^(H-2)*(w+2^P*s*v)=561152+497664*(a+A*v) := by
      nlinarith only [coord]
    rw [raw]
    omega
  have live : Survives (561151+497664*(a+A*v)) :=
    all _ 0 receiver (fun i hi => by
      have : i=0 := by omega
      subst i
      rfl)
  exact ⟨v,hv,live,_,(by omega),record _,fun fail => fail live⟩


/-- The widened first-halving consumer H=96, P=78 has infinitely many
full-horizon source witnesses on every compatible odd cofactor stride. -/
theorem cofinal_height96_precision78 {w s : ℕ} (positive : 0<w)
    (phase : 3^98*w ≡ 1 [MOD 2^78]) (odd : Odd s) :
    ∀ N,∃ v,N ≤ v ∧ ∀ n m : ℕ,
      shortcutStep^[m] n=2^94*(w+2^78*s*v)-1 →
      (∀ i ≤ m,n ≤ shortcutStep^[i] n) → Survives n :=
  cofinal_sources (H:=96) (P:=78) (by decide) (by decide) (by decide)
    positive phase odd

#print axioms nonfalling_prefix
#print axioms cofinal_sources
#print axioms cofinal_row8677
#print axioms cofinal_height96_precision78
end CollatzConjecture.TriplingPositivePoleSourcePrecision
