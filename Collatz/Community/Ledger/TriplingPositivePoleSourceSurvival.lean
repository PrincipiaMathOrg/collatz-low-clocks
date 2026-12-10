import Collatz.Community.Ledger.TriplingOriginal214Receiver83Source

/-! Uniform positive-pole source survival.  These are ordinary orbit statements;
the physical two-arm comparison and original table incidences are separate. -/
namespace CollatzConjecture.TriplingPositivePoleSourceSurvival
open Function TriplingBinarySurvivalRays TriplingSurvivingSourceTransfer
open private odd_run worst_halving from Collatz.Community.Ledger.TriplingBinarySurvivalRays
open private trace trace_sound period_of_odd from
  Collatz.Community.Ledger.TriplingOriginal214Receiver83Source

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem odd_one (x : ℕ) : shortcutStep (1+2*x)=2+3*x := by
  have parity : ¬ Even (1+2*x) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right parity]
  omega

private theorem even_two (x : ℕ) : shortcutStep (2*x)=x := by
  have parity : Even (2*x) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left parity]
  omega

private theorem pair (x : ℕ) : shortcutStep^[2] (1+4*x)=1+3*x := by
  change shortcutStep (shortcutStep (1+4*x))=1+3*x
  rw [show 1+4*x=1+2*(2*x) by ring,odd_one]
  rw [show 2+3*(2*x)=2*(1+3*x) by ring,even_two]

private theorem cycle_power (j : ℕ) : 3^j  ≤  2^(2*j) := by
  calc
    3^j  ≤  4^j := Nat.pow_le_pow_left (by decide) j
    _ = 2^(2*j) := by rw [pow_mul]; norm_num

/-- A complete number of positive 1--2 cycles, with a bound at every clock. -/
theorem cycles_even (j q : ℕ) :
    (∀ i  ≤  2*j, 3^j*q  ≤  shortcutStep^[i] (1+2^(2*j)*q)) ∧
    shortcutStep^[2*j] (1+2^(2*j)*q)=1+3^j*q := by
  induction j generalizing q with
  | zero =>
    constructor
    · intro i hi
      have : i=0 := by omega
      subst i
      simp
    · simp
  | succ j ih =>
    have shape : 1+2^(2*(j+1))*q=1+4*(2^(2*j)*q) := by
      rw [show 2*(j+1)=2*j+2 by omega,pow_add]
      norm_num
      ring
    have first : shortcutStep (1+2^(2*(j+1))*q)=2+6*(2^(2*j)*q) := by
      rw [shape,show 1+4*(2^(2*j)*q)=1+2*(2*(2^(2*j)*q)) by ring,odd_one]
      ring
    have second : shortcutStep^[2] (1+2^(2*(j+1))*q)=1+2^(2*j)*(3*q) := by
      rw [shape,pair]
      ring
    have low := Nat.mul_le_mul_right q (cycle_power j)
    obtain ⟨bounds,last⟩ := ih (3*q)
    constructor
    · intro i hi
      rcases i with _|i
      · simp only [iterate_zero, id_eq]
        rw [shape,pow_succ]
        nlinarith only [low,Nat.zero_le (2^(2*j)*q)]
      · rcases i with _|i
        · change 3^(j+1)*q  ≤  shortcutStep (1+2^(2*(j+1))*q)
          rw [first,pow_succ]
          nlinarith only [low,Nat.zero_le (2^(2*j)*q)]
        · have range : i  ≤  2*j := by omega
          rw [show i+1+1=i+2 by omega,iterate_add_apply,second]
          have lower := bounds i range
          simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm 3 q] using lower
    · rw [show 2*(j+1)=2*j+2 by omega] at second ⊢
      rw [iterate_add_apply,second,last,pow_succ]
      ring

/-- The complete forced alternating tail, including a possible last odd step. -/
theorem cycles (a q : ℕ) :
    (∀ i  ≤  a, 3^(a/2)*q  ≤  shortcutStep^[i] (1+2^a*q)) ∧
    shortcutStep^[a] (1+2^a*q)=1+a%2+3^((a+1)/2)*q := by
  rcases Nat.mod_two_eq_zero_or_one a with even | odd
  · have form : a=2*(a/2) := by omega
    have next : (a+1)/2=a/2 := by omega
    have ans := cycles_even (a/2) q
    rw [←form] at ans
    simpa only [even,next,Nat.add_zero] using ans
  · let j := a/2
    have form : a=2*j+1 := by dsimp [j]; omega
    have next : (a+1)/2=j+1 := by dsimp [j]; omega
    have head : 1+2^a*q=1+2^(2*j)*(2*q) := by rw [form,pow_succ]; ring
    obtain ⟨bounds,last⟩ := cycles_even j (2*q)
    have finish : shortcutStep^[a] (1+2^a*q)=2+3^(j+1)*q := by
      rw [head,form,show 2*j+1=1+2*j by omega,iterate_add_apply,last]
      change shortcutStep (1+3^j*(2*q))=2+3^(j+1)*q
      rw [show 1+3^j*(2*q)=1+2*(3^j*q) by ring,odd_one,pow_succ]
      ring
    constructor
    · intro i hi
      by_cases early : i ≤ 2*j
      · rw [head]
        have b := bounds i early
        change 3^j*q  ≤  _
        nlinarith only [b,Nat.zero_le (3^j*q)]
      · have : i=a := by omega
        subst i
        rw [finish]
        change 3^j*q  ≤  _
        rw [pow_succ]
        nlinarith only [Nat.zero_le (3^j*q)]
    · simpa only [odd,next] using finish

/-- The eleven letters HHHHOOHOHHO reach the positive cycle. -/
theorem head (t : ℕ) :
    (∀ i  ≤  11, 5+54*t  ≤  shortcutStep^[i] (176+2048*t)) ∧
    shortcutStep^[11] (176+2048*t)=8+81*t :=
  trace_sound (lo:=5) (gain:=54) (h:=11) (x:=176) (s:=2048)
    (y:=8) (t:=81) (by decide +kernel) t

private theorem growth_even (j : ℕ) : 256*2^(192+4*j)  ≤  3^(140+3*j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 192+4*(j+1)=(192+4*j)+4 by omega,
      show 140+3*(j+1)=(140+3*j)+3 by omega,
      pow_add (2:ℕ) (192+4*j) 4,pow_add (3:ℕ) (140+3*j) 3]
    norm_num only [Nat.reducePow]
    nlinarith only [ih,Nat.zero_le (3^(140+3*j))]

private theorem growth {H : ℕ} (large : 96 ≤ H) :
    256*2^(2*H)  ≤  3^(H+2+(H-11)/2) := by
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

private theorem crest_room {H w : ℕ} (large : 96 ≤ H) :
    64*(2^(H-2)*w-1)  ≤  3^(H-2)*w-1 := by
  have pp : 65*2^(H-2)  ≤  3^(H-2) := by
    have exp : H-2=94+(H-96) := by omega
    rw [exp,pow_add,pow_add]
    calc
      65*(2^94*2^(H-96))=(65*2^94)*2^(H-96) := by ring
      _  ≤  3^94*3^(H-96) := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have scaled : 65*(2^(H-2)*w)  ≤  3^(H-2)*w := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right w pp
  omega

private theorem cycle_room {H w q : ℕ} (large : 96 ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w=1+2^H*q) :
    256*(2^(H-2)*w-1)  ≤  3^((H-11)/2)*q := by
  have three : 3  ≤  3^(H+2) := by
    have hh : 1 ≤ H+2 := by omega
    simpa using Nat.pow_le_pow_right (by decide : 0<3) hh
  have big : 3  ≤  3^(H+2)*w := three.trans (Nat.le_mul_of_pos_right _ positive)
  have qp : 0<q := by
    by_contra bad
    have : q=0 := by omega
    rw [this,Nat.mul_zero,Nat.add_zero] at phase
    omega
  have one : 1 ≤ 2^H*q := Nat.mul_pos (by positivity) qp
  have upper : 1+2^H*q  ≤  2^(H+1)*q := by
    rw [pow_succ]
    nlinarith only [one]
  have binary : 2^(H+1)*2^(H-2)  ≤  2^(2*H) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have comparison :
      2^(H+1)*(256*(2^(H-2)*w-1))  ≤  2^(H+1)*(3^((H-11)/2)*q) := by
    calc
      2^(H+1)*(256*(2^(H-2)*w-1))
         ≤  2^(H+1)*(256*(2^(H-2)*w)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 256 (Nat.sub_le _ _))
      _ = (256*(2^(H+1)*2^(H-2)))*w := by ring
      _  ≤  (256*2^(2*H))*w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 256 binary)
      _  ≤  3^(H+2+(H-11)/2)*w := Nat.mul_le_mul_right w (growth large)
      _ = 3^((H-11)/2)*(3^(H+2)*w) := by rw [pow_add]; ring
      _ = 3^((H-11)/2)*(1+2^H*q) := by rw [phase]
      _  ≤  3^((H-11)/2)*(2^(H+1)*q) := Nat.mul_le_mul_left _ upper
      _ = 2^(H+1)*(3^((H-11)/2)*q) := by ring
  exact Nat.le_of_mul_le_mul_left comparison (by positivity)

private theorem forced_head {H z q : ℕ} (large : 11 ≤ H)
    (phase : 81*z+80=2^H*q) :
    (∀ i  ≤  11, z  ≤  64*shortcutStep^[i] z) ∧
    shortcutStep^[11] z=1+2^(H-11)*q := by
  have pp : 2^H=2048*2^(H-11) := by
    rw [show H=11+(H-11) by omega,pow_add]
    norm_num
  have relation : 81*z+80=2048*(2^(H-11)*q) := by rw [pp] at phase; nlinarith only [phase]
  have residue : z%2048=176 := by omega
  have form : z=176+2048*(z/2048) := by omega
  have ans := head (z/2048)
  rw [←form] at ans
  constructor
  · intro i hi
    have lower := ans.1 i hi
    omega
  · rw [ans.2]
    omega


private theorem climb {h w : ℕ} (positive : 0<w) (i : ℕ) (hi : i ≤ h) :
    2^h*w-1  ≤  shortcutStep^[i] (2^h*w-1) := by
  have fac : 2^h*w=2^i*(2^(h-i)*w) := by
    rw [←Nat.mul_assoc,←pow_add,show i+(h-i)=h by omega]
  rw [fac,odd_run _ _ (by positivity)]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)) 1

private theorem append_safe {lo n z m l : ℕ}
    (reach : shortcutStep^[m] n=z)
    (early : ∀ i ≤ m,lo ≤ shortcutStep^[i] n)
    (late : ∀ i ≤ l,lo ≤ shortcutStep^[i] z) :
    ∀ i ≤ m+l,lo ≤ shortcutStep^[i] n := by
  intro i hi
  by_cases first : i ≤ m
  · exact early i first
  · rw [show i=(i-m)+m by omega,iterate_add_apply,reach]
    exact late (i-m) (by omega)

/-- All first `2*H-2` ordinary steps are nonfalling.  The endpoint has an
odd ternary stride, and the factor 256 is available for a bounded tail. -/
theorem nonfalling_prefix {H w q : ℕ} (large : 96 ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w=1+2^H*q) :
    (∀ i ≤ 2*H-2,2^(H-2)*w-1 ≤ shortcutStep^[i] (2^(H-2)*w-1)) ∧
    shortcutStep^[2*H-2] (2^(H-2)*w-1)=
      1+(H-11)%2+3^((H-10)/2)*q ∧
    256*(2^(H-2)*w-1) ≤ shortcutStep^[2*H-2] (2^(H-2)*w-1) := by
  let n := 2^(H-2)*w-1
  let crest := 3^(H-2)*w-1
  have cp : 0<3^(H-2)*w := by positivity
  have coeff : 3^(H+2)=81*3^(H-2) := by
    calc
      3^(H+2)=3^(4+(H-2)) := by congr 1; omega
      _=81*3^(H-2) := by rw [pow_add]; norm_num
  have forced : 81*crest+80=2^H*q := by
    dsimp only [crest]
    rw [coeff] at phase
    have sub : 3^(H-2)*w-1+1=3^(H-2)*w := by omega
    nlinarith only [phase,sub]
  have first : shortcutStep^[H-2] n=crest := odd_run _ _ positive
  have head_result := forced_head (by omega : 11 ≤ H) forced
  have head_safe : ∀ i ≤ 11,n ≤ shortcutStep^[i] crest := by
    intro i hi
    have cap : 64*n ≤ crest := crest_room large
    have lower := head_result.1 i hi
    omega
  have tail := cycles (H-11) q
  have room : 256*n ≤ 3^((H-11)/2)*q := cycle_room large positive phase
  have tail_safe : ∀ i ≤ H-11,n ≤ shortcutStep^[i] (1+2^(H-11)*q) := by
    intro i hi
    have lower := tail.1 i hi
    omega
  have middle : ∀ i ≤ H,n ≤ shortcutStep^[i] crest := by
    have both := append_safe head_result.2 head_safe tail_safe
    simpa only [show 11+(H-11)=H by omega] using both
  have endpoint : shortcutStep^[H] crest=1+(H-11)%2+3^((H-10)/2)*q := by
    calc
      shortcutStep^[H] crest = shortcutStep^[H-11] (shortcutStep^[11] crest) := by
        rw [←iterate_add_apply]
        congr 1
        omega
      _ = _ := by
        rw [head_result.2]
        simpa only [show H-11+1=H-10 by omega] using tail.2
  have total : H-2+H=2*H-2 := by omega
  have whole := append_safe first (fun i hi => climb positive i hi) middle
  rw [total] at whole
  have last : shortcutStep^[2*H-2] n=1+(H-11)%2+3^((H-10)/2)*q := by
    rw [show 2*H-2=H+(H-2) by omega,iterate_add_apply,first,endpoint]
  refine ⟨whole,last,?_⟩
  rw [last]
  have end_lower := tail.1 (H-11) le_rfl
  rw [tail.2,show H-11+1=H-10 by omega] at end_lower
  exact room.trans end_lower

/-- A safe incoming ordinary prefix may be appended without changing its source. -/
theorem source_prefix {H w q n m : ℕ} (large : 96 ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w=1+2^H*q)
    (reach : shortcutStep^[m] n=2^(H-2)*w-1)
    (safe : ∀ i ≤ m,n ≤ shortcutStep^[i] n) :
    (∀ i ≤ m+(2*H-2),n ≤ shortcutStep^[i] n) ∧
    shortcutStep^[m+(2*H-2)] n=1+(H-11)%2+3^((H-10)/2)*q := by
  have block := nonfalling_prefix large positive phase
  have bound := safe m le_rfl
  rw [reach] at bound
  refine ⟨append_safe reach safe (fun i hi => bound.trans (block.1 i hi)),?_⟩
  rw [Nat.add_comm m,iterate_add_apply,reach]
  exact block.2.1

private theorem phase_coordinate {H w : ℕ} (large : 0<H)
    (phase : 3^(H+2)*w ≡ 1 [MOD 2^H]) :
    ∃ q,3^(H+2)*w=1+2^H*q := by
  have modulus : 1<2^H := Nat.one_lt_pow large.ne' (by decide)
  change (3^(H+2)*w)%(2^H)=1%(2^H) at phase
  rw [Nat.mod_eq_of_lt modulus] at phase
  refine ⟨(3^(H+2)*w)/(2^H),?_⟩
  calc
    3^(H+2)*w=(3^(H+2)*w)%(2^H)+2^H*((3^(H+2)*w)/(2^H)) :=
      (Nat.mod_add_div _ _).symm
    _=_ := by rw [phase]

/-- The least cofactor below `243*2^H` already survives; no long
Euler lift is required for this bounded-cofactor specialization. -/
theorem survives_small_cofactor {H w : ℕ} (large : 96 ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w ≡ 1 [MOD 2^H]) (small : w<243*2^H) :
    Survives (2^(H-2)*w-1) := by
  obtain ⟨q,hq⟩ := phase_coordinate (by omega : 0<H) phase
  have block := nonfalling_prefix large positive hq
  let n := 2^(H-2)*w-1
  have bits : n<2^(2*H+6) := by
    have strict : 2^(H-2)*w<2^(H-2)*(243*2^H) :=
      Nat.mul_lt_mul_of_pos_left small (by positivity)
    have bound : 2^(H-2)*(243*2^H) ≤ 2^(2*H+6) := by
      calc
        2^(H-2)*(243*2^H) ≤ 2^(H-2)*(256*2^H) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
        _=2^(2*H+6) := by
          rw [show 256=(2:ℕ)^8 by decide,←pow_add,←pow_add]
          congr 1
          omega
    exact (Nat.sub_le _ _).trans_lt (strict.trans_le bound)
  have horizon : n.size ≤ 2*H+6 := Nat.size_le.mpr bits
  change Survives n
  intro i hi
  by_cases early : i ≤ 2*H-2
  · exact block.1 i early
  · let j := i-(2*H-2)
    have js : j ≤ 8 := by dsimp [j]; omega
    have index : i=j+(2*H-2) := by dsimp [j]; omega
    rw [index,iterate_add_apply]
    have scale : 2^j ≤ 256 := by
      calc
        2^j ≤ 2^8 := Nat.pow_le_pow_right (by decide : 0<2) js
        _=256 := by decide
    have buy : 2^j*n ≤ 256*n := Nat.mul_le_mul_right _ scale
    have total := buy.trans (block.2.2.trans (worst_halving j _))
    exact Nat.le_of_mul_le_mul_left total (by positivity)

/-- For every fixed height and odd cofactor stride, arbitrarily large common
parameters make every source with a safe prefix to the same receiver survive
its complete binary horizon.  No rank or table membership is assumed. -/
theorem cofinal_sources {H w s : ℕ} (large : 96 ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w ≡ 1 [MOD 2^H]) (odd : Odd s) :
    ∀ N,∃ v,N ≤ v ∧ ∀ n m : ℕ,
      shortcutStep^[m] n=2^(H-2)*(w+2^H*s*v)-1 →
      (∀ i ≤ m,n ≤ shortcutStep^[i] n) → Survives n := by
  obtain ⟨q,hq⟩ := phase_coordinate (by omega : 0<H) phase
  let x := 1+(H-11)%2+3^((H-10)/2)*q
  let stride := 3^((H-10)/2)*3^(H+2)*s
  have oe : Odd (3^((H-10)/2) : ℕ) := (show Odd (3:ℕ) by decide).pow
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
  have shifted : 3^(H+2)*(w+2^H*s*v)=1+2^H*(q+3^(H+2)*s*v) := by
    rw [Nat.mul_add,hq]
    ring
  have wp : 0<w+2^H*s*v := Nat.add_pos_left positive _
  have block := source_prefix large wp shifted reach safe
  have endpoint : 1+(H-11)%2+3^((H-10)/2)*(q+3^(H+2)*s*v)=x+stride*v := by
    dsimp only [x,stride]
    ring
  exact survives_predecessor (block.2.trans endpoint) block.1 live

/-- Literal original row 8677, with its table occurrence kept explicit.  One
common unbounded parameter gives both full-horizon source survival and Needed
support.  This does not assert the occurrence in any particular encoded table. -/
theorem cofinal_row8677 {useAt : ℕ→ℕ→Prop}
    (record : ∀ t,useAt (561151+497664*t) (1330138+1179648*t))
    {H w s a A : ℕ} (large : 96 ≤ H) (positive : 0<w)
    (phase : 3^(H+2)*w ≡ 1 [MOD 2^H]) (odd : Odd s)
    (base : 2^H*w=243*(9237+8192*a)+17)
    (stride : 2^(2*H)*s=243*8192*A) :
    ∀ N,∃ v,N ≤ v ∧
      Survives (561151+497664*(a+A*v)) ∧
      TriplingOneFamilySourceExcision.Needed useAt (fun n => ¬Survives n)
        (1330138+1179648*(a+A*v)) := by
  intro N
  obtain ⟨v,hv,all⟩ := cofinal_sources large positive phase odd N
  have binary : 2^H=4*2^(H-2) := by
    calc
      2^H=2^(2+(H-2)) := by congr 1; omega
      _=4*2^(H-2) := by rw [pow_add]; norm_num
  have coord : 2^H*(w+2^H*s*v)=243*(9237+8192*(a+A*v))+17 := by
    calc
      2^H*(w+2^H*s*v)=2^H*w+(2^(2*H)*s)*v := by
        rw [show 2*H=H+H by omega,pow_add]; ring
      _=_ := by rw [base,stride]; ring
  have receiver : 561151+497664*(a+A*v)=2^(H-2)*(w+2^H*s*v)-1 := by
    nth_rw 1 [binary] at coord
    have raw : 2^(H-2)*(w+2^H*s*v)=561152+497664*(a+A*v) := by
      nlinarith only [coord]
    rw [raw]
    omega
  have live : Survives (561151+497664*(a+A*v)) :=
    all _ 0 receiver (fun i hi => by
      have : i=0 := by omega
      subst i
      rfl)
  exact ⟨v,hv,live,_,(by omega),record _,fun fail => fail live⟩

#print axioms nonfalling_prefix
#print axioms source_prefix
#print axioms survives_small_cofactor
#print axioms cofinal_sources
#print axioms cofinal_row8677
end CollatzConjecture.TriplingPositivePoleSourceSurvival
