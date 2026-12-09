import Collatz.Community.Ledger.Paper206Prefix
import Collatz.Community.Ledger.TwoRiseCertificateCore
import Collatz.Community.Ledger.TwoRiseSmallData
import Collatz.Community.Ledger.TwoRiseExtendedDataSeed
import Collatz.Community.Ledger.RowFreeCycleResources

/-!
# Kernel-proved two-rise inputs and their actual-cycle consequences

This file applies a generic modular soundness theorem to six universal
rows from the206/247 tables. It replaces the original125-row premise
of the conditional170 theorem by exactly119 undischarged entries.
Independently of those119 entries, the six proved rows and the explicit
Growth/verified-range premises imply at least101 heavy exponents.

Credits: Paper206Prefix and the original Hercher/window/logarithmic-form
arguments retain their authors' credit. TwoRiseSmallData supplies76/85;
the separate data owner supplies166/220/354 (findings n-170e9c2a49).
RowFreeCycleResources is imported from its separate helper owner.
This file contributes generic literal-certificate soundness, the103/109
kernel certificate, the reduced row interface, and the finite-profile
integration. Neither Growth nor all rows nor the all-m obligation is proved.
-/


/-! Sound reuse of the independently authored literal inverse arrays.
Their author retains all finite-data proof credit. This adapter shows that
the array cells imply the original generic certificate and actual-row API.
-/
namespace CollatzConjecture.TwoRiseCertificate
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem inverse_valid {k : ℕ} (hk : 1≤k) : (3*inverse k)%2^k=1 := by
  let n := k+(if k%2=0 then 1 else 0)
  have hn : n%2=1 := by dsimp [n];split_ifs <;> omega
  obtain ⟨j,hj⟩ : ∃ j, n=2*j+1 := ⟨n/2,by omega⟩
  have hm : 2^n%3=2 := by
    rw [hj,pow_add,pow_mul]
    norm_num [Nat.mul_mod,Nat.pow_mod]
  have heq : 3*inverse k=2^n+1 := by
    change 3*((2^n+1)/3)=2^n+1
    omega
  have hp : 1<(2:ℕ)^k := by
    have hh : (2:ℕ)≤2^k := by simpa using pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hk
    omega
  rw [heq]
  dsimp [n]
  split_ifs
  · rw [pow_succ]
    simp [Nat.add_mod,Nat.mod_eq_of_lt hp]
  · simp [Nat.mod_eq_of_lt hp]

theorem cell_to_case {N B a e v : ℕ} (ha : 1≤a) (he : 1≤e) (haB : a≤B)
    (hc : TwoRiseSmallData.cell N B a e v) : checkCase N B a e=true := by
  let M := 2^(bits B a e)
  let c := M+1-2^e
  have hbits : bits B a e=e+(B+1-a) := by unfold bits;congr 1;omega
  have hv : (3^a*v)%M=1 := by simpa [M,hbits] using hc.1
  have hbound : 2^(N-a)<(v*c)%M := by simpa [M,c,hbits] using hc.2
  have hp : 1<M := by
    have hb : 1≤bits B a e := by unfold bits;omega
    have hh : (2:ℕ)≤2^bits B a e := by simpa using pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hb
    dsimp [M];omega
  have hvmod : Nat.ModEq M (3^a*v) 1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hp] using hv
  have hr := residue_spec ha he (inverse_valid (show 1≤bits B a e by unfold bits;omega))
  have hfast : Nat.ModEq M (3^a*((v*c)%M)) c := by
    have h₁ : Nat.ModEq M ((v*c)%M) (v*c) := by simp [Nat.ModEq]
    have h₂ := hvmod.mul_right c
    have h₂' : Nat.ModEq M (3^a*(v*c)) c := by simpa only [mul_assoc,one_mul] using h₂
    exact (h₁.mul_left (3^a)).trans h₂'
  have hcop : M.gcd (3^a)=1 := (by decide : Nat.Coprime 2 3).pow (bits B a e) a
  have heq := Nat.ModEq.cancel_left_of_coprime hcop (hr.trans hfast.symm)
  have hrl : residue B a e<M := by unfold residue;exact Nat.mod_lt _ (by positivity)
  have hq : residue B a e=(v*c)%M := by
    change residue B a e%M=((v*c)%M)%M at heq
    simpa only [Nat.mod_eq_of_lt hrl,Nat.mod_mod] using heq
  simp only [checkCase,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨inverse_valid (show 1≤bits B a e by unfold bits;omega),by simpa only [hq] using hbound⟩

theorem certificate_to_checkRow {N B : ℕ} (hNB : N≤B) (v : Array ℕ)
    (hc : TwoRiseSmallData.certificate N B v) : checkRow N B=true := by
  unfold checkRow checkBand
  rw [List.all_eq_true]
  intro a ha
  have ha' : 1≤a ∧ a≤N := by have hh := List.mem_range'_1.mp ha;omega
  rw [List.all_eq_true]
  intro e he
  have he' : 1≤e ∧ e≤2*N := by have hh := List.mem_range'_1.mp he;omega
  have hcell := hc ⟨a-1,by omega⟩ ⟨e-1,by omega⟩
  have hcell' : TwoRiseSmallData.cell N B a e (v[a-1]?.getD 0) := by simpa only [Nat.sub_add_cancel ha'.1,Nat.sub_add_cancel he'.1] using hcell
  exact cell_to_case ha'.1 he'.1 (by omega) hcell'

#print axioms certificate_to_checkRow
end CollatzConjecture.TwoRiseCertificate


/-! Kernel computations for universal two-rise rows already reported in
the 206/247 input grid. Numerical discovery belongs to those sources;
the new contribution is sound kernel verification on all actual starts.
No native_decide, external calculation axiom or convergence premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 25000
namespace CollatzConjecture.TwoRiseCertificate
theorem row76 : checkRow 76 84=true :=
  certificate_to_checkRow (by decide) TwoRiseSmallData.inverses76 TwoRiseSmallData.certificate76
#print axioms row76
theorem row85 : checkRow 85 91=true :=
  certificate_to_checkRow (by decide) TwoRiseSmallData.inverses85 TwoRiseSmallData.certificate85
#print axioms row85
theorem row103 : checkRow 103 109=true := by decide +kernel
#print axioms row103

/-- Finite certificates166/220/354 are the separate data owner's contribution,
reproduced exactly from findings n-170e9c2a49; this applies generic soundness. -/
theorem row166 : checkRow 166 174=true :=
  certificate_to_checkRow (by decide) TwoRiseData166.inverses TwoRiseData166.checked
theorem row220 : checkRow 220 226=true :=
  certificate_to_checkRow (by decide) TwoRiseData220.inverses TwoRiseData220.checked
theorem row354 : checkRow 354 362=true :=
  certificate_to_checkRow (by decide) TwoRiseData354.inverses TwoRiseData354.checked
end CollatzConjecture.TwoRiseCertificate


/-!
# Removing kernel-proved two-rise rows from the 206/247 input

Paper206Prefix and its numerical chains retain their original author's
credit. The independent literal data for rows76/85 are imported through
TwoRiseSmallData, with their author's credit. This module replaces the
full RiseRows premise by exactly the remaining unproved entries.
It does not claim that the entire table, Growth, or unrestricted cycle
obligation has been proved.
-/
namespace CollatzConjecture.Paper206DischargedRows
open Finset HeavyCyclic ActualTrueTrough TwoRiseCertificate

def proved : List Paper206Prefix.Row := [(2,76,84),(2,85,91),(2,103,109),(2,166,174),(2,220,226),(2,354,362)]

def RemainingRows (w : List ℕ) [NeZero (heavy w).card] : Prop :=
  ∀ R ∈ Paper206Prefix.grid206, R ∉ proved →
    ∀ (s : Fin (heavy w).card) (j : ℕ), height w s j ≤ R.2.1 →
      (∑ i ∈ range R.1, rise w s (j+i)) ≤ R.2.2

theorem proved_rows (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    ∀ R ∈ proved, ∀ (s : Fin (heavy w).card) (j : ℕ), height w s j ≤ R.2.1 →
      (∑ i ∈ range R.1, rise w s (j+i)) ≤ R.2.2 := by
  intro R hR s j hh
  simp only [proved,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [sum_range_succ] using of_height (by decide : 0<76) row76 w ha hd hi s j hh
  · simpa [sum_range_succ] using of_height (by decide : 0<85) row85 w ha hd hi s j hh
  · simpa [sum_range_succ] using of_height (by decide : 0<103) row103 w ha hd hi s j hh

  · simpa [sum_range_succ] using of_height (by decide : 0<166) row166 w ha hd hi s j hh
  · simpa [sum_range_succ] using of_height (by decide : 0<220) row220 w ha hd hi s j hh
  · simpa [sum_range_succ] using of_height (by decide : 0<354) row354 w ha hd hi s j hh

theorem riseRows_of_remaining (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (remaining : RemainingRows w) : Paper206Prefix.RiseRows w := by
  intro R hR s j hh
  by_cases hp : R∈proved
  · exact proved_rows w ha hd hi R hp s j hh
  · exact remaining R hR hp s j hh

/-- The same conditional 170-minimum result now assumes only undischarged
rows. The proved small rows require no outside table or convergence input. -/
theorem at_least_170
    (verified : ∀ n : ℕ, 0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (growth : Paper206Prefix.Growth w) (remaining : RemainingRows w) :
    170 ≤ w.countP (fun a => decide (2≤a)) :=
  Paper206Prefix.at_least_170 verified w ha hd hi hne growth
    (riseRows_of_remaining w ha hd hi remaining)

theorem remaining_row_count :
    (Paper206Prefix.grid206.filter fun r => decide (r∉proved)).length=119 := by decide +kernel

#print axioms proved_rows
#print axioms at_least_170
end CollatzConjecture.Paper206DischargedRows


/-! Low prefixes using ONLY the kernel-proved universal two-rise rows.
The logarithmic window argument follows Paper206Prefix (credited there).
No undischarged 206/247 row enters this module.
-/
namespace CollatzConjecture.TwoRiseLowPrefix
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
open Finset HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic ActualTrueTrough

private theorem log_run {a e x y : ℕ} (r : Run a e x y) (floor : 2^71≤x) :
    Real.logb 2 ((y:ℝ)+1)+1 ≤ Real.logb 2 ((x:ℝ)+1)+
      ((24727:ℝ)/15601-1)*a+1/7000000000 := by
  have hr := rat_growth r
  have hrR : 2*((y:ℝ)+1)≤((3:ℝ)/2)^a*((x:ℝ)+1)+1 := by
    have hc := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hc
    exact hc
  have hpow : (1:ℝ)≤((3:ℝ)/2)^a := one_le_pow₀ (by norm_num)
  have hx : (2:ℝ)^71≤(x:ℝ)+1 := by
    have hx' : (2:ℝ)^71≤x := by exact_mod_cast floor
    linarith
  have hbig : (2:ℝ)^71≤(3/2:ℝ)^a*((x:ℝ)+1) :=
    hx.trans (le_mul_of_one_le_left (by positivity) hpow)
  have herr : (1:ℝ)≤(3/2:ℝ)^a*((x:ℝ)+1)*(1/2^71) := by
    norm_num at hbig ⊢
    linarith
  have hlog := Real.log_le_log (show (0:ℝ)<2*((y:ℝ)+1) by positivity)
    (hrR.trans (show (3/2:ℝ)^a*((x:ℝ)+1)+1≤
      (3/2:ℝ)^a*((x:ℝ)+1)*(1+1/2^71) by linarith))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at hlog
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/2^71 by positivity)
  have h2 := log_two_coarse.le
  have hd : delta≤(24727:ℝ)/15601 := delta_bounds.2.trans (by norm_num [deltaHi])
  unfold delta at hd
  have h2p : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have h3 := (div_le_iff₀ h2p).mp hd
  unfold Real.logb
  field_simp [ne_of_gt h2p]
  nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg a)]

theorem window_rows (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) : Paper206Prefix.Rows w s Paper206DischargedRows.proved := by
  have step (j : ℕ) : height w s (j+1)+1≤height w s j+
      ((24727:ℝ)/15601-1)*rise w s j+1/7000000000 := by
    have hf : 2^71≤endpoint w (phase w s j) := by
      by_contra! hx
      exact endpoint_not_reachesOne w ha hd hi hne _ (verified _ (BinaryAlphabet.phaseHeight_pos w hd _) hx)
    have h := log_run (actual_run w ha hd hi (phase w s j)) hf
    simpa [height,actualClock,rise,at_succ] using h
  intro R hR j hN
  have hr : R.1=2 := by
    simp only [Paper206DischargedRows.proved,List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hb := Paper206DischargedRows.proved_rows w ha hd hi R hR s j hN
  have hb' : (rise w s j:ℝ)+rise w s (j+1)≤(R.2.2:ℝ) := by
    have hbN : rise w s j+rise w s (j+1)≤R.2.2 := by simpa [hr,sum_range_succ] using hb
    exact_mod_cast hbN
  have hs₁ := step j
  have hs₂ := step (j+1)
  rw [hr]
  norm_num [Paper206Prefix.den,Paper206Prefix.num,Paper206Prefix.scale,Nat.add_assoc] at hs₁ hs₂ ⊢
  linarith

-- Numeric prefix certificates are generated below from integer ceiling
-- recurrences and checked using the existing Paper206Prefix.Valid/replay API.


private def caps345 : Array ℕ := #[345000000000, 546812063330, 554756425872, 879268132975, 1393607020324, 2208814870301, 3500888744179, 5548777384611, 8794604088795, 13939117704227, 22092978877792, 35016543087698, 55499907757805, 87965272682985, 139421658716248, 220978101088178, 350242004077135, 555120443228981, 879845086835653, 1394521470558631, 2210264239632285, 3503185940220981, 5552418354198077, 8800374889061974, 13948264206258281, 22107475740538973, 35039520071553567, 55536325415633938, 88022993305068931, 139513143737865487, 221123101416973265, 350471824161111335, 555484699444381770, 880422419278330109, 1395436520831694674, 2211714560002904571, 3505484643624884388, 5556061712897411465, 8806149475983225005, 13957416709995333934, 22121982115765311339]
private def picks345 : Array Paper206Prefix.Row := #[(1,0,0), (2,354,362), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0)]
theorem prefix345 (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (start : height w s 0≤345) :
    ∀ j<41,height w s j<Uniform169.H := by
  let u := fun i : ℕ => caps345[i]?.getD 0
  let pick := fun i : ℕ => picks345[i]?.getD (1,0,0)
  have init : Paper206Prefix.scale*height w s 0≤u 0 := by
    change 1000000000*height w s 0≤(345000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 40,Paper206Prefix.Valid Paper206DischargedRows.proved u j (pick j) := by decide +kernel
  have cap : ∀ j : Fin 41,u j<50000000000*Paper206Prefix.scale := by decide +kernel
  intro j hj
  have h := Paper206Prefix.replay w ha hd hi s Paper206DischargedRows.proved
    (window_rows verified w ha hd hi hne s) u pick 40 init cert j (by omega)
  have h' : (u j:ℝ)<50000000000000000000 := by exact_mod_cast cap ⟨j,hj⟩
  norm_num [Paper206Prefix.scale,Uniform169.H] at h ⊢
  linarith

private def caps96 : Array ℕ := #[96000000000, 152156400231, 157760912764, 250045131076, 257544388184, 408198197977, 467300814056, 740654267622, 1173909241427, 1860602128887, 2948984606179, 4674030020960, 7408162318331, 11741659486275, 18610090001739, 29496294819115, 46750521248142, 74097823146133, 117442271196362, 186141596043359, 295027449866300, 467607445217871, 741140266515115, 1174679531447936, 1861823009686118, 2950919656464884, 4677097003102826, 7413023370022664, 11749364070928173, 18622301479510348, 29515649553480699, 46781197776355186, 74146444293053951, 117519333891054744, 186263737524781146, 295221039534341607, 467914277582569382, 741626584307684964, 1175450326913411071, 1863044691595917926, 2952855976481780819, 4680165997722261029, 7417887611414547046, 11757073711136946658, 18634520970148277676]
private def picks96 : Array Paper206Prefix.Row := #[(1,0,0), (2,103,109), (1,0,0), (2,166,174), (1,0,0), (2,354,362), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0)]
theorem prefix96 (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (start : height w s 0≤96) :
    ∀ j<45,height w s j<Uniform169.H := by
  let u := fun i : ℕ => caps96[i]?.getD 0
  let pick := fun i : ℕ => picks96[i]?.getD (1,0,0)
  have init : Paper206Prefix.scale*height w s 0≤u 0 := by
    change 1000000000*height w s 0≤(96000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 44,Paper206Prefix.Valid Paper206DischargedRows.proved u j (pick j) := by decide +kernel
  have cap : ∀ j : Fin 45,u j<50000000000*Paper206Prefix.scale := by decide +kernel
  intro j hj
  have h := Paper206Prefix.replay w ha hd hi s Paper206DischargedRows.proved
    (window_rows verified w ha hd hi hne s) u pick 44 init cert j (by omega)
  have h' : (u j:ℝ)<50000000000000000000 := by exact_mod_cast cap ⟨j,hj⟩
  norm_num [Paper206Prefix.scale,Uniform169.H] at h ⊢
  linarith

private def caps81 : Array ℕ := #[81000000000, 128381962695, 132231587720, 209582108170, 232015063140, 339783633715, 441771489012, 549540059587, 871000388015, 1380502954583, 2188045417472, 3467969940250, 5496602314760, 8711908559520, 13808048391209, 21885238931442, 34687283062482, 54978042964297, 87138136553950, 138110678967344, 218900247344755, 346948683808331, 549900654094520, 871571916787078, 1381408806255630, 2189481158405421, 3470245535791991, 5500209048364116, 8717625097038620, 13817108888819561, 21899599480407749, 34710043994105661, 55014118187439952, 87195314429897295, 138201303756686778, 219043884237651046, 347176342897532044, 550261485214234655, 872143820581525564, 1382315252324811399, 2190917841435524099, 3472522624522543709, 5503818148616687283, 8723345385606360262, 13826175331702356913, 21913969452407164887, 34732819860885325695]
private def picks81 : Array Paper206Prefix.Row := #[(1,0,0), (2,85,91), (1,0,0), (2,166,174), (2,220,226), (2,354,362), (2,354,362), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0)]
theorem prefix81 (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (start : height w s 0≤81) :
    ∀ j<47,height w s j<Uniform169.H := by
  let u := fun i : ℕ => caps81[i]?.getD 0
  let pick := fun i : ℕ => picks81[i]?.getD (1,0,0)
  have init : Paper206Prefix.scale*height w s 0≤u 0 := by
    change 1000000000*height w s 0≤(81000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 46,Paper206Prefix.Valid Paper206DischargedRows.proved u j (pick j) := by decide +kernel
  have cap : ∀ j : Fin 47,u j<50000000000*Paper206Prefix.scale := by decide +kernel
  intro j hj
  have h := Paper206Prefix.replay w ha hd hi s Paper206DischargedRows.proved
    (window_rows verified w ha hd hi hne s) u pick 46 init cert j (by omega)
  have h' : (u j:ℝ)<50000000000000000000 := by exact_mod_cast cap ⟨j,hj⟩
  norm_num [Paper206Prefix.scale,Uniform169.H] at h ⊢
  linarith

private def caps76 : Array ℕ := #[76000000000, 120457150183, 123136850203, 195167290236, 222920325623, 325368815781, 432676751495, 535125241653, 848153442110, 1344291402029, 2130651464520, 3377002676956, 5352422613493, 8483389139404, 13445853679255, 21311173894426, 33777411504870, 53535930663479, 84852442632899, 134487939810506, 213158341625177, 337847978550462, 535476377515370, 848709979284825, 1345173492582262, 2132049544970297, 3379218582044775, 5355934739966743, 8488955728168557, 13454676513712193, 21325157756205461, 33799575401428911, 53571059608431042, 84908120693396217, 134576187448599979, 213298210822481359, 338069665983430330, 535827743783878070, 849266881645019745, 1346056161940670678, 2133448542805394774, 3381435941154348861, 5359449171009780418, 8494525969589054574, 13463505137493016631, 21339150793845895920, 33821753841383723378]
private def picks76 : Array Paper206Prefix.Row := #[(1,0,0), (2,76,84), (1,0,0), (2,166,174), (2,220,226), (2,354,362), (2,354,362), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0), (1,0,0)]
theorem prefix76 (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (start : height w s 0≤76) :
    ∀ j<47,height w s j<Uniform169.H := by
  let u := fun i : ℕ => caps76[i]?.getD 0
  let pick := fun i : ℕ => picks76[i]?.getD (1,0,0)
  have init : Paper206Prefix.scale*height w s 0≤u 0 := by
    change 1000000000*height w s 0≤(76000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 46,Paper206Prefix.Valid Paper206DischargedRows.proved u j (pick j) := by decide +kernel
  have cap : ∀ j : Fin 47,u j<50000000000*Paper206Prefix.scale := by decide +kernel
  intro j hj
  have h := Paper206Prefix.replay w ha hd hi s Paper206DischargedRows.proved
    (window_rows verified w ha hd hi hne s) u pick 46 init cert j (by omega)
  have h' : (u j:ℝ)<50000000000000000000 := by exact_mod_cast cap ⟨j,hj⟩
  norm_num [Paper206Prefix.scale,Uniform169.H] at h ⊢
  linarith

#print axioms prefix81
end CollatzConjecture.TwoRiseLowPrefix


/-!
# Table-free finite cycle count from certified two-rise rows and Growth

The initial root and lattice arguments specialize Paper206Prefix and the
earlier Hercher/NinetyThreeMinima resources; those authors retain credit.
This module uses only the kernel-proved two-rise rows. Growth and finite
convergence remain explicit; no remaining 206/247 row is assumed.
-/
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 25000
namespace CollatzConjecture.TwoRiseFiniteCycle
open Finset Fin.CommRing HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough

theorem resources
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card≤103) :
    ∃ s : Fin (heavy w).card, (∀ i,endpoint w s≤endpoint w i) ∧
      height w s 0≤345 ∧ 77692117359936589403≤w.length := by
  have hc : w.countP (fun a => decide (2≤a))≤103 := by simpa only [card_heavy] using hm
  obtain ⟨s,hs,hclock⟩ := RowFreeCycleResources.least_clock_le_345_of_at_most_169
    w ha hd hi hne (hc.trans (by decide))
  have hperiod := RowFreeCycleResources.period_lower_of_at_most_103 verified w ha hd hi hne hc
  refine ⟨s,hs,?_,hperiod⟩
  simpa only [height,phase,Nat.cast_zero,add_zero] using hclock

private theorem profile_one (t j : ℕ) : 1≤Uniform169.profile t j := by
  unfold Uniform169.profile
  split_ifs
  · norm_num [Uniform169.H]
  · have hh := one_le_pow₀ (n:=j-t) (by norm_num [Uniform169.mu] : 1≤Uniform169.mu)
    norm_num [Uniform169.H]
    linarith

theorem period_budget (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    {M t : ℕ} (hm : (heavy w).card≤M) (ht : 0<t)
    (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s≤endpoint w i)
    (growth : Paper206Prefix.Growth w)
    (hp : ∀ j<t,height w s j<Uniform169.H) :
    (w.length:ℝ)≤∑ j∈range M,Uniform169.profile t j := by
  obtain ⟨a,htr⟩ := ActualLastLowTrough.least_has_troughIndices w ha hd hi hne s hs
  have hh := ActualLastLowTrough.period_le_of_last_low_trough w ha hd hi hne s htr ht hp (growth s a htr)
  refine hh.trans ((sum_le_sum (g:=fun i=>Uniform169.profile t i) ?_).trans ?_)
  · intro j _
    split_ifs
    · exact le_rfl
    · exact profile_one _ _
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun j _ _ => (profile_one t j).trans' (by norm_num))

/-- Generic finite-profile client for the current Growth interface, with
the starting root and period lower bound derived for all m<=103. -/
theorem exclusion_of_prefix {M t : ℕ} (hM : M≤103) (ht : 0<t)
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (growth : Paper206Prefix.Growth w) (hm : (heavy w).card≤M)
    (hprefix : ∀ s : Fin (heavy w).card,height w s 0≤81 → ∀ j<t,height w s j<Uniform169.H)
    (budget : (∑ j∈range M,Uniform169.profile t j)<(77692117359936589403:ℝ)) : False := by
  have hm103 := hm.trans hM
  obtain ⟨s,hs,h345,hperiod⟩ := resources verified w ha hd hi hne hm103
  let L : ℝ := (w.sum:ℝ)*Real.log 2-w.length*Real.log 3
  have hp : 0≤L := by
    dsimp [L];rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg (fun i _ => actualCost_nonneg w hd i)
  have hk : 0<w.length := by
    have hh := List.countP_le_length (p:=fun a : ℕ => decide (2≤a)) (l:=w)
    have hc := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    rw [card_heavy] at hc
    omega
  have hn : (0:ℝ)<endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change L≤(heavy w).card/(endpoint w s:ℝ) at hmass
  have hmR : ((heavy w).card:ℝ)≤169 := by exact_mod_cast (show _≤169 by omega)
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hmR
  have start (R : ℕ) (gap : (169:ℝ)/2^R<L) : height w s 0≤R := by
    have hLT : (endpoint w s:ℝ)<2^R := by
      by_contra! hge
      have hlg := (div_lt_iff₀ (show (0:ℝ)<2^R by positivity)).mp gap
      linarith [mul_le_mul_of_nonneg_left hge hp]
    have hN : endpoint w s<2^R := by exact_mod_cast hLT
    simpa [height,phase] using clock_le_nat w s (H:=R) (by omega)
  have k41 := period_budget w ha hd hi hne hm103 (by decide : 0<41) s hs growth
    (TwoRiseLowPrefix.prefix345 verified w ha hd hi hne s h345)
  have b41 : (∑ j∈range 103,Uniform169.profile 41 j)<(1721039188200292347893905:ℝ) := by
    rw [show 103=41+62 by rfl,Uniform169.sum_profile,geom_sum_eq (by norm_num [Uniform169.mu] : Uniform169.mu≠1)]
    norm_num [Uniform169.H,Uniform169.mu]
  have k41N : w.length<1721039188200292347893905 := by exact_mod_cast k41.trans_lt b41
  have h96 : height w s 0≤96 := by
    apply start
    by_contra! hh
    apply (not_le_of_gt k41N)
    apply rational_lattice_step 49373105075258054570781 31150961018190238869556
      2727782575569043909543559 1721039188200292347893905
      ((13/10^6)/2^71:ℚ) (169/2^96:ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num) hk hp
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hh
  have k45 := period_budget w ha hd hi hne hm103 (by decide : 0<45) s hs growth
    (TwoRiseLowPrefix.prefix96 verified w ha hd hi hne s h96)
  have b45 : (∑ j∈range 103,Uniform169.profile 45 j)<(7736332199829210068325:ℝ) := by
    rw [show 103=45+58 by rfl,Uniform169.sum_profile,geom_sum_eq (by norm_num [Uniform169.mu] : Uniform169.mu≠1)]
    norm_num [Uniform169.H,Uniform169.mu]
  have k45N : w.length<7736332199829210068325 := by exact_mod_cast k45.trans_lt b45
  have h81 : height w s 0≤81 := by
    apply start
    by_contra! hh
    apply (not_le_of_gt k45N)
    apply rational_lattice_step 325919355854421968365 205632218873398596256
      12261796429850908150604 7736332199829210068325
      ((29/100)/2^71:ℚ) (169/2^81:ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num) hk hp
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hh
  have hcap := (period_budget w ha hd hi hne hm ht s hs growth (hprefix s h81)).trans_lt budget
  have hlarge : (77692117359936589403:ℝ)≤w.length := by exact_mod_cast hperiod
  linarith

theorem at_least_99
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (growth : Paper206Prefix.Growth w) : 99≤w.countP (fun a => decide (2≤a)) := by
  by_contra! hbad
  have hm : (heavy w).card≤98 := by rw [card_heavy];omega
  apply exclusion_of_prefix (M:=98) (t:=45) (by decide) (by decide)
    verified w ha hd hi hne growth hm (fun s hs j hj => TwoRiseLowPrefix.prefix81 verified w ha hd hi hne s hs j (by omega))
  rw [show 98=45+53 by rfl,Uniform169.sum_profile,geom_sum_eq (by norm_num [Uniform169.mu] : Uniform169.mu≠1)]
  norm_num [Uniform169.H,Uniform169.mu]

theorem at_least_101
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (growth : Paper206Prefix.Growth w) : 101≤w.countP (fun a => decide (2≤a)) := by
  by_contra! hbad
  have hm : (heavy w).card≤100 := by rw [card_heavy];omega
  apply exclusion_of_prefix (M:=100) (t:=47) (by decide) (by decide)
    verified w ha hd hi hne growth hm (fun s hs j hj => TwoRiseLowPrefix.prefix81 verified w ha hd hi hne s hs j (by omega))
  rw [show 100=47+53 by rfl,Uniform169.sum_profile,geom_sum_eq (by norm_num [Uniform169.mu] : Uniform169.mu≠1)]
  norm_num [Uniform169.H,Uniform169.mu]

#print axioms resources
#print axioms at_least_99
#print axioms at_least_101
end CollatzConjecture.TwoRiseFiniteCycle
