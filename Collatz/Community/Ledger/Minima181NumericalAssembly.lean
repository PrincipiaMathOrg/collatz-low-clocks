import Collatz.Community.Ledger.Minima181NumericalConsumer

/-! A strictly weaker incoming input for the fixed 181 conclusion.
Nine of ten floors use NO incoming-rise input. Only the floor75 candidate
needs a tail cap, weakened to 4.8e18. All C arrays are the unchanged frozen
181 data; the new floor reductions are rechecked exact rational arithmetic.
The actual profile/suffix estimates and the one weak tail cap remain OPEN.
This is not an F71-only181 theorem or the complete literal profile replay.
Original lattice/logarithm, cycle, marked-budget and181 authors retain credit.
Frozen certificate SHA256:
70794d41d14083d1ef0126eea5c78e593cb6bf1b2c2883cc672c997bc11349f1.
Formalization and the incoming-hypothesis reduction: GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181Arithmetic
open Finset HeavyCyclic HercherFloor HercherThreeRise
open Minima181Lattice Minima181Costs Minima181Numerical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section

def freeCap (p : Profile) : ℕ := root p+ceilValue p 179
def weakTailCap : ℕ := 4800000000000000000
def criticalCap : ℕ := 76+ceilValue .r76 178+weakTailCap

private theorem cost_mono (p : Profile) {a b : ℕ} (hab : a≤b) (hb : b≤180) :
    cost p a≤cost p b := by
  have h := finiteCost p
  have hh := h.superadd a (b-a) (by omega)
  rw [Nat.add_sub_of_le hab] at hh
  have hn := h.nonneg (b-a) (by omega)
  linarith only [hh,hn]

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

private theorem first_le (s : Fin (heavy w).card) (p : Profile)
    (hroot : actualClock w s≤(root p:ℝ)) :
    (ActualTrueTrough.rise w s 0:ℝ)≤(root p:ℝ) := by
  change (episodeLength w (s+0):ℝ)≤(root p:ℝ)
  rw [add_zero]
  exact (length_le_clock w ha hd hi s).trans hroot

theorem free_period (hm : (heavy w).card≤180) (hprofiles : ProfileInputs w)
    (s : Fin (heavy w).card) (p : Profile) (hroot : actualClock w s≤(root p:ℝ)) :
    w.length≤freeCap p := by
  have hpos : 0<(heavy w).card := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
  have hroot' : ActualTrueTrough.height w s 0≤(root p:ℝ) := by
    change actualClock w (s+0)≤(root p:ℝ)
    rw [add_zero];exact hroot
  have htail := hprofiles p s hroot' ((heavy w).card-1) (by omega)
  have hmono := cost_mono p (show (heavy w).card-1≤179 by omega) (by decide)
  have hceil : cost p 179≤(ceilValue p 179:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ceil_le_ceilValue p 179)
  have hfirst := first_le w ha hd hi s p hroot
  have hs := sum_range_succ' (fun j=>(ActualTrueTrough.rise w s j:ℝ)) ((heavy w).card-1)
  rw [Nat.sub_add_cancel hpos,ActualTrueTrough.total_rises w s] at hs
  have hh : (w.length:ℝ)≤(root p:ℝ)+(ceilValue p 179:ℝ) := by
    linarith only [htail,hmono,hceil,hfirst,hs]
  exact_mod_cast hh

/-- Only the tail of a floor75 candidate is used in the final theorem. -/
theorem critical_period (hne : cycleRoot w≠1) (hm : (heavy w).card≤180)
    (hprofiles : ProfileInputs w) (s : Fin (heavy w).card)
    (hroot : actualClock w s≤76)
    (hlast : ActualTrueTrough.rise w s ((heavy w).card-1)≤weakTailCap) :
    w.length≤criticalCap := by
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hm2 : 2≤(heavy w).card := by rw [card_heavy];omega
  have hroot' : ActualTrueTrough.height w s 0≤(root .r76:ℝ) := by
    change actualClock w (s+0)≤76
    rw [add_zero];exact hroot
  have htail := hprofiles .r76 s hroot' ((heavy w).card-2) (by omega)
  have hmono := cost_mono .r76 (show (heavy w).card-2≤178 by omega) (by decide)
  have hceil : cost .r76 178≤(ceilValue .r76 178:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ceil_le_ceilValue .r76 178)
  have hfirst := first_le w ha hd hi s .r76 hroot
  have h1 := sum_range_succ (fun j=>(ActualTrueTrough.rise w s j:ℝ)) ((heavy w).card-1)
  have h2 := sum_range_succ' (fun j=>(ActualTrueTrough.rise w s j:ℝ)) ((heavy w).card-2)
  rw [show (heavy w).card-1+1=(heavy w).card by omega,
    ActualTrueTrough.total_rises w s] at h1
  rw [show (heavy w).card-2+1=(heavy w).card-1 by omega] at h2
  have hl : (ActualTrueTrough.rise w s ((heavy w).card-1):ℝ)≤(weakTailCap:ℝ) := by exact_mod_cast hlast
  have hh : (w.length:ℝ)≤76+(ceilValue .r76 178:ℝ)+(weakTailCap:ℝ) := by
    change (ActualTrueTrough.rise w s 0:ℝ)≤76 at hfirst
    linarith only [h1,h2,htail,hmono,hceil,hfirst,hl]
  exact_mod_cast hh

omit ha hd hi in
def CriticalIncoming : Prop :=
  ∀ (s : Fin (heavy w).card),(∀ i,endpoint w s≤endpoint w i) →
    2^75≤endpoint w s → endpoint w s<2^76 →
      ActualTrueTrough.rise w s ((heavy w).card-1)≤weakTailCap

omit ha hd hi in
theorem critical_of_original (h : IncomingInputs w) : CriticalIncoming w := by
  intro s hs _ h76
  have hc : actualClock w s≤(root .r76:ℝ) := clock_le_nat w s (H:=76) (by omega)
  exact (h s hs .r76 hc).trans (by decide)

namespace Budget
omit ha hd hi [NeZero (heavy w).card]
theorem free72 : freeCap .r72=200820695680901607245 := by decide +kernel
theorem free73 : freeCap .r73=200820695691458250900 := by decide +kernel
theorem free74 : freeCap .r74=200820695702014894509 := by decide +kernel
theorem free75 : freeCap .r75=200820695712571538207 := by decide +kernel
theorem free76 : freeCap .r76=281383934057641435413 := by decide +kernel
theorem free77 : freeCap .r77=281383934072433087675 := by decide +kernel
theorem free78 : freeCap .r78=281383934087224739945 := by decide +kernel
theorem free79 : freeCap .r79=281383934102016397299 := by decide +kernel
theorem free80 : freeCap .r80=281383934116808049576 := by decide +kernel
theorem free81 : freeCap .r81=552434709774213302830 := by decide +kernel
theorem free82 : freeCap .r82=552434709803253418868 := by decide +kernel
theorem free87 : freeCap .r87=1519684549417965645863 := by decide +kernel
theorem free89 : freeCap .r89=1519684549577737705482 := by decide +kernel
theorem free345 : freeCap .r345=121936644755919736898275 := by decide +kernel
theorem critical : criticalCap=205620695597829526385 := by decide +kernel
theorem global_small0 : 121936644755919736898275<threshold .b0 := by decide +kernel
theorem global_clock0 : (180:ℚ)<gap .b0*((2:ℚ)^89-1) := by decide +kernel
theorem global_small1 : 1519684549577737705482<threshold .b1 := by decide +kernel
theorem global_clock1 : (180:ℚ)<gap .b1*((2:ℚ)^81-1) := by decide +kernel
theorem small71_0 : 200820695680901607245<threshold .b2 := by decide +kernel
theorem force71_0 : (8:ℚ)-1+(181-(8:ℚ))*((2:ℚ)^71/(2:ℚ)^(root .r79))<(2:ℚ)^71*gap .b2 := by decide +kernel
theorem marked71_0 : markedCap .r79 8=26537712551665899246 := by decide +kernel
theorem small71_1 : 26537712551665899246<threshold .b3 := by decide +kernel
theorem force71_1 : (64:ℚ)-1+(181-(64:ℚ))*((2:ℚ)^71/(2:ℚ)^(root .r79))<(2:ℚ)^71*gap .b3 := by decide +kernel
theorem marked71_1 : markedCap .r79 64=179952206213 := by decide +kernel
theorem small71_2 : 179952206213<threshold .b4 := by decide +kernel
theorem close71 : (180:ℚ)<gap .b4*(2:ℚ)^71 := by decide +kernel
theorem small72_0 : 200820695691458250900<threshold .b2 := by decide +kernel
theorem force72_0 : (16:ℚ)-1+(181-(16:ℚ))*((2:ℚ)^72/(2:ℚ)^(root .r80))<(2:ℚ)^72*gap .b2 := by decide +kernel
theorem marked72_0 : markedCap .r80 16=1786227783195150732 := by decide +kernel
theorem small72_1 : 1786227783195150732<threshold .b5 := by decide +kernel
theorem close72 : (180:ℚ)<gap .b5*(2:ℚ)^72 := by decide +kernel
theorem small73_0 : 200820695702014894509<threshold .b2 := by decide +kernel
theorem force73_0 : (31:ℚ)-1+(181-(31:ℚ))*((2:ℚ)^73/(2:ℚ)^(root .r80))<(2:ℚ)^73*gap .b2 := by decide +kernel
theorem marked73_0 : markedCap .r80 31=11338973467149476 := by decide +kernel
theorem small73_1 : 11338973467149476<threshold .b6 := by decide +kernel
theorem close73 : (180:ℚ)<gap .b6*(2:ℚ)^73 := by decide +kernel
theorem small74_0 : 200820695712571538207<threshold .b2 := by decide +kernel
theorem force74_0 : (63:ℚ)-1+(181-(63:ℚ))*((2:ℚ)^74/(2:ℚ)^(root .r80))<(2:ℚ)^74*gap .b2 := by decide +kernel
theorem marked74_0 : markedCap .r80 63=250665646768 := by decide +kernel
theorem small74_1 : 250665646768<threshold .b4 := by decide +kernel
theorem close74 : (180:ℚ)<gap .b4*(2:ℚ)^74 := by decide +kernel
theorem small75_0 : 205620695597829526385<threshold .b2 := by decide +kernel
theorem force75_0 : (129:ℚ)-1+(181-(129:ℚ))*((2:ℚ)^75/(2:ℚ)^(root .r82))<(2:ℚ)^75*gap .b2 := by decide +kernel
theorem marked75_0 : markedCap .r82 129=344428 := by decide +kernel
theorem small75_1 : 344428<threshold .b7 := by decide +kernel
theorem close75 : (180:ℚ)<gap .b7*(2:ℚ)^75 := by decide +kernel
theorem small76_0 : 281383934072433087675<threshold .b1 := by decide +kernel
theorem force76_0 : (7:ℚ)-1+(181-(7:ℚ))*((2:ℚ)^76/(2:ℚ)^(root .r87))<(2:ℚ)^76*gap .b1 := by decide +kernel
theorem marked76_0 : markedCap .r87 7=200820695470324365747 := by decide +kernel
theorem small76_1 : 200820695470324365747<threshold .b2 := by decide +kernel
theorem close76 : (180:ℚ)<gap .b2*(2:ℚ)^76 := by decide +kernel
theorem small77_0 : 281383934087224739945<threshold .b1 := by decide +kernel
theorem force77_0 : (14:ℚ)-1+(181-(14:ℚ))*((2:ℚ)^77/(2:ℚ)^(root .r87))<(2:ℚ)^77*gap .b1 := by decide +kernel
theorem marked77_0 : markedCap .r87 14=18939680783774243865 := by decide +kernel
theorem small77_1 : 18939680783774243865<threshold .b3 := by decide +kernel
theorem close77 : (180:ℚ)<gap .b3*(2:ℚ)^77 := by decide +kernel
theorem small78_0 : 281383934102016397299<threshold .b1 := by decide +kernel
theorem force78_0 : (27:ℚ)-1+(181-(27:ℚ))*((2:ℚ)^78/(2:ℚ)^(root .r87))<(2:ℚ)^78*gap .b1 := by decide +kernel
theorem marked78_0 : markedCap .r87 27=236043383539288174 := by decide +kernel
theorem small78_1 : 236043383539288174<threshold .b5 := by decide +kernel
theorem close78 : (180:ℚ)<gap .b5*(2:ℚ)^78 := by decide +kernel
theorem small79_0 : 281383934116808049576<threshold .b1 := by decide +kernel
theorem force79_0 : (54:ℚ)-1+(181-(54:ℚ))*((2:ℚ)^79/(2:ℚ)^(root .r87))<(2:ℚ)^79*gap .b1 := by decide +kernel
theorem marked79_0 : markedCap .r87 54=26149100430625 := by decide +kernel
theorem small79_1 : 26149100430625<threshold .b6 := by decide +kernel
theorem close79 : (180:ℚ)<gap .b6*(2:ℚ)^79 := by decide +kernel
theorem small80_0 : 552434709774213302830<threshold .b1 := by decide +kernel
theorem force80_0 : (108:ℚ)-1+(181-(108:ℚ))*((2:ℚ)^80/(2:ℚ)^(root .r87))<(2:ℚ)^80*gap .b1 := by decide +kernel
theorem marked80_0 : markedCap .r87 108=18535294 := by decide +kernel
theorem small80_1 : 18535294<threshold .b8 := by decide +kernel
theorem close80 : (180:ℚ)<gap .b8*(2:ℚ)^80 := by decide +kernel
end Budget

section Cells
variable (hm : (heavy w).card≤180) (hprofiles : ProfileInputs w)
variable (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s≤endpoint w i)
include hm hprofiles hs

/-- The global clock ceiling needs no incoming estimate or F71. -/
theorem root_le81 (h345 : actualClock w s≤345) : actualClock w s≤81 := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r345 h345).trans_eq Budget.free345
  have h89 := Minima181Numerical.clock_from_gap w ha hd hi .b0
    (k0.trans_lt Budget.global_small0) hm s hs 89 Budget.global_clock0
  have k1 := (free_period w ha hd hi hm hprofiles s .r89 h89).trans_eq Budget.free89
  exact Minima181Numerical.clock_from_gap w ha hd hi .b1
    (k1.trans_lt Budget.global_small1) hm s hs 81 Budget.global_clock1

/-- Floor71 closes with no incoming-rise estimate or F71. -/
theorem cell71 (hfloor : 2^71≤endpoint w s)
    (hclock : actualClock w s≤72) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r72 hclock).trans_eq Budget.free72
  have bound0 := k0.trans_lt Budget.small71_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 71 hfloor
    .r79 (by decide) 8 (by decide) .b2 bound0 Budget.force71_0).trans_eq Budget.marked71_0
  have bound1 := k1.trans_lt Budget.small71_1
  have k2 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 71 hfloor
    .r79 (by decide) 64 (by decide) .b3 bound1 Budget.force71_1).trans_eq Budget.marked71_1
  have bound2 := k2.trans_lt Budget.small71_2
  exact Minima181Numerical.floor_contradiction w ha hd hi .b4 bound2 hm s hs 71 hfloor Budget.close71

/-- Floor72 closes with no incoming-rise estimate or F71. -/
theorem cell72 (hfloor : 2^72≤endpoint w s)
    (hclock : actualClock w s≤73) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r73 hclock).trans_eq Budget.free73
  have bound0 := k0.trans_lt Budget.small72_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 72 hfloor
    .r80 (by decide) 16 (by decide) .b2 bound0 Budget.force72_0).trans_eq Budget.marked72_0
  have bound1 := k1.trans_lt Budget.small72_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b5 bound1 hm s hs 72 hfloor Budget.close72

/-- Floor73 closes with no incoming-rise estimate or F71. -/
theorem cell73 (hfloor : 2^73≤endpoint w s)
    (hclock : actualClock w s≤74) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r74 hclock).trans_eq Budget.free74
  have bound0 := k0.trans_lt Budget.small73_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 73 hfloor
    .r80 (by decide) 31 (by decide) .b2 bound0 Budget.force73_0).trans_eq Budget.marked73_0
  have bound1 := k1.trans_lt Budget.small73_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b6 bound1 hm s hs 73 hfloor Budget.close73

/-- Floor74 closes with no incoming-rise estimate or F71. -/
theorem cell74 (hfloor : 2^74≤endpoint w s)
    (hclock : actualClock w s≤75) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r75 hclock).trans_eq Budget.free75
  have bound0 := k0.trans_lt Budget.small74_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 74 hfloor
    .r80 (by decide) 63 (by decide) .b2 bound0 Budget.force74_0).trans_eq Budget.marked74_0
  have bound1 := k1.trans_lt Budget.small74_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b4 bound1 hm s hs 74 hfloor Budget.close74

/-- The sole incoming-dependent cell, using only the weak4.8e18 cap. -/
theorem cell75 (hne : cycleRoot w≠1) (hfloor : 2^75≤endpoint w s)
    (hclock : actualClock w s≤76)
    (hlast : ActualTrueTrough.rise w s ((heavy w).card-1)≤weakTailCap) : False := by
  have k0 := (critical_period w ha hd hi hne hm hprofiles s hclock hlast).trans_eq Budget.critical
  have bound0 := k0.trans_lt Budget.small75_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 75 hfloor
    .r82 (by decide) 129 (by decide) .b2 bound0 Budget.force75_0).trans_eq Budget.marked75_0
  have bound1 := k1.trans_lt Budget.small75_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b7 bound1 hm s hs 75 hfloor Budget.close75

/-- Floor76 closes with no incoming-rise estimate or F71. -/
theorem cell76 (hfloor : 2^76≤endpoint w s)
    (hclock : actualClock w s≤77) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r77 hclock).trans_eq Budget.free77
  have bound0 := k0.trans_lt Budget.small76_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 76 hfloor
    .r87 (by decide) 7 (by decide) .b1 bound0 Budget.force76_0).trans_eq Budget.marked76_0
  have bound1 := k1.trans_lt Budget.small76_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b2 bound1 hm s hs 76 hfloor Budget.close76

/-- Floor77 closes with no incoming-rise estimate or F71. -/
theorem cell77 (hfloor : 2^77≤endpoint w s)
    (hclock : actualClock w s≤78) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r78 hclock).trans_eq Budget.free78
  have bound0 := k0.trans_lt Budget.small77_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 77 hfloor
    .r87 (by decide) 14 (by decide) .b1 bound0 Budget.force77_0).trans_eq Budget.marked77_0
  have bound1 := k1.trans_lt Budget.small77_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b3 bound1 hm s hs 77 hfloor Budget.close77

/-- Floor78 closes with no incoming-rise estimate or F71. -/
theorem cell78 (hfloor : 2^78≤endpoint w s)
    (hclock : actualClock w s≤79) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r79 hclock).trans_eq Budget.free79
  have bound0 := k0.trans_lt Budget.small78_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 78 hfloor
    .r87 (by decide) 27 (by decide) .b1 bound0 Budget.force78_0).trans_eq Budget.marked78_0
  have bound1 := k1.trans_lt Budget.small78_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b5 bound1 hm s hs 78 hfloor Budget.close78

/-- Floor79 closes with no incoming-rise estimate or F71. -/
theorem cell79 (hfloor : 2^79≤endpoint w s)
    (hclock : actualClock w s≤80) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r80 hclock).trans_eq Budget.free80
  have bound0 := k0.trans_lt Budget.small79_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 79 hfloor
    .r87 (by decide) 54 (by decide) .b1 bound0 Budget.force79_0).trans_eq Budget.marked79_0
  have bound1 := k1.trans_lt Budget.small79_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b6 bound1 hm s hs 79 hfloor Budget.close79

/-- Floor80 closes with no incoming-rise estimate or F71. -/
theorem cell80 (hfloor : 2^80≤endpoint w s)
    (hclock : actualClock w s≤81) : False := by
  have k0 := (free_period w ha hd hi hm hprofiles s .r81 hclock).trans_eq Budget.free81
  have bound0 := k0.trans_lt Budget.small80_0
  have k1 := (Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 80 hfloor
    .r87 (by decide) 108 (by decide) .b1 bound0 Budget.force80_0).trans_eq Budget.marked80_0
  have bound1 := k1.trans_lt Budget.small80_1
  exact Minima181Numerical.floor_contradiction w ha hd hi .b8 bound1 hm s hs 80 hfloor Budget.close80

omit ha hd hi hm hprofiles hs [NeZero (heavy w).card] in
theorem endpoint_lt_of_clock (B : ℕ) (h : actualClock w s≤(B:ℝ)) : endpoint w s<2^B := by
  have he : (2:ℝ)^(actualClock w s)=(endpoint w s:ℝ)+1 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h
  rw [he,Real.rpow_natCast] at hp
  have hn : (endpoint w s:ℝ)<(2:ℝ)^B := by linarith only [hp]
  exact_mod_cast hn

/-- Under the suffix costs alone, every remaining m≤180 counterexample
must have its least minimum in the single75-bit floor cell. -/
theorem floor75_only
    (verified : ∀ n:ℕ,0<n → n<2^71 → ReachesOne n) (hne : cycleRoot w≠1)
    (h345 : actualClock w s≤345) :
    2^75≤endpoint w s ∧ endpoint w s<2^76 ∧ w.length≤281383934057641435413 := by
  have h81 := root_le81 w ha hd hi hm hprofiles s hs h345
  have hN81 := endpoint_lt_of_clock w s 81 h81
  have hN71 : 2^71≤endpoint w s := by
    by_contra h
    exact endpoint_not_reachesOne w ha hd hi hne s
      (verified (endpoint w s) (BinaryAlphabet.phaseHeight_pos w hd _) (by omega))
  have clock (B : ℕ) (hN : endpoint w s<2^B) : actualClock w s≤(B:ℝ) := clock_le_nat w s (by omega)
  by_cases h72 : endpoint w s<2^72
  · exact False.elim (cell71 w ha hd hi hm hprofiles s hs (by omega) (clock 72 h72))
  by_cases h73 : endpoint w s<2^73
  · exact False.elim (cell72 w ha hd hi hm hprofiles s hs (by omega) (clock 73 h73))
  by_cases h74 : endpoint w s<2^74
  · exact False.elim (cell73 w ha hd hi hm hprofiles s hs (by omega) (clock 74 h74))
  by_cases h75 : endpoint w s<2^75
  · exact False.elim (cell74 w ha hd hi hm hprofiles s hs (by omega) (clock 75 h75))
  have h75 : 2^75≤endpoint w s := by omega
  have h76 : endpoint w s<2^76 := by
    by_contra hn76
    by_cases h77 : endpoint w s<2^77
    · exact cell76 w ha hd hi hm hprofiles s hs (by omega) (clock 77 h77)
    by_cases h78 : endpoint w s<2^78
    · exact cell77 w ha hd hi hm hprofiles s hs (by omega) (clock 78 h78)
    by_cases h79 : endpoint w s<2^79
    · exact cell78 w ha hd hi hm hprofiles s hs (by omega) (clock 79 h79)
    by_cases h80 : endpoint w s<2^80
    · exact cell79 w ha hd hi hm hprofiles s hs (by omega) (clock 80 h80)
    exact cell80 w ha hd hi hm hprofiles s hs (by omega) h81
  exact ⟨h75,h76,(free_period w ha hd hi hm hprofiles s .r76 (clock 76 h76)).trans_eq Budget.free76⟩

/-- The full numeric contradiction now needs only the single weak tail
cap on the75-bit cell. Full profile validity is still a separate premise. -/
theorem contradiction
    (verified : ∀ n:ℕ,0<n → n<2^71 → ReachesOne n) (hne : cycleRoot w≠1)
    (htail : CriticalIncoming w) (h345 : actualClock w s≤345) : False := by
  obtain ⟨h75,h76,_⟩ := floor75_only w ha hd hi hm hprofiles s hs verified hne h345
  have hclock : actualClock w s≤76 := clock_le_nat w s (H:=76) (by omega)
  exact cell75 w ha hd hi hm hprofiles s hs hne h75 hclock (htail s hs h75 h76)
end Cells
end
end CollatzConjecture.Minima181Arithmetic

namespace CollatzConjecture.Minima181Arithmetic
open HeavyCyclic Minima181Numerical
set_option autoImplicit false
noncomputable section

/-- The incoming input is removed from nine cases. The fixed181 conclusion needs
only actual suffix costs and the much weaker floor75 incoming cap, besides
the deliberately retained F71. Both inputs are required only for m≤180. -/
theorem at_least_181_of_profile_costs
    (verified : ∀ n:ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hinputs : ∀ inst : NeZero (heavy w).card,(heavy w).card≤180 →
      @ProfileInputs w inst ∧ @CriticalIncoming w inst) :
    181≤w.countP (fun a=>decide (2≤a)) := by
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hpos : 0<(heavy w).card := by rw [card_heavy];omega
  let inst : NeZero (heavy w).card := ⟨Nat.ne_of_gt hpos⟩
  by_contra hbad
  have hm : (heavy w).card≤180 := by rw [card_heavy];omega
  obtain ⟨_,s,hs,h345⟩ := Minima181.initial_resources_181 w ha hd hi hne hm
  obtain ⟨hp,ht⟩ := hinputs inst hm
  exact contradiction w ha hd hi hm hp s hs verified hne ht h345

#print axioms free_period
#print axioms critical_period
#print axioms critical_of_original
#print axioms root_le81
#print axioms floor75_only
#print axioms cell71
#print axioms cell72
#print axioms cell73
#print axioms cell74
#print axioms cell75
#print axioms cell76
#print axioms cell77
#print axioms cell78
#print axioms cell79
#print axioms cell80
#print axioms contradiction
#print axioms at_least_181_of_profile_costs
end
end CollatzConjecture.Minima181Arithmetic
