import Collatz.Community.Ledger.Row314MiddleCrossed2533

/-! Full progression certificates for crossed callers 26 and 33. The witness
is an own-one Shield point bought by an explicit ticket and companion edge.
Only the caller's non-Floor premise is left to the residue calculation. -/
namespace CollatzConjecture.MiddlePartners2633
open ThreeHeightSixGateCertificates (value)
open Original54CrossedRank (Swapped)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook

set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Compare the two actual Middle weights once for both pairs of clocks. -/
theorem of_contacts (L : ℕ) {b d i j l m : ℕ}
    (five : b%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised b)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors b)
    (one : d%576=82) (hit : Shield d) (size : 1073741824*d < 36893488147419103232*b)
    (up : shortcutStep^[i] (9*b-1) = shortcutStep^[j] d)
    (low : shortcutStep^[l] b = shortcutStep^[m] (9*d-1)) :
    Swapped (Row314MiddleFootprints.weight L) b := by
  have hB := Row314MiddleCrossed2533.caller_fee five nr nf
  have hD := Row314MiddleCrossed2533.helper_fee one hit
  have lb : ThreeRow224Price.Live b := by
    have e : b = 2098+2304*(b/2304) := by omega
    rw [e]
    exact Original54CrossedRank.h2live _
  have ld : ThreeRow224Price.Live d := by
    have e : d = 82+576*(d/576) := by omega
    rw [e]
    exact Original54HeightOneRank.live _
  refine ⟨d,i,j,l,m,by omega,by omega,?_,up,low⟩
  change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ b
  rw [ThreeRow314Price.at_open314 ld (by omega), ThreeRow314Price.at_open314 lb (by omega),
    show Row314MiddleRaise.price Row314MiddleFootprints.Allowed d = 2^30 from hD]
  replace hB : 2^65 ≤ Row314MiddleRaise.price Row314MiddleFootprints.Allowed b := hB
  rw [show (2:ℕ)^65 = 36893488147419103232 by norm_num] at hB
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  exact size.trans_le (Nat.mul_le_mul_right _ hB)

namespace Cell26
def b (k : ℕ) := 58246146284904727858+212986666247081951232*k
def d (k : ℕ) := 1412190403516275773991634+5163907749017957041176576*k
def src (k : ℕ) := 62834887949424135695794+229766158998662761414656*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 26 (11772124+43046721*k) := by
  change _ = 3787610604850+4947802324992*(11772124+43046721*k)
  unfold b
  ring

private theorem pairs :
    pair 27 59 (9*58246146284904727858-1) 1412190403516275773991634
      (9*212986666247081951232) 5163907749017957041176576 ∧
    pair 39 71 58246146284904727858 (9*1412190403516275773991634-1)
      212986666247081951232 (9*5163907749017957041176576) := by decide +kernel

theorem contacts (k : ℕ) :
    shortcutStep^[27] (9*b k-1) = shortcutStep^[59] (d k) ∧
    shortcutStep^[39] (b k) = shortcutStep^[71] (9*d k-1) := by
  have eq (a c : ℕ) (pos : 0<a) : 9*(a+c*k)-1=(9*a-1)+(9*c)*k := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  unfold b d
  rw [eq 58246146284904727858 212986666247081951232 (by decide),
      eq 1412190403516275773991634 5163907749017957041176576 (by decide)]
  exact ⟨lift pairs.1 k, lift pairs.2 k⟩

private theorem gate_mem :
    (Row314FootRank.b729_132[0]'(by decide)) ∈ Row314FootRank.b729_132 :=
  List.getElem_mem _
private theorem gate_form :
    (Row314FootRank.b729_132[0]'(by decide)).form = ⟨89189074,75497472⟩ := by decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
  decide +kernel

theorem src_cheap (k : ℕ) : CheapSix (src k) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace243_119, _, ticket_mem, 47347372888201779+173133498956120064*k, ?_⟩
  rw [ticket_form]
  unfold src value
  ring

theorem edge (k : ℕ) : Row314CarrySix.Edge (src k) (d k) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨3968434,3359232⟩, _, .b729_132, _, gate_mem, 18705134968178480+68398419340689408*k, ?_, ?_⟩
  · unfold src value
    ring
  · rw [gate_form]
    unfold d value
    ring

theorem legacy (k : ℕ) : Row314RebookCompSix.LegacyH1 (d k) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of729_132, by decide +kernel, _, gate_mem, ?_⟩
  rw [gate_form]
  unfold d
  dsimp only
  omega

theorem shield (k : ℕ) : Shield (d k) :=
  .seed (.seed (Or.inl (legacy k))) (Or.inr ⟨src k, src_cheap k, edge k⟩)

theorem swapped (L k : ℕ) (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    Swapped (Row314MiddleFootprints.weight L) (b k) := by
  have five : b k % 2304=2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b k) := by
    rw [b_eq] at five ⊢
    exact Row314MiddleCrossed2533.not_raised _ _ five
  exact of_contacts L five nr nf (by unfold d; omega) (shield k)
    (by unfold b d; omega) (contacts k).1 (contacts k).2

end Cell26

namespace Cell33
def b (k : ℕ) := 12396570839839662755122+13631146639813244878848*k
def d (k : ℕ) := 400743385170949214816487058+440653461249532334180401152*k
def src (k : ℕ) := 225418154158658933334273970+247867571952861937976475648*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 33 (39147970+43046721*k) := by
  change _ = 152817770515762+316659348799488*(39147970+43046721*k)
  unfold b
  ring

private theorem pairs :
    pair 29 63 (9*12396570839839662755122-1) 400743385170949214816487058
      (9*13631146639813244878848) 440653461249532334180401152 ∧
    pair 45 79 12396570839839662755122 (9*400743385170949214816487058-1)
      13631146639813244878848 (9*440653461249532334180401152) := by decide +kernel

theorem contacts (k : ℕ) :
    shortcutStep^[29] (9*b k-1) = shortcutStep^[63] (d k) ∧
    shortcutStep^[45] (b k) = shortcutStep^[79] (9*d k-1) := by
  have eq (a c : ℕ) (pos : 0<a) : 9*(a+c*k)-1=(9*a-1)+(9*c)*k := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  unfold b d
  rw [eq 12396570839839662755122 13631146639813244878848 (by decide),
      eq 400743385170949214816487058 440653461249532334180401152 (by decide)]
  exact ⟨lift pairs.1 k, lift pairs.2 k⟩

private theorem gate_mem :
    (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
  List.getElem_mem _
private theorem gate_form :
    (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_281[5]'(by decide)) ∈ Row314IndependentOwnOne.replace729_281 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_281[5]'(by decide)).gate.form = ⟨1883041714,1358954496⟩ := by
  decide +kernel

theorem src_cheap (k : ℕ) : CheapSix (src k) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_281, _, ticket_mem, 165876160550013686+182395784908505088*k, ?_⟩
  rw [ticket_form]
  unfold src value
  ring

theorem edge (k : ℕ) : Row314CarrySix.Edge (src k) (d k) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate_mem, 603936669878094278693+664082786653543858176*k, ?_, ?_⟩
  · unfold src value
    ring
  · rw [gate_form]
    unfold d value
    ring

theorem legacy (k : ℕ) : Row314RebookCompSix.LegacyH1 (d k) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_64, by decide +kernel, _, gate_mem, ?_⟩
  rw [gate_form]
  unfold d
  dsimp only
  omega

theorem shield (k : ℕ) : Shield (d k) :=
  .seed (.seed (Or.inl (legacy k))) (Or.inr ⟨src k, src_cheap k, edge k⟩)

theorem swapped (L k : ℕ) (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    Swapped (Row314MiddleFootprints.weight L) (b k) := by
  have five : b k % 2304=2098 := by unfold b; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b k) := by
    rw [b_eq] at five ⊢
    exact Row314MiddleCrossed2533.not_raised _ _ five
  exact of_contacts L five nr nf (by unfold d; omega) (shield k)
    (by unfold b d; omega) (contacts k).1 (contacts k).2

end Cell33

end CollatzConjecture.MiddlePartners2633
