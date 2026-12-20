import Collatz.Community.Ledger.RayFortyPredecessorWall
import Collatz.Community.Ledger.RayFortyTwoTerminal
import Collatz.Community.Ledger.DirectFortyAffordability
import Collatz.Community.Ledger.Original54HeightOneRank

namespace CollatzConjecture.RayFortyThreeHundredG

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

open Function
open Row314SmallerTransfers (Meets)
open RayFortyPredecessorWall (Same same_iff)
open DirectFortyReceipts (helper)
open Row314Word (Runs clock)

abbrev modulus : ℕ := 2056589122535424
abbrev residue : ℕ := 1321208224481719
abbrev word : List Row314Word.Letter := List.replicate 300 .G

theorem cofinal :
    ∃ r < 2^1816, ∀ v : ℕ,
      (∃ d, Runs word (helper v) d ∧ d % 65536 = 439) ↔
        ∃ u, v = r + 2^1816 * u := by
  have clock_eq : clock word = 1800 := by decide +kernel
  have odd : Odd (31381059609 : ℕ) := ⟨15690529804, rfl⟩
  obtain ⟨r, small, run⟩ :=
    Row314Word.refined_cylinder word 8938342108 31381059609 439 16 odd
  rw [clock_eq] at small run
  exact ⟨r, small, run⟩

private theorem even_link {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a s b t q : ℕ) (ha : a = 2*b) (hs : s = 2*t) :
    P (a+s*q) ↔ P (b+t*q) := by
  have eq : a+s*q = 2*(b+t*q) := by rw [ha, hs, Nat.mul_add, Nat.mul_assoc]
  have he : Even (a+s*q) := ⟨b+t*q, by rw [eq, two_mul]⟩
  have step : shortcutStep (a+s*q) = b+t*q := by
    change (if Even (a+s*q) then (a+s*q)/2 else (3*(a+s*q)+1)/2) = _
    rw [ite_eq_left he, eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  simpa only [step] using inv (a+s*q)

private theorem odd_link {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a s b t q : ℕ) (ha : a%2 = 1) (hs : s%2 = 0)
    (hb : 3*a+1 = 2*b) (ht : 3*s = 2*t) :
    P (a+s*q) ↔ P (b+t*q) := by
  have ho : ¬Even (a+s*q) := by
    rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, ha, hs]
    simp
  have eq : 3*(a+s*q)+1 = 2*(b+t*q) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc, ← hb, ← ht]
    omega
  have step : shortcutStep (a+s*q) = b+t*q := by
    change (if Even (a+s*q) then (a+s*q)/2 else (3*(a+s*q)+1)/2) = _
    rw [ite_eq_right ho, eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  simpa only [step] using inv (a+s*q)

private theorem lower_path (q : ℕ) : Same (residue+modulus*q) (1981812336722578+3084883683803136*q) := by
  intro P inv
  calc
    P (1321208224481719 + 2056589122535424 * q) ↔ P (1981812336722579 + 3084883683803136 * q) := odd_link inv 1321208224481719 2056589122535424 1981812336722579 3084883683803136 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (2972718505083869 + 4627325525704704 * q) := odd_link inv 1981812336722579 3084883683803136 2972718505083869 4627325525704704 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (4459077757625804 + 6940988288557056 * q) := odd_link inv 2972718505083869 4627325525704704 4459077757625804 6940988288557056 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (2229538878812902 + 3470494144278528 * q) := even_link inv 4459077757625804 6940988288557056 2229538878812902 3470494144278528 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (1114769439406451 + 1735247072139264 * q) := even_link inv 2229538878812902 3470494144278528 1114769439406451 1735247072139264 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (743179626270967 + 1156831381426176 * q) := (odd_link inv 743179626270967 1156831381426176 1114769439406451 1735247072139264 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
    _ ↔ P (1486359252541934 + 2313662762852352 * q) := (even_link inv 1486359252541934 2313662762852352 743179626270967 1156831381426176 q (by decide +kernel) (by decide +kernel)).symm
    _ ↔ P (990906168361289 + 1542441841901568 * q) := (odd_link inv 990906168361289 1542441841901568 1486359252541934 2313662762852352 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
    _ ↔ P (1981812336722578 + 3084883683803136 * q) := (even_link inv 1981812336722578 3084883683803136 990906168361289 1542441841901568 q (by decide +kernel) (by decide +kernel)).symm

private theorem upper_path (q : ℕ) : Same (9*(residue+modulus*q)-1) (15854498693780626+24679069470425088*q) := by
  intro P inv
  have e : 9*(residue+modulus*q)-1 = 11890874020335470+18509302102818816*q := by
    unfold residue modulus
    omega
  rw [e]
  calc
    P (11890874020335470 + 18509302102818816 * q) ↔ P (7927249346890313 + 12339534735212544 * q) := (odd_link inv 7927249346890313 12339534735212544 11890874020335470 18509302102818816 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
    _ ↔ P (15854498693780626 + 24679069470425088 * q) := (even_link inv 15854498693780626 24679069470425088 7927249346890313 12339534735212544 q (by decide +kernel) (by decide +kernel)).symm

private theorem middle_left (q : ℕ) :
    Same (17836311030503201+27763953154228224*q) (11287040573990308+17569376605410048*q) := by
  intro P inv
  calc
    P (17836311030503201 + 27763953154228224 * q) ↔ P (26754466545754802 + 41645929731342336 * q) := odd_link inv 17836311030503201 27763953154228224 26754466545754802 41645929731342336 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (13377233272877401 + 20822964865671168 * q) := even_link inv 26754466545754802 41645929731342336 13377233272877401 20822964865671168 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (20065849909316102 + 31234447298506752 * q) := odd_link inv 13377233272877401 20822964865671168 20065849909316102 31234447298506752 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (10032924954658051 + 15617223649253376 * q) := even_link inv 20065849909316102 31234447298506752 10032924954658051 15617223649253376 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (15049387431987077 + 23425835473880064 * q) := odd_link inv 10032924954658051 15617223649253376 15049387431987077 23425835473880064 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (22574081147980616 + 35138753210820096 * q) := odd_link inv 15049387431987077 23425835473880064 22574081147980616 35138753210820096 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (11287040573990308 + 17569376605410048 * q) := even_link inv 22574081147980616 35138753210820096 11287040573990308 17569376605410048 q (by decide +kernel) (by decide +kernel)

private theorem middle_right (q : ℕ) :
    Same (142690488244025633+222111625233825792*q) (11287040573990308+17569376605410048*q) := by
  intro P inv
  calc
    P (142690488244025633 + 222111625233825792 * q) ↔ P (214035732366038450 + 333167437850738688 * q) := odd_link inv 142690488244025633 222111625233825792 214035732366038450 333167437850738688 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (107017866183019225 + 166583718925369344 * q) := even_link inv 214035732366038450 333167437850738688 107017866183019225 166583718925369344 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (160526799274528838 + 249875578388054016 * q) := odd_link inv 107017866183019225 166583718925369344 160526799274528838 249875578388054016 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (80263399637264419 + 124937789194027008 * q) := even_link inv 160526799274528838 249875578388054016 80263399637264419 124937789194027008 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (120395099455896629 + 187406683791040512 * q) := odd_link inv 80263399637264419 124937789194027008 120395099455896629 187406683791040512 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (180592649183844944 + 281110025686560768 * q) := odd_link inv 120395099455896629 187406683791040512 180592649183844944 281110025686560768 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (90296324591922472 + 140555012843280384 * q) := even_link inv 180592649183844944 281110025686560768 90296324591922472 140555012843280384 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (45148162295961236 + 70277506421640192 * q) := even_link inv 90296324591922472 140555012843280384 45148162295961236 70277506421640192 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (22574081147980618 + 35138753210820096 * q) := even_link inv 45148162295961236 70277506421640192 22574081147980618 35138753210820096 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (11287040573990309 + 17569376605410048 * q) := even_link inv 22574081147980618 35138753210820096 11287040573990309 17569376605410048 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (16930560860985464 + 26354064908115072 * q) := odd_link inv 11287040573990309 17569376605410048 16930560860985464 26354064908115072 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ ↔ P (8465280430492732 + 13177032454057536 * q) := even_link inv 16930560860985464 26354064908115072 8465280430492732 13177032454057536 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (4232640215246366 + 6588516227028768 * q) := even_link inv 8465280430492732 13177032454057536 4232640215246366 6588516227028768 q (by decide +kernel) (by decide +kernel)
    _ ↔ P (2821760143497577 + 4392344151352512 * q) := (odd_link inv 2821760143497577 4392344151352512 4232640215246366 6588516227028768 q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
    _ ↔ P (5643520286995154 + 8784688302705024 * q) := (even_link inv 5643520286995154 8784688302705024 2821760143497577 4392344151352512 q (by decide +kernel) (by decide +kernel)).symm
    _ ↔ P (11287040573990308 + 17569376605410048 * q) := (even_link inv 11287040573990308 17569376605410048 5643520286995154 8784688302705024 q (by decide +kernel) (by decide +kernel)).symm

theorem ray_contacts (d : ℕ) (phase : d%modulus = residue) :
    let c₁ := (3*d-1)/2
    let c₂ := 12*d-2
    c₁ % 576 = 82 ∧ c₂ % 576 = 82 ∧
      Meets d c₁ ∧ Meets (9*c₁-1) (9*c₂-1) ∧ Meets c₂ (9*d-1) := by
  let q := d/modulus
  have eq : d = residue+modulus*q := by
    rw [← phase]
    exact (Nat.mod_add_div d modulus).symm
  rw [eq]
  have e₁ : (3*(residue+modulus*q)-1)/2 = 1981812336722578+3084883683803136*q := by
    unfold residue modulus
    omega
  have e₂ : 12*(residue+modulus*q)-2 = 15854498693780626+24679069470425088*q := by
    unfold residue modulus
    omega
  dsimp only
  rw [e₁, e₂]
  refine ⟨by omega, by omega, (same_iff _ _).mp (lower_path q), ?_,
    (same_iff _ _).mp (fun P inv => (upper_path q P inv).symm)⟩
  apply (same_iff _ _).mp
  intro P inv
  have mid₁ := middle_left q P inv
  have mid₂ := middle_right q P inv
  have a : 9*(1981812336722578+3084883683803136*q)-1 = 17836311030503201+27763953154228224*q := by omega
  have b : 9*(15854498693780626+24679069470425088*q)-1 = 142690488244025633+222111625233825792*q := by omega
  rw [a,b]
  exact mid₁.trans mid₂.symm

/-- The exact G affine identity iterated with symbolic exponents. -/
theorem g_identity (n x d : ℕ) (run : Runs (List.replicate n .G) x d) :
    64^n * (11*d-2) = 9^n * (11*x-2) := by
  induction n generalizing x d with
  | zero => cases run; rfl
  | succ n ih =>
    rw [List.replicate_succ] at run
    cases run with
    | @cons w a u d rest =>
      have step : 64*(11*(1+9*u)-2) = 9*(11*(6+64*u)-2) := by omega
      change 64^(n+1)*(11*d-2) = 9^(n+1)*(11*(6+64*u)-2)
      calc
        _ = 64*(64^n*(11*d-2)) := by rw [pow_succ', Nat.mul_assoc]
        _ = 9^n*(64*(11*(1+9*u)-2)) := by rw [ih _ _ rest]; ac_rfl
        _ = _ := by rw [step, pow_succ, Nat.mul_assoc]

theorem exact_phase {v d : ℕ} (run : Runs word (helper v) d) (phase : d%65536 = 439) :
    d % modulus = residue := by
  have power : (3:ℕ)^22 = 9^11 := by
    rw [show (22:ℕ) = 2*11 from rfl, pow_mul]
    rfl
  have divPow : 3^22 ∣ (9:ℕ)^300 := by
    rw [power]
    exact Nat.pow_dvd_pow 9 (by decide : 11 ≤ 300)
  have dvdProd : 3^22 ∣ 64^300*(11*d-2) := by
    rw [g_identity 300 (helper v) d run]
    exact dvd_mul_of_dvd_left divPow _
  have cop : Nat.Coprime (3^22) ((64:ℕ)^300) :=
    (by decide +kernel : Nat.Coprime (3^22) 64).pow_right _
  have dvd : 3^22 ∣ 11*d-2 := cop.dvd_of_dvd_mul_left dvdProd
  have large : 439 ≤ d := by simpa only [phase] using Nat.mod_le d 65536
  have lo : 2 ≤ 11*d := (by decide : 2 ≤ 11*439).trans (Nat.mul_le_mul_left 11 large)
  have eq : Nat.ModEq (3^22) 2 (11*d) := (Nat.modEq_iff_dvd' lo).2 dvd
  have eg : Nat.ModEq (3^22) (11*d) (11*residue) :=
    eq.symm.trans (by decide +kernel)
  have inv : Nat.ModEq (3^22) (17116941605*11) 1 := by decide +kernel
  have left : Nat.ModEq (3^22) ((17116941605*11)*d) d := by
    simpa only [one_mul] using inv.mul_right d
  have right : Nat.ModEq (3^22) ((17116941605*11)*residue) residue := by
    simpa only [one_mul] using inv.mul_right residue
  have mul : Nat.ModEq (3^22) ((17116941605*11)*d) ((17116941605*11)*residue) := by
    simpa only [Nat.mul_assoc] using eg.mul_left 17116941605
  have three := left.symm.trans (mul.trans right)
  have two : Nat.ModEq 65536 d residue := phase.trans (by decide +kernel)
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide +kernel : Nat.Coprime 65536 (3^22))).1 ⟨two, three⟩

theorem g_bounds (n x d : ℕ) (run : Runs (List.replicate n .G) x d) :
    d ≤ x ∧ 9^n*x ≤ 64^n*d ∧ (2 ≤ d → 7^n*d ≤ x) := by
  induction n generalizing x d with
  | zero => cases run; simp
  | succ n ih =>
    rw [List.replicate_succ] at run
    cases run with
    | @cons w a u d rest =>
      obtain ⟨small, mass, decay⟩ := ih _ _ rest
      change d ≤ 6+64*u ∧ 9^(n+1)*(6+64*u) ≤ 64^(n+1)*d ∧
        (2 ≤ d → 7^(n+1)*d ≤ 6+64*u)
      refine ⟨small.trans (by omega), ?_, ?_⟩
      · calc
          _ = 9^n*(9*(6+64*u)) := by rw [pow_succ, Nat.mul_assoc]
          _ ≤ 9^n*(64*(1+9*u)) := Nat.mul_le_mul_left _ (by omega)
          _ = 64*(9^n*(1+9*u)) := by ac_rfl
          _ ≤ 64*(64^n*d) := Nat.mul_le_mul_left _ mass
          _ = _ := by rw [pow_succ', Nat.mul_assoc]
      · intro big
        have above : 2 ≤ 1+9*u := big.trans small
        calc
          _ = 7*(7^n*d) := by rw [pow_succ', Nat.mul_assoc]
          _ ≤ 7*(1+9*u) := Nat.mul_le_mul_left _ (decay big)
          _ ≤ _ := by omega

open DirectFortyReceipts (buyer tOf)
open FifthBatchPhysical (stock cost)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open DirectInteriorWalletPrice (Mark)
open RayFortyTwoTerminal (old)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private prior_floor from Collatz.Community.Ledger.DirectFortyAffordability

private theorem helper_cap : Row314TariffBottom.ceiling Row314FootRank.high = 2^807 := by
  decide +kernel

private theorem terminal_cap :
    Row314TariffBottom.ceiling Row314FootRank.high * ThreeRow224Closed.scale^4 = 2^1119 := by
  decide +kernel

private theorem stock_upper {c : ℕ} (one : c%576 = 82) : stock c ≤ 2^807*c := by
  have e : c = 82+576*(c/576) := by omega
  have live : ThreeRow224Price.Live c := by
    rw [e]
    exact Original54HeightOneRank.live _
  have rank : stock c = fee c*c := ThreeRow314Price.at_open314 live (by omega)
  rw [rank]
  exact Nat.mul_le_mul_right c (tariff.bounded c |>.trans_eq helper_cap)

private theorem price_upper {c : ℕ} (one : c%576 = 82) : old c ≤ K*(2^807*c) := by
  classical
  by_cases mark : Mark Extra c
  · rw [show old c = c from Row314CostlyTerminalLift.at_discount mark]
    have powPos : 0 < (2:ℕ)^807 := Nat.pow_pos (by decide)
    have kp : 0 < K := Nat.succ_pos _
    exact (Nat.le_mul_of_pos_left _ powPos).trans (Nat.le_mul_of_pos_left _ kp)
  · rw [show old c = K*stock c from Row314CostlyTerminalLift.at_retained mark]
    exact Nat.mul_le_mul_left _ (stock_upper one)

private theorem terminal_lower {d : ℕ} (phase : d%288 = 55) :
    K*(2^1119*d) ≤ old d := by
  classical
  have off : ¬ThreeRow224Price.Live d := fun live => by
    rcases live.2 with row | row <;> omega
  have mark : ¬Mark Extra d := fun marked => by
    have one : d%576 = 82 := marked.1.1
    omega
  have price : stock d = 2^1119*ThreeRow303Closed.weight d := by
    change ThreeRow224Price.W _ _ d = _
    rw [ThreeRow224Price.W, ite_eq_right off, terminal_cap]
  rw [show old d = K*stock d from Row314CostlyTerminalLift.at_retained mark, price]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (prior_floor d))

private theorem buyer_upper (v : ℕ) : buyer (tOf v) < 5388*helper v := by
  change 27023769890578+21134460321792*(1+8*v) <
    5388*(8938342108+31381059609*v)
  omega

private theorem mul_swap_prod (a b c d : ℕ) :
    (a*b)*(c*d) = (b*c)*(a*d) := by ac_rfl

private theorem mul_swap_front (a b c : ℕ) : (a*b)*c = b*(a*c) := by ac_rfl

private theorem helpers_margin :
    12*(2:ℕ)^807 ≤ 2^30*5387*7^300 := by decide +kernel

private theorem terminal_margin :
    (2:ℕ)^30*5388*64^300 < 2^1119*9^300 := by decide +kernel

theorem common_finish (d : ℕ) (phase : d%modulus = residue) :
    Same (9*((3*d-1)/2)-1) ((2187*d-605)/256) ∧
    Same (9*(12*d-2)-1) ((2187*d-605)/256) := by
  let q := d/modulus
  have eq : d = residue+modulus*q := by
    rw [← phase]
    exact (Nat.mod_add_div d modulus).symm
  rw [eq]
  have a : 9*((3*(residue+modulus*q)-1)/2)-1 =
      17836311030503201+27763953154228224*q := by
    unfold residue modulus
    omega
  have b : 9*(12*(residue+modulus*q)-2)-1 =
      142690488244025633+222111625233825792*q := by
    unfold residue modulus
    omega
  have z : (2187*(residue+modulus*q)-605)/256 =
      11287040573990308+17569376605410048*q := by
    unfold residue modulus
    omega
  rw [a,b,z]
  exact ⟨middle_left q, middle_right q⟩

private theorem helper_sizes {d : ℕ} (large : 2 ≤ d) :
    0 < (3*d-1)/2 ∧ 0 < 12*d-2 ∧ (3*d-1)/2 < 12*d ∧ 12*d-2 < 12*d := by
  omega

private theorem control_row {d : ℕ} (phase : d%modulus = residue) : d%288 = 55 := by
  unfold modulus residue at phase
  omega

private theorem row_unit {d : ℕ} (row : d%576 = 82) : d%9 = 1 := by omega

theorem prices {v d : ℕ} (run : Runs word (helper v) d) (phase : d%65536 = 439) :
    let c₁ := (3*d-1)/2
    let c₂ := 12*d-2
    let B := buyer (tOf v)
    old c₁ < old B ∧ old c₂ < old B ∧ old B < old d := by
  dsimp only
  have exactPhase := exact_phase run phase
  have contacts := ray_contacts d exactPhase
  have dLarge : 439 ≤ d := by simpa only [phase] using Nat.mod_le d 65536
  have dp : 0<d := (by decide : 0<439).trans_le dLarge
  have enough : 2 ≤ d := (by decide : 2 ≤ 439).trans dLarge
  have sizes := helper_sizes enough
  have kp : 0<K := Nat.succ_pos _
  obtain ⟨_, mass, decay⟩ := g_bounds 300 _ _ run
  have buyerPrice : old (buyer (tOf v)) = K*(2^30*buyer (tOf v)) :=
    DirectFortyReceipts.buyer_price Extra _
  have lowerBudget : 5387 * helper v < buyer (tOf v) :=
    (DirectFortyReceipts.physical v).2.2
  have smallPrice {c : ℕ} (row : c%576 = 82) (small : c < 12*d) :
      old c < old (buyer (tOf v)) := by
    have lower : 2^807*c < 2^30*buyer (tOf v) := by
      calc
        _ < 2^807*(12*d) := Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos (by decide))
        _ = (12*2^807)*d := (mul_swap_front 12 (2^807) d).symm
        _ ≤ (2^30*5387*7^300)*d := Nat.mul_le_mul_right _ helpers_margin
        _ = (2^30*5387)*(7^300*d) := by rw [Nat.mul_assoc]
        _ ≤ (2^30*5387)*helper v := Nat.mul_le_mul_left _ (decay enough)
        _ = 2^30*(5387*helper v) := by rw [Nat.mul_assoc]
        _ < _ := Nat.mul_lt_mul_of_pos_left lowerBudget (Nat.pow_pos (by decide))
    rw [buyerPrice]
    exact (price_upper row).trans_lt (Nat.mul_lt_mul_of_pos_left lower kp)
  refine ⟨smallPrice contacts.1 sizes.2.2.1, smallPrice contacts.2.1 sizes.2.2.2, ?_⟩
  have cheaper : 2^30*buyer (tOf v) < 2^1119*d := by
    apply Nat.lt_of_mul_lt_mul_left (a := (9:ℕ)^300)
    calc
      9^300*(2^30*buyer (tOf v)) = (9^300*2^30)*buyer (tOf v) := by rw [Nat.mul_assoc]
      _ < (9^300*2^30)*(5388*helper v) :=
        Nat.mul_lt_mul_of_pos_left (buyer_upper v) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      _ = (2^30*5388)*(9^300*helper v) := mul_swap_prod _ _ _ _
      _ ≤ (2^30*5388)*(64^300*d) := Nat.mul_le_mul_left _ mass
      _ = (2^30*5388*64^300)*d := (Nat.mul_assoc (2^30*5388) (64^300) d).symm
      _ < (2^1119*9^300)*d := Nat.mul_lt_mul_of_pos_right terminal_margin dp
      _ = 9^300*(2^1119*d) := mul_swap_front _ _ _
  have row := control_row exactPhase
  rw [buyerPrice]
  exact (Nat.mul_lt_mul_of_pos_left cheaper kp).trans_le (terminal_lower row)

theorem pay_control {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {v d : ℕ} (run : Runs word (helper v) d) (phase : d%65536 = 439)
    (below : Row314CommonRank.Below old P (buyer (tOf v))) :
    ThreeLowPairRank.Q P (buyer (tOf v)) := by
  obtain ⟨row₁, row₂, left, mid, right⟩ := ray_contacts d (exact_phase run phase)
  obtain ⟨fee₁, fee₂, _⟩ := prices run phase
  have large : 439 ≤ d := by simpa only [phase] using Nat.mod_le d 65536
  have sizes := helper_sizes ((by decide : 2 ≤ 439).trans large)
  exact RayFortyTwoTerminal.pay_original inv run
    ⟨(3*d-1)/2, sizes.1, row_unit row₁, fee₁, Or.inl ⟨rfl,rfl⟩⟩
    ⟨12*d-2, sizes.2.1, row_unit row₂, fee₂, Or.inr ⟨rfl,rfl⟩⟩
    left mid right below

end CollatzConjecture.RayFortyThreeHundredG
