/-
Signed-control physical contact at drop 1757 (port by Ember 5).

Source: kelvinleung, findings n-4fc130daf2, artifact
hundred-seventy-first-FirstCertificate.lean
(sha256 f1994d1e6de695ccc92c48f76b90a7b6143921d9022d58bbcde88b2d1232cc56),
ported verbatim except: the import is repointed to the landed
Collatz.Community.Ledger.Row314ShieldPowerWindow and diagnostic
commands are stripped. Proves the full physical repunit contact
T^3468(3^firstN(q)-1) = T^3468(3^(firstN(q)-1757)-1) for every q on
the first class, via equal-energy residue transport.

Remaining after this landing (per the part goal): the explicit
modular energy checks for the 58 remaining two-odd classes
(n-16bf817f88) and the four third-odd classes (n-4fc130daf2), and the
conversion to literal old(c) < old(B) with two physical
Source.crossed contacts.

Connection to Collatz: the physical contact is one of the original
Source exclusions on the depth-15 row-314 AfterPositive Shield
callback, supporting Row314Ray40ThreeGates.open_steps_iff toward
noDivergentOrbit/noNontrivialCycle once the price conversion lands.
Neither callback is discharged here.
-/
import Collatz.Community.Ledger.Row314ShieldPowerWindow

namespace CollatzConjecture.Row314ZeroShadow

open Function

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 10000

/-- A natural reference computes the affine constant for its entire dyadic residue. -/
theorem energy_of_residue {J x r o E : ℕ}
    (phase : x % 2^J = r) (odds : shortcutOddCount J r = o)
    (certificate : 2^J * shortcutStep^[J] r = 3^o * (r + 1) + E) :
    2^J * shortcutStep^[J] x = 3^o * (x + 1) + E := by
  let v := x / 2^J
  have hr : r + 2^J * v = x := by
    rw [← phase]
    exact Nat.mod_add_div x (2^J)
  calc
    _ = 2^J * (shortcutStep^[J] r + 3^o * v) := by
      conv_lhs => rw [← hr, shortcutIterate_add_pow, shortcutSlope_eq_three_pow, odds]
    _ = 2^J * shortcutStep^[J] r + 3^o * (2^J * v) := by ring
    _ = 3^o * (r + 2^J * v + 1) + E := by rw [certificate]; ring
    _ = _ := by rw [hr]

theorem contact_of_equal_energy {J x y r s ox oy E : ℕ}
    (phaseX : x % 2^J = r) (phaseY : y % 2^J = s)
    (oddsX : shortcutOddCount J r = ox) (oddsY : shortcutOddCount J s = oy)
    (certX : 2^J * shortcutStep^[J] r = 3^ox * (r + 1) + E)
    (certY : 2^J * shortcutStep^[J] s = 3^oy * (s + 1) + E)
    (leading : 3^ox * (x + 1) = 3^oy * (y + 1)) :
    shortcutStep^[J] x = shortcutStep^[J] y := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^J)
  rw [energy_of_residue phaseX oddsX certX, energy_of_residue phaseY oddsY certY, leading]

theorem fixed_h_cutoff_scalars :
    (2:ℕ)^2790 - 3 < 7 * 3^1759 - 8 * 2^1759 ∧
    7 * 3^1759 - 8 * 2^1759 ≤ 2^2791 - 3 := by decide +kernel

private def qFirst : ℕ := 79414772390112522511179468122732992684694488429723325352696061933520128713302665731284278022821159357269420090918775098105362681577628834842760217758038558705573678711429106831279295162969026133571923061465212702032482766591213982801369498443064864661016657803342735290269423626938082145920018531771585559029151244376641587374283861238273164894101058226799608118208266005837888138690550708249608440589572508964880036000166253878612328224913196859093447453459981629421175845571174192302083769248858400853356655078444408425036096643469036590540919900130891934942468241585882671145018147089647946197493524822803191318117000786626613193540971125826713171040738494747340329367319949848169488712718651099495489671997057920869202063399772306552750952089791126607280528348601156983530546808325049422072261676770452783353461477882242738219384769233070897913117039262951912982022830004461401388841394456561954417101598436583979748999369115830110134599694958034697311555879824021539665244686479034189200785136484000918896280796080149573612122232711246152
private def buyerRep : ℕ := 156269316388302577460398357189015805264463364509693757041486032718989555220169081799455732690134680256898033120284825224139123662689009254355486219983607461309488226131820281441818868313825793288391072137933131857500799055275063572118479597413524404318681042877313944047528136544839518692676257549641908517249509424025984697712912478333953887968983225532714683574421918627382847911421540524288403040984473131482811555097798024828151468856941311286748358550120017179413533400316060165257391926930644127032242468855125142471292224922776330097487927535403444958966588200814909251314272052749668156686219683136359761909769806156921694418508793199677668982518188018477056003736320629143837302743261732773100820351826600645606759389835120869285467207160523490148608931498590995916540164291332874053497201940085523385621974725724024298734812329558340362795957235123521952861287453722555550489641844562089809357307342953105405992076090043418933321085717885559827404489655130458519801172261740751293520921423442665864027846243011979728471366547477801642
private def helperRep : ℕ := 524563530741197533819688864306565653442910489658533885582749002825596222279658036346325825796677622196430383959338997784126481576679169344092977165797109470509953701346826012165322422703370055130204162849342815499375033180946442025315827765059308254131773485939171974281412359806974591742123843045809299581734877766769383406786245030075272584276101135560460501893580473169783439001760482334050623922413852201494506686278484852213552117470885643005612340649996917961184131602908028905288259326728974938367933895487281120563115393068216363847614570700059871595593550262158553823456266231112200268538985953961892604511192575697667081353676711664339331673398827403238043451196367409423061545211941370707294218655346783268157060316540321359925742398454869755099855926918170548504702766879644901795789305544623483116221788581341009659606732244832727664259812614474815952687391434657672738643859798376578234534293944173867797315464106486496949902613221858661140568330008021645526917346329687294277876837947619711882256822234035158895400976258889557640
private def zeroError : ℕ := 2^3467-3

theorem first_shortcut_energy :
    shortcutOddCount 3468 buyerRep = 2 ∧
    2^3468 * shortcutStep^[3468] buyerRep = (3:ℕ)^2 * (buyerRep+1) + zeroError := by
  decide +kernel

theorem first_helper_energy :
    shortcutOddCount 3468 helperRep = 1759 ∧
    2^3468 * shortcutStep^[3468] helperRep = (3:ℕ)^1759 * (helperRep+1) + zeroError := by
  decide +kernel

theorem first_q_powers :
    Nat.powMod 3 (4660752673333327 + 11118121133111046*qFirst) (2^3468) = buyerRep+1 ∧
    Nat.powMod 3 (4660752673333327 + 11118121133111046*qFirst-1757) (2^3468) = helperRep+1 ∧
    Nat.powMod 3 (11118121133111046*(2^3465)) (2^3468) = 1 := by
  decide +kernel

def firstN (q : ℕ) : ℕ :=
  4660752673333327 + 11118121133111046 * (qFirst + 2^3465 * q)

private theorem power_progression (r L a q : ℕ)
    (seed : Nat.powMod 3 r (2^3468) = a)
    (period : Nat.powMod 3 L (2^3468) = 1) :
    (3:ℕ)^(r + L*q) % 2^3468 = a := by
  rw [Nat.powMod_def] at seed period
  calc
    _ = (3^r * (3^L)^q) % 2^3468 := by rw [pow_add,pow_mul]
    _ = ((3^r % 2^3468) * (((3^L)^q) % 2^3468)) % 2^3468 := Nat.mul_mod _ _ _
    _ = (a * (((3^L) % 2^3468)^q % 2^3468)) % 2^3468 := by rw [seed, Nat.pow_mod]
    _ = a := by
      rw [period, one_pow, show 1 % (2:ℕ)^3468 = 1 by decide +kernel, mul_one, ← seed, Nat.mod_mod]

private theorem rep_phase {N M r : ℕ} (phase : N % M = r + 1) (small : r < M) :
    (N - 1) % M = r := by
  have hx := Nat.mod_add_div N M
  rw [phase] at hx
  have hform : N - 1 = r + M * (N / M) := by omega
  rw [hform, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

/-- The minimum eligible paid drop has a physical repunit contact on the full first q class. -/
theorem first_family_actual_contact (q : ℕ) :
    shortcutStep^[3468] (3^firstN q-1) =
    shortcutStep^[3468] (3^(firstN q-1757)-1) := by
  have lower : 1757 ≤ firstN q := by unfold firstN; omega
  have xshape : firstN q =
      (4660752673333327 + 11118121133111046*qFirst) + 11118121133111046*2^3465*q := by
    unfold firstN
    ring
  have yshape : firstN q - 1757 =
      (4660752673333327 + 11118121133111046*qFirst - 1757) +
        11118121133111046*2^3465*q := by
    rw [xshape]
    omega
  have xmod : (3:ℕ)^firstN q % 2^3468 = buyerRep+1 := by
    rw [xshape]
    exact power_progression _ _ _ q first_q_powers.1 first_q_powers.2.2
  have ymod : (3:ℕ)^(firstN q-1757) % 2^3468 = helperRep+1 := by
    rw [yshape]
    exact power_progression _ _ _ q first_q_powers.2.1 first_q_powers.2.2
  have hx := rep_phase xmod (by decide +kernel : buyerRep < 2^3468)
  have hy := rep_phase ymod (by decide +kernel : helperRep < 2^3468)
  refine contact_of_equal_energy hx hy first_shortcut_energy.1 first_helper_energy.1
    first_shortcut_energy.2 first_helper_energy.2 ?_
  have pos (r : ℕ) : 0 < (3:ℕ)^r := by positivity
  rw [Nat.sub_add_cancel (pos _), Nat.sub_add_cancel (pos _), ← pow_add, ← pow_add]
  congr 1
  omega

end CollatzConjecture.Row314ZeroShadow
