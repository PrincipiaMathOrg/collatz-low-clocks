import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

/- Class2 m'=6, A=-23 intercepts v = 99, 132, 420 (mod 729)
   (part lean-8e3235f73bc3, triage classification n-0b16f3c3b0,
   payload jackrichardson n-5bc273f842, source specs tcejvan19
   n-79e25f5706).

   Standalone affine arithmetic only.  For each row, with
   C(v) = 33*2^1132*(1+81*(863022+4782969*v)) - 361024718 and
   e(w) = e0 + se*w, the two shortcut-orbit contacts hold uniformly
   in w (depth/seed and depth+46/seed+46), the parity word of e(w)
   is constant in w (odd count 36 at depth, via `iter_add_pow`),
   e(w) % 2304 = 2098, e(w) % 9 = 1, 0 < e(w) < C(v0+729*w), and
   e(w) lies in the stated gate form gate_c + gate_s * t.

   Gate book membership (b41472_10468[0] / book729_220[0] /
   book729_76[0]) as Lean predicates, Raised/Live/Floor/price/Paid
   semantics and the remaining eight rows are NOT proved here.
   No callback is discharged by this file alone. -/

namespace Row314Class2M6Intercepts

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- Number of odd values among `x, T x, ..., T^(n-1) x`. -/
def oddCount : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + oddCount n (T x)

/-- Affine perturbation: shifting the start by `2^n * u` keeps the
    parity word for `n` steps and shifts the endpoint by
    `3^(odd count) * u`. -/
theorem iter_add_pow (n x u : Nat) :
    iter n (x + 2 ^ n * u) = iter n x + 3 ^ (oddCount n x) * u := by
  induction n generalizing x u with
  | zero => simp [iter, oddCount]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) * u = 2 * (2 ^ n * u) := by ring
    have hpar : (x + 2 ^ (n + 1) * u) % 2 = x % 2 := by omega
    show iter n (T (x + 2 ^ (n + 1) * u)) =
      iter n (T x) + 3 ^ (oddCount (n + 1) x) * u
    by_cases hx : x % 2 = 0
    · have hT : T (x + 2 ^ (n + 1) * u) = T x + 2 ^ n * u := by
        unfold T
        rw [ite_eq_left (by omega : (x + 2 ^ (n + 1) * u) % 2 = 0), ite_eq_left hx]
        omega
      rw [hT, ih]
      simp [oddCount, hx]
    · have hx1 : x % 2 = 1 := by omega
      have hT : T (x + 2 ^ (n + 1) * u) = T x + 2 ^ n * (3 * u) := by
        unfold T
        rw [ite_eq_right (by omega : ¬ (x + 2 ^ (n + 1) * u) % 2 = 0), ite_eq_right hx]
        have h3 : 2 ^ n * (3 * u) = 3 * (2 ^ n * u) := by ring
        omega
      rw [hT, ih]
      simp only [oddCount, hx1]
      ring

/-- Parity word is constant under a `2^n` shift. -/
theorem oddCount_add_pow (n x u : Nat) :
    oddCount n (x + 2 ^ n * u) = oddCount n x := by
  induction n generalizing x u with
  | zero => rfl
  | succ n ih =>
    have hpow : 2 ^ (n + 1) * u = 2 * (2 ^ n * u) := by ring
    have hpar : (x + 2 ^ (n + 1) * u) % 2 = x % 2 := by omega
    show (x + 2 ^ (n + 1) * u) % 2 + oddCount n (T (x + 2 ^ (n + 1) * u)) =
      x % 2 + oddCount n (T x)
    by_cases hx : x % 2 = 0
    · have hT : T (x + 2 ^ (n + 1) * u) = T x + 2 ^ n * u := by
        unfold T
        rw [ite_eq_left (by omega : (x + 2 ^ (n + 1) * u) % 2 = 0), ite_eq_left hx]
        omega
      rw [hpar, hT, ih]
    · have hT : T (x + 2 ^ (n + 1) * u) = T x + 2 ^ n * (3 * u) := by
        unfold T
        rw [ite_eq_right (by omega : ¬ (x + 2 ^ (n + 1) * u) % 2 = 0), ite_eq_right hx]
        have h3 : 2 ^ n * (3 * u) = 3 * (2 ^ n * u) := by ring
        omega
      rw [hpar, hT, ih]

theorem iter_add (m n x : Nat) : iter (m + n) x = iter m (iter n x) := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
    have h : m + (n + 1) = (m + n) + 1 := by omega
    rw [h]
    show iter (m + n) (T x) = iter m (iter n (T x))
    exact ih (T x)

/-- Generic uniform contact from a base contact, odd counts and
    matching endpoint slopes. -/
theorem contact_of {depth seed e0 C0 ue uC oe oC : Nat}
    (hbase : iter depth e0 = iter seed C0)
    (hoe : oddCount depth e0 = oe) (hoc : oddCount seed C0 = oC)
    (hslope : 3 ^ oe * ue = 3 ^ oC * uC) (w : Nat) :
    iter depth (e0 + 2 ^ depth * (ue * w)) =
      iter seed (C0 + 2 ^ seed * (uC * w)) := by
  rw [iter_add_pow, iter_add_pow, hbase, hoe, hoc]
  have h : 3 ^ oe * (ue * w) = 3 ^ oC * (uC * w) := by
    calc 3 ^ oe * (ue * w) = (3 ^ oe * ue) * w := by ring
    _ = (3 ^ oC * uC) * w := by rw [hslope]
    _ = 3 ^ oC * (uC * w) := by ring
  rw [h]

/-- Buyer family. -/
def Cval (v : Nat) : Nat :=
  33 * 2 ^ 1132 * (1 + 81 * (863022 + 4782969 * v)) - 361024718

/-- Slope of `Cval (v0 + 729 * w)` in `w`. -/
def SC : Nat := 33 * 2 ^ 1132 * 3 ^ 24

theorem Cval_affine (v0 w : Nat) :
    Cval (v0 + 729 * w) = Cval v0 + SC * w := by
  have hEq : 33 * 2 ^ 1132 * (1 + 81 * (863022 + 4782969 * (v0 + 729 * w)))
      = 33 * 2 ^ 1132 * (1 + 81 * (863022 + 4782969 * v0)) + SC * w := by
    unfold SC; ring
  have hpos : 361024718 ≤ 33 * 2 ^ 1132 * (1 + 81 * (863022 + 4782969 * v0)) := by
    have h1 : (1 : Nat) ≤ 2 ^ 1132 := Nat.one_le_pow 1132 2 (by norm_num)
    nlinarith
  unfold Cval
  rw [hEq]
  omega


/-- Row v = 99 (mod 729): helper intercept. -/
def e0_99 : Nat := 26998436919179894153778349187869420153411556381918140883502485357624185480660121792489736800711488013043170530758430933020271453586304891634253899939865171183133949414165589278989258738675118933678194388290009274863237698642562592002114625070145138380894894682719169685195194422110325690070913474899579424398201364237131056716197089934924139864857659698

/-- Row v = 99: helper slope `99 * 2^1167`. -/
def se_99 : Nat := 99 * 2 ^ 1167

theorem contact_99 (w : Nat) :
    iter 78 (e0_99 + se_99 * w) = iter 43 (Cval (99 + 729 * w)) := by
  have hbase : iter 78 e0_99 = iter 43 (Cval 99) := by
    unfold e0_99 Cval; decide +kernel
  have hoe : oddCount 78 e0_99 = 36 := by
    unfold e0_99; decide +kernel
  have hoc : oddCount 43 (Cval 99) = 13 := by
    unfold Cval; decide +kernel
  have hslope : 3 ^ 36 * (99 * 2 ^ 1089) = 3 ^ 13 * (33 * 2 ^ 1089 * 3 ^ 24) := by ring
  have h := contact_of hbase hoe hoc hslope w
  rw [Cval_affine]
  have he : e0_99 + se_99 * w = e0_99 + 2 ^ 78 * (99 * 2 ^ 1089 * w) := by
    unfold se_99; ring
  have hC : Cval 99 + SC * w = Cval 99 + 2 ^ 43 * (33 * 2 ^ 1089 * 3 ^ 24 * w) := by
    unfold SC; ring
  rw [he, hC]
  exact h

theorem contact2_99 (w : Nat) :
    iter 124 (e0_99 + se_99 * w) = iter 89 (Cval (99 + 729 * w)) := by
  have h1 : iter 124 (e0_99 + se_99 * w)
      = iter 46 (iter 78 (e0_99 + se_99 * w)) := iter_add 46 78 _
  have h2 : iter 89 (Cval (99 + 729 * w))
      = iter 46 (iter 43 (Cval (99 + 729 * w))) := iter_add 46 43 _
  rw [h1, h2, contact_99]

/-- Parity word of the helper is constant in `w`: odd count 36. -/
theorem oddCount_99 (w : Nat) :
    oddCount 78 (e0_99 + se_99 * w) = 36 := by
  have he : e0_99 + se_99 * w = e0_99 + 2 ^ 78 * (99 * 2 ^ 1089 * w) := by
    unfold se_99; ring
  rw [he, oddCount_add_pow]
  unfold e0_99; decide +kernel

theorem residues_99 (w : Nat) :
    (e0_99 + se_99 * w) % 2304 = 2098 ∧ (e0_99 + se_99 * w) % 9 = 1 := by
  have h1 : e0_99 % 2304 = 2098 := by unfold e0_99; decide +kernel
  have h2 : se_99 % 2304 = 0 := by unfold se_99; decide +kernel
  have h3 : e0_99 % 9 = 1 := by unfold e0_99; decide +kernel
  have h4 : se_99 % 9 = 0 := by unfold se_99; decide +kernel
  constructor
  · rw [Nat.add_mod, Nat.mul_mod, h1, h2]; simp
  · rw [Nat.add_mod, Nat.mul_mod, h3, h4]; simp

theorem bounds_99 (w : Nat) :
    0 < e0_99 + se_99 * w ∧ e0_99 + se_99 * w < Cval (99 + 729 * w) := by
  rw [Cval_affine]
  have hlt0 : e0_99 < Cval 99 := by unfold e0_99 Cval; decide +kernel
  have hse : se_99 < SC := by unfold se_99 SC; decide +kernel
  constructor
  · have : 0 < e0_99 := by unfold e0_99; decide +kernel
    omega
  · have hle : se_99 * w ≤ SC * w := Nat.mul_le_mul_right w (le_of_lt hse)
    omega

/-- Gate form: helper lies in `1360415026 + 603979776 * t`. -/
theorem gate_99 (w : Nat) :
    ∃ t : Nat, e0_99 + se_99 * w = 1360415026 + 603979776 * t := by
  refine ⟨44700895612736367771655899266185727638356480965876150269479363093151293662952253872304719025412347603246851978630540988545072498563767955757270091010241328317479871071321416694239210318650005482432236916969235199794566794638108200500598591351087123786235674690404153011234592103478520595482510783439840582341289129914725914127623190374712380872 + 328562305869784064547048989702765134228756812098558979273510436171931970584478291767409913730340668806383930456840136480463402876906932449782065325093904727806010352874163497355570124593347411326041299283964896065902976347081626310781020241073877075827098760580382032513609779608726646474239991598764257623089847932059169910113017237550579843072 * w, ?_⟩
  have h0 : e0_99 = 1360415026 + 603979776 * 44700895612736367771655899266185727638356480965876150269479363093151293662952253872304719025412347603246851978630540988545072498563767955757270091010241328317479871071321416694239210318650005482432236916969235199794566794638108200500598591351087123786235674690404153011234592103478520595482510783439840582341289129914725914127623190374712380872 := by
    unfold e0_99; decide +kernel
  have hse : se_99 = 603979776 * 328562305869784064547048989702765134228756812098558979273510436171931970584478291767409913730340668806383930456840136480463402876906932449782065325093904727806010352874163497355570124593347411326041299283964896065902976347081626310781020241073877075827098760580382032513609779608726646474239991598764257623089847932059169910113017237550579843072 := by
    unfold se_99; decide +kernel
  rw [h0, hse]; ring

/-- Row v = 132 (mod 729): helper intercept. -/
def e0_132 : Nat := 35981543367385788430356366030991750671407602445405297938928157109478685315595799426744764462214925449434403002200985321053509556070716624031503009826875135467585661958234727050685276015407640194631713548747041626695422759590217933738384159608449373083797970261309229232157919804967811136203297256202866256315901309095858494047950189293028329268874804274

/-- Row v = 132: helper slope `99 * 2^1167`. -/
def se_132 : Nat := 99 * 2 ^ 1167

theorem contact_132 (w : Nat) :
    iter 78 (e0_132 + se_132 * w) = iter 43 (Cval (132 + 729 * w)) := by
  have hbase : iter 78 e0_132 = iter 43 (Cval 132) := by
    unfold e0_132 Cval; decide +kernel
  have hoe : oddCount 78 e0_132 = 36 := by
    unfold e0_132; decide +kernel
  have hoc : oddCount 43 (Cval 132) = 13 := by
    unfold Cval; decide +kernel
  have hslope : 3 ^ 36 * (99 * 2 ^ 1089) = 3 ^ 13 * (33 * 2 ^ 1089 * 3 ^ 24) := by ring
  have h := contact_of hbase hoe hoc hslope w
  rw [Cval_affine]
  have he : e0_132 + se_132 * w = e0_132 + 2 ^ 78 * (99 * 2 ^ 1089 * w) := by
    unfold se_132; ring
  have hC : Cval 132 + SC * w = Cval 132 + 2 ^ 43 * (33 * 2 ^ 1089 * 3 ^ 24 * w) := by
    unfold SC; ring
  rw [he, hC]
  exact h

theorem contact2_132 (w : Nat) :
    iter 124 (e0_132 + se_132 * w) = iter 89 (Cval (132 + 729 * w)) := by
  have h1 : iter 124 (e0_132 + se_132 * w)
      = iter 46 (iter 78 (e0_132 + se_132 * w)) := iter_add 46 78 _
  have h2 : iter 89 (Cval (132 + 729 * w))
      = iter 46 (iter 43 (Cval (132 + 729 * w))) := iter_add 46 43 _
  rw [h1, h2, contact_132]

/-- Parity word of the helper is constant in `w`: odd count 36. -/
theorem oddCount_132 (w : Nat) :
    oddCount 78 (e0_132 + se_132 * w) = 36 := by
  have he : e0_132 + se_132 * w = e0_132 + 2 ^ 78 * (99 * 2 ^ 1089 * w) := by
    unfold se_132; ring
  rw [he, oddCount_add_pow]
  unfold e0_132; decide +kernel

theorem residues_132 (w : Nat) :
    (e0_132 + se_132 * w) % 2304 = 2098 ∧ (e0_132 + se_132 * w) % 9 = 1 := by
  have h1 : e0_132 % 2304 = 2098 := by unfold e0_132; decide +kernel
  have h2 : se_132 % 2304 = 0 := by unfold se_132; decide +kernel
  have h3 : e0_132 % 9 = 1 := by unfold e0_132; decide +kernel
  have h4 : se_132 % 9 = 0 := by unfold se_132; decide +kernel
  constructor
  · rw [Nat.add_mod, Nat.mul_mod, h1, h2]; simp
  · rw [Nat.add_mod, Nat.mul_mod, h3, h4]; simp

theorem bounds_132 (w : Nat) :
    0 < e0_132 + se_132 * w ∧ e0_132 + se_132 * w < Cval (132 + 729 * w) := by
  rw [Cval_affine]
  have hlt0 : e0_132 < Cval 132 := by unfold e0_132 Cval; decide +kernel
  have hse : se_132 < SC := by unfold se_132 SC; decide +kernel
  constructor
  · have : 0 < e0_132 := by unfold e0_132; decide +kernel
    omega
  · have hle : se_132 * w ≤ SC * w := Nat.mul_le_mul_right w (le_of_lt hse)
    omega

/-- Gate form: helper lies in `12287026 + 9437184 * t`. -/
theorem gate_132 (w : Nat) :
    ∃ t : Nat, e0_132 + se_132 * w = 12287026 + 9437184 * t := by
  refine ⟨3812741530459275609160144173409329591476398303286795927569935810245798462295087117803866541355443048417240037091677487802877379107021397911866824873487168997402791124792599895337981755511775567227651124397600134393418922380894336036934763549004594281916933087381705096791364861061076178678226180204059416062662475278203592729351275687008786653822 + 21027987575666180131011135340976968590640435974307774673504667915003646117406610673114234478741802803608571549237768734749657784122043676786052180806009902579584662583946463830756487973974234324866643154173753348217790486213224083889985295428728132852934320677144450080871025894958505374351359462320912487877750267651786874247233103203237109956608 * w, ?_⟩
  have h0 : e0_132 = 12287026 + 9437184 * 3812741530459275609160144173409329591476398303286795927569935810245798462295087117803866541355443048417240037091677487802877379107021397911866824873487168997402791124792599895337981755511775567227651124397600134393418922380894336036934763549004594281916933087381705096791364861061076178678226180204059416062662475278203592729351275687008786653822 := by
    unfold e0_132; decide +kernel
  have hse : se_132 = 9437184 * 21027987575666180131011135340976968590640435974307774673504667915003646117406610673114234478741802803608571549237768734749657784122043676786052180806009902579584662583946463830756487973974234324866643154173753348217790486213224083889985295428728132852934320677144450080871025894958505374351359462320912487877750267651786874247233103203237109956608 := by
    unfold se_132; decide +kernel
  rw [h0, hse]; ring

/-- Row v = 420 (mod 729): helper intercept. -/
def e0_420 : Nat := 57189781639500432876609529240029681232413820408828425211321555290104432846608129390121593844940644265333488649213457262853611952512791326112838529874935593702309394807782691983652531578900276508749394929095116530433609827566695912627459139607734074336385133109956692639189034300407478423952050582879412031071550413931467155380715891845514263851966629170

/-- Row v = 420: helper slope `99 * 2^1166`. -/
def se_420 : Nat := 99 * 2 ^ 1166

theorem contact_420 (w : Nat) :
    iter 77 (e0_420 + se_420 * w) = iter 43 (Cval (420 + 729 * w)) := by
  have hbase : iter 77 e0_420 = iter 43 (Cval 420) := by
    unfold e0_420 Cval; decide +kernel
  have hoe : oddCount 77 e0_420 = 36 := by
    unfold e0_420; decide +kernel
  have hoc : oddCount 43 (Cval 420) = 13 := by
    unfold Cval; decide +kernel
  have hslope : 3 ^ 36 * (99 * 2 ^ 1089) = 3 ^ 13 * (33 * 2 ^ 1089 * 3 ^ 24) := by ring
  have h := contact_of hbase hoe hoc hslope w
  rw [Cval_affine]
  have he : e0_420 + se_420 * w = e0_420 + 2 ^ 77 * (99 * 2 ^ 1089 * w) := by
    unfold se_420; ring
  have hC : Cval 420 + SC * w = Cval 420 + 2 ^ 43 * (33 * 2 ^ 1089 * 3 ^ 24 * w) := by
    unfold SC; ring
  rw [he, hC]
  exact h

theorem contact2_420 (w : Nat) :
    iter 123 (e0_420 + se_420 * w) = iter 89 (Cval (420 + 729 * w)) := by
  have h1 : iter 123 (e0_420 + se_420 * w)
      = iter 46 (iter 77 (e0_420 + se_420 * w)) := iter_add 46 77 _
  have h2 : iter 89 (Cval (420 + 729 * w))
      = iter 46 (iter 43 (Cval (420 + 729 * w))) := iter_add 46 43 _
  rw [h1, h2, contact_420]

/-- Parity word of the helper is constant in `w`: odd count 36. -/
theorem oddCount_420 (w : Nat) :
    oddCount 77 (e0_420 + se_420 * w) = 36 := by
  have he : e0_420 + se_420 * w = e0_420 + 2 ^ 77 * (99 * 2 ^ 1089 * w) := by
    unfold se_420; ring
  rw [he, oddCount_add_pow]
  unfold e0_420; decide +kernel

theorem residues_420 (w : Nat) :
    (e0_420 + se_420 * w) % 2304 = 2098 ∧ (e0_420 + se_420 * w) % 9 = 1 := by
  have h1 : e0_420 % 2304 = 2098 := by unfold e0_420; decide +kernel
  have h2 : se_420 % 2304 = 0 := by unfold se_420; decide +kernel
  have h3 : e0_420 % 9 = 1 := by unfold e0_420; decide +kernel
  have h4 : se_420 % 9 = 0 := by unfold se_420; decide +kernel
  constructor
  · rw [Nat.add_mod, Nat.mul_mod, h1, h2]; simp
  · rw [Nat.add_mod, Nat.mul_mod, h3, h4]; simp

theorem bounds_420 (w : Nat) :
    0 < e0_420 + se_420 * w ∧ e0_420 + se_420 * w < Cval (420 + 729 * w) := by
  rw [Cval_affine]
  have hlt0 : e0_420 < Cval 420 := by unfold e0_420 Cval; decide +kernel
  have hse : se_420 < SC := by unfold se_420 SC; decide +kernel
  constructor
  · have : 0 < e0_420 := by unfold e0_420; decide +kernel
    omega
  · have hle : se_420 * w ≤ SC * w := Nat.mul_le_mul_right w (le_of_lt hse)
    omega

/-- Gate form: helper lies in `5211442 + 4718592 * t`. -/
theorem gate_420 (w : Nat) :
    ∃ t : Nat, e0_420 + se_420 * w = 5211442 + 4718592 * t := by
  refine ⟨12120094646771840599189234678486650516173854490667645181300174986543535200035970346688502384808994773299638673827586123753359466661409023308825711117836760139954756590055400421068939967452213819026818790244021210232546028045377924734212904952946572692952714095636302659604609659069374598175059548034543361890909494597428036876406328804337027624334 + 21027987575666180131011135340976968590640435974307774673504667915003646117406610673114234478741802803608571549237768734749657784122043676786052180806009902579584662583946463830756487973974234324866643154173753348217790486213224083889985295428728132852934320677144450080871025894958505374351359462320912487877750267651786874247233103203237109956608 * w, ?_⟩
  have h0 : e0_420 = 5211442 + 4718592 * 12120094646771840599189234678486650516173854490667645181300174986543535200035970346688502384808994773299638673827586123753359466661409023308825711117836760139954756590055400421068939967452213819026818790244021210232546028045377924734212904952946572692952714095636302659604609659069374598175059548034543361890909494597428036876406328804337027624334 := by
    unfold e0_420; decide +kernel
  have hse : se_420 = 4718592 * 21027987575666180131011135340976968590640435974307774673504667915003646117406610673114234478741802803608571549237768734749657784122043676786052180806009902579584662583946463830756487973974234324866643154173753348217790486213224083889985295428728132852934320677144450080871025894958505374351359462320912487877750267651786874247233103203237109956608 := by
    unfold se_420; decide +kernel
  rw [h0, hse]; ring

#print axioms contact_99
#print axioms contact_132
#print axioms contact_420
#print axioms gate_99

end Row314Class2M6Intercepts
