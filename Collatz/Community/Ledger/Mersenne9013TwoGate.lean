import Collatz.Community.Ledger.Mersenne9013Transfer
import Collatz.Community.Ledger.Mersenne9013OriginalRequests
import Collatz.Ledger.MixedResiduesMore

/-! A two-comparison certificate in the original sparse rank on one row-9013 cylinder. -/
namespace CollatzConjecture.Mersenne9013TwoGate

open Function

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def param (z : ℕ) : ℕ := 454916708749 + 3^25 * z
def exponent (z : ℕ) : ℕ := 1238169 + 3188646 * param z + 1
abbrev X (z : ℕ) : ℕ := Mersenne9013Transfer.X (param z)
def seed : ℕ := 370440222898170987433227292930495323863179423095017439232
def stride : ℕ := 2^128 * 3^39

theorem X_power (z : ℕ) : X z = 2 ^ exponent z := rfl

private theorem residue_of_fast (t m r : ℕ)
    (h : Nat.powMod 2 (1238169 + 3188646 * t + 1) m = r) :
    Mersenne9013Transfer.X t % m = r := by
  unfold Mersenne9013Transfer.X
  rw [← Nat.powMod_def, h]

private theorem representative_mod :
    Mersenne9013Transfer.X 454916708749 % 3^39 = 934298335517210341 :=
  residue_of_fast 454916708749 (3^39) 934298335517210341 (by decide +kernel)

private theorem fast_period (e m : ℕ) (h : Nat.powMod 2 e m = 1) :
    (2:ℕ)^e % m = 1 := by rw [← Nat.powMod_def, h]

private theorem period : (2:ℕ)^(3188646*3^25) % 3^39 = 1 :=
  fast_period (3188646*3^25) (3^39) (by decide +kernel)

private theorem shift_residue (t z : ℕ) :
    Mersenne9013Transfer.X (t+3^25*z) % 3^39 =
      Mersenne9013Transfer.X t % 3^39 := by
  unfold Mersenne9013Transfer.X
  have e : 1238169+3188646*(t+3^25*z)+1 =
      (1238169+3188646*t+1)+(3188646*3^25)*z := by ring
  rw [e,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod _ z _,period,one_pow]
  omega

theorem X_coordinates (z : ℕ) : ∃ u, X z = seed + stride * u := by
  have h3 : X z % 3^39 = 934298335517210341 := by
    change Mersenne9013Transfer.X (454916708749 + 3^25 * z) % 3^39 = 934298335517210341
    exact (shift_residue 454916708749 z).trans representative_mod
  have hf : exponent z = 128 + (exponent z - 128) := by unfold exponent; omega
  have hd : 2^128 ∣ X z := by
    refine ⟨2 ^ (exponent z - 128), ?_⟩
    rw [X_power, ← pow_add, ← hf]
  have h2 : X z ≡ seed [MOD 2^128] := by
    change X z % 2^128 = seed % 2^128
    rw [Nat.mod_eq_zero_of_dvd hd, show seed % 2^128 = 0 by decide +kernel]
  have h3' : X z ≡ seed [MOD 3^39] := by
    change X z % 3^39 = seed % 3^39
    rw [h3, show seed % 3^39 = 934298335517210341 by decide +kernel]
  have h : X z ≡ seed [MOD 2^128 * 3^39] := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide +kernel : Nat.Coprime (2^128) (3^39))).mp ⟨h2,h3'⟩
  change X z % stride = seed % stride at h
  rw [show seed % stride = seed by decide +kernel] at h
  refine ⟨X z / stride, ?_⟩
  rw [← h]
  exact (Nat.mod_add_div (X z) stride).symm

def B (z : ℕ) : ℕ := 144 * X z - 134

theorem B_coordinates {z u : ℕ} (hx : X z = seed + stride * u) :
    B z = 53343392097336622190384730181991326636297836925682511249274 + 198577880574759821196645795113790974761332266490821018124288 * u := by
  unfold B
  rw [hx]
  unfold seed stride
  omega

def c1 (z : ℕ) : ℕ := (4194304 * X z - 7176802) / 177147

theorem c1_coordinates {z u : ℕ} (hx : X z = seed + stride * u) :
    c1 z = 8770901616525767669083501090323563248943695953107441985658 + 32650849247856198880511361445773297686751483649780994801664 * u := by
  unfold c1
  rw [hx]
  have hn : 4194304 * (seed + stride * u) - 7176802 = 177147 * (8770901616525767669083501090323563248943695953107441985658 + 32650849247856198880511361445773297686751483649780994801664 * u) := by
    unfold seed stride
    omega
  rw [hn, Nat.mul_div_cancel_left _ (by decide : 0 < 177147)]

def c2 (z : ℕ) : ℕ := (2251799813685248 * X z - 2121694522473350) / 22876792454961

theorem c2_coordinates {z u : ℕ} (hx : X z = seed + stride * u) :
    c2 z = 36463032417935411464526132234438993054005089671409982755226 + 135738493788884806795803050409297910475254389638729287335936 * u := by
  unfold c2
  rw [hx]
  have hn : 2251799813685248 * (seed + stride * u) - 2121694522473350 = 22876792454961 * (36463032417935411464526132234438993054005089671409982755226 + 135738493788884806795803050409297910475254389638729287335936 * u) := by
    unfold seed stride
    omega
  rw [hn, Nat.mul_div_cancel_left _ (by decide : 0 < 22876792454961)]

def n1 (z : ℕ) : ℕ := (268435456 * X z - 488190289) / 43046721

theorem n1_coordinates {z u : ℕ} (hx : X z = seed + stride * u) :
    n1 z = 2310031701471807122721580534076987851573648316867803650543 + 8599400624949780775114103426047288279638250837802401923072 * u := by
  unfold n1
  rw [hx]
  have hn : 268435456 * (seed + stride * u) - 488190289 = 43046721 * (2310031701471807122721580534076987851573648316867803650543 + 8599400624949780775114103426047288279638250837802401923072 * u) := by
    unfold seed stride
    omega
  rw [hn, Nat.mul_div_cancel_left _ (by decide : 0 < 43046721)]

def n2 (z : ℕ) : ℕ := (288230376151711744 * X z - 278005277556432841) / 16677181699666569

theorem n2_coordinates {z u : ℕ} (hx : X z = seed + stride * u) :
    n2 z = 6402288270913213535609526647473513183693623426530147863743 + 23833370651546303525189012966241608423638630828199381041152 * u := by
  unfold n2
  rw [hx]
  have hn : 288230376151711744 * (seed + stride * u) - 278005277556432841 = 16677181699666569 * (6402288270913213535609526647473513183693623426530147863743 + 23833370651546303525189012966241608423638630828199381041152 * u) := by
    unfold seed stride
    omega
  rw [hn, Nat.mul_div_cancel_left _ (by decide : 0 < 16677181699666569)]

theorem affine_transport (k b s q a v : ℕ)
    (hs : s = 2^k * q) (hb : shortcutStep^[k] b = a)
    (hv : shortcutSlope k b * q = v) (u : ℕ) :
    shortcutStep^[k] (b + s * u) = a + v * u := by
  rw [hs, Nat.mul_assoc, shortcutIterate_add_pow, hb, ← Nat.mul_assoc, hv]

private theorem upper_B {z u : ℕ} (hx : X z = seed + stride * u) :
    shortcutStep^[18] (9 * B z - 1) = 4005271860702044428151484085739651802758218094666324115446 + 14910157864963522188619915715121260666760646825175590895616 * u := by
  have hstart : 9 * B z - 1 = 480090528876029599713462571637921939726680532331142601243465 + 1787200925172838390769812156024118772851990398417389163118592 * u := by
    rw [B_coordinates hx]
    omega
  rw [hstart]
  exact affine_transport 18 480090528876029599713462571637921939726680532331142601243465 1787200925172838390769812156024118772851990398417389163118592 6817630482379296839789627670380091754348718255681568768 4005271860702044428151484085739651802758218094666324115446 14910157864963522188619915715121260666760646825175590895616 (by decide) (by decide +kernel)
    (by decide +kernel) u

private theorem upper_c1 {z u : ℕ} (hx : X z = seed + stride * u) :
    shortcutStep^[36] (9 * c1 z - 1) = 4005271860702044428151484085739651802758218094666324115446 + 14910157864963522188619915715121260666760646825175590895616 * u := by
  have hstart : 9 * c1 z - 1 = 78938114548731909021751509812912069240493263577966977870921 + 293857643230705789924602253011959679180763352848028953214976 * u := by
    rw [c1_coordinates hx]
    omega
  rw [hstart]
  exact affine_transport 36 78938114548731909021751509812912069240493263577966977870921 293857643230705789924602253011959679180763352848028953214976 4276191513500900908905929143831012758612099465216 4005271860702044428151484085739651802758218094666324115446 14910157864963522188619915715121260666760646825175590895616 (by decide) (by decide +kernel)
    (by decide +kernel) u

private theorem lower_c2 {z u : ℕ} (hx : X z = seed + stride * u) :
    shortcutStep^[47] (9 * c2 z - 1) = 53343392097336622190384730181991326636297836925682511249274 + 198577880574759821196645795113790974761332266490821018124288 * u := by
  have hstart : 9 * c2 z - 1 = 328167291761418703180735190109950937486045807042689844797033 + 1221646444099963261162227453683681194277289506748563586023424 * u := by
    rw [c2_coordinates hx]
    omega
  rw [hstart]
  exact affine_transport 47 328167291761418703180735190109950937486045807042689844797033 1221646444099963261162227453683681194277289506748563586023424 8680320065223861982149084707911023843090628608 53343392097336622190384730181991326636297836925682511249274 198577880574759821196645795113790974761332266490821018124288 (by decide) (by decide +kernel)
    (by decide +kernel) u

private theorem mid_c1 {z u : ℕ} (hx : X z = seed + stride * u) :
    shortcutStep^[31] (c1 z) = 6511644543131911888474698508543863114782450796592103426 + 24240463937348610985918676161351437348795442686867800064 * u := by
  rw [c1_coordinates hx]
  exact affine_transport 31 8770901616525767669083501090323563248943695953107441985658 32650849247856198880511361445773297686751483649780994801664 15204236492447647676109970289176934252843020320768 6511644543131911888474698508543863114782450796592103426 24240463937348610985918676161351437348795442686867800064 (by decide) (by decide +kernel)
    (by decide +kernel) u

private theorem mid_c2 {z u : ℕ} (hx : X z = seed + stride * u) :
    shortcutStep^[60] (c2 z) = 6511644543131911888474698508543863114782450796592103426 + 24240463937348610985918676161351437348795442686867800064 * u := by
  rw [c2_coordinates hx]
  exact affine_transport 60 36463032417935411464526132234438993054005089671409982755226 135738493788884806795803050409297910475254389638729287335936 117734375884655246068645354653741100302336 6511644543131911888474698508543863114782450796592103426 24240463937348610985918676161351437348795442686867800064 (by decide) (by decide +kernel)
    (by decide +kernel) u

theorem upper_path (z : ℕ) :
    shortcutStep^[18] (9 * B z - 1) = shortcutStep^[36] (9 * c1 z - 1) := by
  obtain ⟨u, hx⟩ := X_coordinates z
  rw [upper_B hx, upper_c1 hx]

theorem lower_path (z : ℕ) :
    shortcutStep^[47] (9 * c2 z - 1) = B z := by
  obtain ⟨u, hx⟩ := X_coordinates z
  rw [lower_c2 hx, B_coordinates hx]

theorem middle_path (z : ℕ) : shortcutStep^[31] (c1 z) = shortcutStep^[60] (c2 z) := by
  obtain ⟨u, hx⟩ := X_coordinates z
  rw [mid_c1 hx, mid_c2 hx]

#print axioms upper_path
#print axioms lower_path
#print axioms middle_path

private def prefixCheck (b s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, y => decide (b ≤ x ∧ s ≤ y)
  | f+1, x, y =>
      decide (b ≤ x ∧ s ≤ y ∧ y%2=0) &&
        prefixCheck b s f (shortcutStep x) (shortcutSlope 1 x * (y/2))

private theorem prefix_sound (b s f x y : ℕ)
    (cert : prefixCheck b s f x y = true) (u k : ℕ) (hk : k ≤ f) :
    b+s*u ≤ shortcutStep^[k] (x+y*u) := by
  induction f generalizing x y k with
  | zero =>
    obtain ⟨hb,hs⟩ : b ≤ x ∧ s ≤ y := of_decide_eq_true cert
    have e : k=0 := by omega
    subst k
    exact Nat.add_le_add hb (Nat.mul_le_mul_right u hs)
  | succ f ih =>
    simp only [prefixCheck, Bool.and_eq_true] at cert
    obtain ⟨hb,hs,hy⟩ : b ≤ x ∧ s ≤ y ∧ y%2=0 := of_decide_eq_true cert.1
    cases k with
    | zero => exact Nat.add_le_add hb (Nat.mul_le_mul_right u hs)
    | succ k =>
      have hdiv : y=2^1*(y/2) := by
        have hm := Nat.mod_add_div y 2
        rw [hy,zero_add] at hm
        exact hm.symm
      have tr : shortcutStep (x+y*u)=shortcutStep x + (shortcutSlope 1 x * (y/2))*u :=
        affine_transport 1 x y (y/2) _ _ hdiv rfl rfl u
      change b+s*u ≤ shortcutStep^[k+1] (x+y*u)
      rw [Function.iterate_add_apply,Function.iterate_one,tr]
      exact ih _ _ cert.2 k (by omega)

/-- A finite affine prefix certifies all its steps via constant and slope. -/
private theorem prefix_bound (b s j : ℕ)
    (cert : prefixCheck b s j b s = true) (u k : ℕ) (hk : k ≤ j) :
    b+s*u ≤ shortcutStep^[k] (b+s*u) :=
  prefix_sound b s j b s cert u k hk

private def cycleBase (h : ℕ) : ℕ := 2^h*256 - 34

/-- The eleven phase slopes are at least one half, and each signed offset is at least -136. -/
private theorem cycle_table : ∀ h < 12,
    2^h ≤ 2*shortcutSlope h (cycleBase h) ∧
    shortcutSlope h (cycleBase h)*256 ≤ shortcutStep^[h] (cycleBase h)+136 := by
  decide +kernel

private theorem cycle_short (n A f h : ℕ) (large : 1048576 ≤ n)
    (budget : 2*(n+136) ≤ A*2^f) (hf : h ≤ f) (hh : h ≤ 11) :
    n ≤ shortcutStep^[h] (A*2^f-34) := by
  let C := A*2^(f-h)
  have fe : h+(f-h)=f := by omega
  have eq : A*2^f=2^h*C := by
    conv_lhs => rw [← fe, pow_add]
    unfold C
    ac_rfl
  rw [eq] at budget
  have hpow : (2:ℕ)^h ≤ 2048 := by
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
  have hb : 256 ≤ C := by
    by_contra! bad
    have small := Nat.mul_le_mul hpow (show C ≤ 255 by omega)
    omega
  have split : C = 256+(C-256) := by omega
  have hp : 0 < (2:ℕ)^h := by positivity
  have ex : A*2^f-34=cycleBase h + 2^h*(C-256) := by
    have add : (2:ℕ)^h*C = 2^h*256+2^h*(C-256) :=
      (congrArg (fun x : ℕ => 2^h*x) split).trans (Nat.mul_add _ _ _)
    unfold cycleBase
    rw [eq,add]
    omega
  rw [ex, shortcutIterate_add_pow]
  let K := shortcutSlope h (cycleBase h)
  have table := cycle_table h (by omega)
  have mass : 2^h*C ≤ 2*(K*C) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right C table.1
  have avail := budget.trans mass
  have add : K*C = K*256+K*(C-256) :=
    (congrArg (fun x : ℕ => K*x) split).trans (Nat.mul_add _ _ _)
  have bnd : K*256 ≤ shortcutStep^[h] (cycleBase h)+136 := table.2
  change n ≤ shortcutStep^[h] (cycleBase h)+K*(C-256)
  omega

private theorem cycle_return (C : ℕ) (hC : 256 ≤ C) :
    shortcutStep^[11] (2048*C-34) = 2187*C-34 := by
  have es : 2048*C-34=(2048*256-34)+2^11*(C-256) := by omega
  rw [es, shortcutIterate_add_pow]
  have at_base : shortcutStep^[11] (2048*256-34) = 2187*256-34 := by decide +kernel
  have slope : shortcutSlope 11 (2048*256-34) = 2187 := by decide +kernel
  rw [at_base,slope]
  omega

/-- Repeat the -34 cycle while the exponent reserve suffices. -/
private theorem cycle_bound (n : ℕ) (large : 1048576 ≤ n) (h : ℕ) :
    ∀ (f A : ℕ), h ≤ f → 2*(n+136) ≤ A*2^f → n ≤ shortcutStep^[h] (A*2^f-34) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro f A le budget
    by_cases short : h < 11
    · exact cycle_short n A f h large budget le (by omega)
    · have fe : 11+(f-11)=f := by omega
      let C := A*2^(f-11)
      have eq : A*2^f=2048*C := by
        conv_lhs => rw [←fe,pow_add]
        unfold C
        change A*(2048*2^(f-11)) = 2048*(A*2^(f-11))
        ac_rfl
      rw [eq] at budget
      have hC : 256 ≤ C := by omega
      have e' : 2187*C=(2187*A)*2^(f-11) := by unfold C; rw [Nat.mul_assoc]
      have pay : 2*(n+136) ≤ (2187*A)*2^(f-11) := by rw [← e']; omega
      have cycleIH := ih (h-11) (by omega) (f-11) (2187*A) (by omega) pay
      have he : h=(h-11)+11 := by omega
      rw [he, Function.iterate_add_apply, eq, cycle_return C hC, e']
      exact cycleIH

private theorem drops_false_of_iterates (n f x : ℕ)
    (good : ∀ k ≤ f, n ≤ shortcutStep^[k] x) :
    TriplingOneFamilySparseRequests.drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have h0 : n ≤ x := by simpa using good 0 (by decide)
    simp [TriplingOneFamilySparseRequests.drops, Nat.not_lt.mpr h0]
  | succ f ih =>
    have h0 : n ≤ x := by simpa using good 0 (Nat.zero_le _)
    have step_good : ∀ k ≤ f, n ≤ shortcutStep^[k] (shortcutStep x) := by
      intro k hk
      have h := good (k+1) (by omega)
      simpa only [Function.iterate_add_apply, Function.iterate_one] using h
    simp only [TriplingOneFamilySparseRequests.drops, Nat.not_lt.mpr h0, and_false, decide_false,
      Bool.false_or]
    exact ih _ step_good

private theorem survive_of_anchor (n E a j A : ℕ) (large : 1048576 ≤ n)
    (size : Nat.size n ≤ E+a)
    (initialSteps : ∀ k ≤ j, n ≤ shortcutStep^[k] n)
    (anchor : shortcutStep^[j] n = A*2^(E+a-j)-34)
    (budget : 2*(n+136) ≤ A*2^(E+a-j)) :
    TriplingOneFamilySparseRequests.drops n (Nat.size n) n = false := by
  apply drops_false_of_iterates
  intro k hk
  by_cases small : k ≤ j
  · exact initialSteps k small
  · have eq : k = (k-j)+j := by omega
    rw [eq, Function.iterate_add_apply, anchor]
    exact cycle_bound n large (k-j) (E+a-j) A (by omega) budget

private theorem source1_prefix (z k : ℕ) (hk : k ≤ 25) :
    n1 z ≤ shortcutStep^[k] (n1 z) := by
  obtain ⟨u,hx⟩ := X_coordinates z
  rw [n1_coordinates hx]
  exact prefix_bound 2310031701471807122721580534076987851573648316867803650543 8599400624949780775114103426047288279638250837802401923072 25 (by decide +kernel) u k hk

private theorem source1_anchor {z u : ℕ} (hx : X z = seed + stride * u) :
    shortcutStep^[25] (n1 z) = 8890565349556103698397455030331887772716306154280418541534 + 33096313429126636866107632518965162460222044415136836354048 * u := by
  rw [n1_coordinates hx]
  exact affine_transport 25 2310031701471807122721580534076987851573648316867803650543 8599400624949780775114103426047288279638250837802401923072 256282109765701913091960651458719023455329264336896 8890565349556103698397455030331887772716306154280418541534 33096313429126636866107632518965162460222044415136836354048 (by decide) (by decide +kernel)
    (by decide +kernel) u

private theorem source2_prefix (z k : ℕ) (hk : k ≤ 59) :
    n2 z ≤ shortcutStep^[k] (n2 z) := by
  obtain ⟨u,hx⟩ := X_coordinates z
  rw [n2_coordinates hx]
  exact prefix_bound 6402288270913213535609526647473513183693623426530147863743 23833370651546303525189012966241608423638630828199381041152 59 (by decide +kernel) u k hk

private theorem source2_anchor {z u : ℕ} (hx : X z = seed + stride * u) :
    shortcutStep^[59] (n2 z) = 15002829027375924991045705363685060616458766635348206288862 + 55850028911651199711556629875753711651624699950543411347456 * u := by
  rw [n2_coordinates hx]
  exact affine_transport 59 6402288270913213535609526647473513183693623426530147863743 23833370651546303525189012966241608423638630828199381041152 41344307580894023310800014802959837691904 15002829027375924991045705363685060616458766635348206288862 55850028911651199711556629875753711651624699950543411347456 (by decide) (by decide +kernel)
    (by decide +kernel) u

private theorem source1_survives (z : ℕ) :
    TriplingOneFamilySparseRequests.drops (n1 z) (Nat.size (n1 z)) (n1 z) = false := by
  obtain ⟨u,hx⟩ := X_coordinates z
  have hp : 3*2^(exponent z+28-25)=24*X z := by
    have h : exponent z+28-25=exponent z+3 := by omega
    rw [h, pow_add, ← X_power]
    ring
  apply survive_of_anchor (n1 z) (exponent z) 28 25 3
  · rw [n1_coordinates hx]; omega
  · apply Nat.size_le.mpr
    rw [pow_add, ← X_power, n1_coordinates hx, hx]
    unfold seed stride
    omega
  · exact source1_prefix z
  · rw [hp, source1_anchor hx, hx]
    unfold seed stride
    omega
  · rw [hp, n1_coordinates hx, hx]
    unfold seed stride
    omega

private theorem source2_survives (z : ℕ) :
    TriplingOneFamilySparseRequests.drops (n2 z) (Nat.size (n2 z)) (n2 z) = false := by
  obtain ⟨u,hx⟩ := X_coordinates z
  have hend : exponent z+58-59+1=exponent z := by unfold exponent; omega
  have h2 : 2*2^(exponent z+58-59)=X z := by
    calc
      2*2^(exponent z+58-59) = 2^(exponent z+58-59+1) := by
        rw [pow_succ]
        exact Nat.mul_comm _ _
      _ = 2^exponent z := congrArg (fun e : ℕ => 2^e) hend
      _ = X z := (X_power z).symm
  apply survive_of_anchor (n2 z) (exponent z) 58 59 81
  · rw [n2_coordinates hx]; omega
  · apply Nat.size_le.mpr
    rw [pow_add, ← X_power, n2_coordinates hx, hx]
    unfold seed stride
    omega
  · exact source2_prefix z
  · have hh : 2*(shortcutStep^[59] (n2 z)+34)=81*X z := by
      rw [source2_anchor hx,hx]
      unfold seed stride
      omega
    omega
  · rw [n2_coordinates hx]
    rw [hx] at h2
    unfold seed stride at h2
    omega

open TriplingOneFamilySparseRequests TriplingMersenneSupport

private def ray1 : RequestRay := Mersenne9013Sources.ray 83439 82944 2200 2187

private theorem ray1_mem : ray1 ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨chunks[1]'(by decide +kernel), List.getElem_mem _, by decide +kernel⟩

private theorem ray1_coordinates {z u : ℕ} (hx : X z = seed + stride * u) :
    ∃ w, parent ray1 w = c1 z ∧ source ray1 w = n1 z := by
  refine ⟨27850497944056316583738191238389610479041863388163141 + 103677187318549633187621810209867962476348510293721088 * u, ?_, ?_⟩
  · rw [c1_coordinates hx]
    change 10 + 144*2200 + (144*2187)*(27850497944056316583738191238389610479041863388163141 + 103677187318549633187621810209867962476348510293721088 * u) = _
    omega
  · rw [n1_coordinates hx]
    change 83439 + 82944*(27850497944056316583738191238389610479041863388163141 + 103677187318549633187621810209867962476348510293721088 * u) = _
    omega

theorem c1_sparse (z : ℕ) : S (c1 z) := by
  obtain ⟨u,hx⟩ := X_coordinates z
  obtain ⟨w,hp,hn⟩ := ray1_coordinates hx
  unfold S
  rw [← hp]
  apply sparse_of_request ray1_mem (by decide)
  · rw [hp, c1_coordinates hx]
    omega
  · rw [hn]
    exact source1_survives z

private def ray2 : RequestRay := Mersenne9013Sources.ray 904383 497664 35769 19683

private theorem ray2_mem : ray2 ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨chunks[176]'(by decide +kernel), List.getElem_mem _, by decide +kernel⟩

private theorem ray2_coordinates {z u : ℕ} (hx : X z = seed + stride * u) :
    ∃ w, parent ray2 w = c2 z ∧ source ray2 w = n2 z := by
  refine ⟨12864680328320339698289461659821713412450214254055240 + 47890485652059026823698344598447161988085597568237568 * u, ?_, ?_⟩
  · rw [c2_coordinates hx]
    change 10 + 144*35769 + (144*19683)*(12864680328320339698289461659821713412450214254055240 + 47890485652059026823698344598447161988085597568237568 * u) = _
    omega
  · rw [n2_coordinates hx]
    change 904383 + 497664*(12864680328320339698289461659821713412450214254055240 + 47890485652059026823698344598447161988085597568237568 * u) = _
    omega

theorem c2_sparse (z : ℕ) : S (c2 z) := by
  obtain ⟨u,hx⟩ := X_coordinates z
  obtain ⟨w,hp,hn⟩ := ray2_coordinates hx
  unfold S
  rw [← hp]
  apply sparse_of_request ray2_mem (by decide)
  · rw [hp, c2_coordinates hx]
    omega
  · rw [hn]
    exact source2_survives z

theorem B_sparse (z : ℕ) : S (B z) := by
  obtain ⟨u,hx⟩ := X_coordinates z
  have hb : B z = Mersenne9013Sources.parent9013 (param z) := by
    change 144 * X z - 134 = 10 + 144 * (X z - 1)
    rw [hx]
    unfold seed stride
    omega
  rw [hb]
  exact Mersenne9013Sources.actual_request (param z)

abbrev V : ℕ → ℕ := rank Nat.size paperRequests 196609

theorem c1_affordable (z : ℕ) :
    0 < c1 z ∧ c1 z % 9 = 1 ∧ V (c1 z) < V (B z) := by
  obtain ⟨u,hx⟩ := X_coordinates z
  have hc : V (c1 z) = c1 z := rank_at_sparse (c1_sparse z)
  have hb : V (B z) = B z := rank_at_sparse (B_sparse z)
  rw [hc,hb,c1_coordinates hx,B_coordinates hx]
  exact ⟨by omega, by omega, by omega⟩

theorem c2_affordable (z : ℕ) :
    0 < c2 z ∧ c2 z % 9 = 1 ∧ V (c2 z) < V (B z) := by
  obtain ⟨u,hx⟩ := X_coordinates z
  have hc : V (c2 z) = c2 z := rank_at_sparse (c2_sparse z)
  have hb : V (B z) = B z := rank_at_sparse (B_sparse z)
  rw [hc,hb,c2_coordinates hx,B_coordinates hx]
  exact ⟨by omega, by omega, by omega⟩

private theorem labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ) : ∀ x, P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    have h : P x ↔ P (shortcutStep^[k] (shortcutStep x)) := (hp x).trans (ih _)
    simpa only [Function.iterate_add_apply, Function.iterate_one] using h

/-- Two smaller original sparse-rank comparisons suffice on this row-9013 cylinder. -/
theorem comparison (z : ℕ) {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (B z)) :
    P (B z) ↔ P (9*B z-1) := by
  obtain ⟨p1,a1,l1⟩ := c1_affordable z
  obtain ⟨p2,a2,l2⟩ := c2_affordable z
  have g1 := below (c1 z) p1 a1 l1
  have g2 := below (c2 z) p2 a2 l2
  have lower := labels hp 47 (9*c2 z-1)
  rw [lower_path z] at lower
  have middle1 := labels hp 31 (c1 z)
  rw [middle_path z] at middle1
  have middle := (labels hp 60 (c2 z)).trans middle1.symm
  have upper := labels hp 18 (9*B z-1)
  rw [upper_path z] at upper
  have end_leg := (labels hp 36 (9*c1 z-1)).trans upper.symm
  exact lower.symm.trans (g2.symm.trans (middle.trans (g1.trans end_leg)))

#print axioms c1_sparse
#print axioms c2_sparse
#print axioms comparison

end CollatzConjecture.Mersenne9013TwoGate
