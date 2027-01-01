import Collatz.Community.Ledger.ThreeRow224HeightSixRank

/-! # Row 314 own height 5: 35 pure-dyadic gate-list leaves covering all of it, and a one-step K-lift rank

Row 314 is `B = 82 + 288 * h` with own clause `46 + 162 * h`. Exact own height 5
(`2^5 ∥ 46 + 162 * h`) is `h = 9 + 32 * t`, i.e. `B = 2674 + 9216 * t`.

The 35 leaves below (periods 8..256, all dividing 256) cover every class of `t mod 256`,
so the whole of row 314 own height 5 is paid. Each leaf is an exact chain of dyadic gates in the
`ThreeHeightSixGateCertificates` framework. Every gate helper is in `Cheap7`, avoids `Height6`,
`H224six` and row 314 own height 5 (`Safe5`), and is at most `2^34` times the source.

The rank `ThreeRow314OwnHeightFiveRank.W` K-lifts `ThreeRow224HeightSixRank.W` on `H314own5`.
`residue_agreement_iff_remaining` lowers the row 314 own clause from `2^6` to `2^5`; the other
callbacks are unchanged.

Credit: the certificate framework is by the authors of `ThreeHeightSixGateCertificates`,
`ThreeHeightSixFullRank` and `ThreeRow224HeightSixRank`. The leaves were found by an exact
two-sided meet search.
-/

namespace CollatzConjecture.ThreeRow314OwnHeightFiveCertificates
open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Form value upper endpoint Avoids Height6 Gate connects Leaf)
open ThreeRow224HeightSixCertificates (H224six Safe' safe_at')
open private endpoint_value upper_value mod_val avoids_at label endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- Exact own height 5 on row 314: `c % 288 = 82` and `2^5 ∥ 46 + 162 * (c / 288)`. -/
def H314own5 (c : ℕ) : Prop :=
  c % 288 = 82 ∧ 2 ^ 5 ∣ 46 + 162 * (c / 288) ∧ ¬ 2 ^ 6 ∣ 46 + 162 * (c / 288)

/-- `Safe'`, and on row 314 the helper also avoids own height 5 (`9 c ≢ 2 mod 512`). -/
def Safe5 (f : Form) : Prop :=
  Safe' f ∧ (f.constant % 288 = 82 → Avoids (9 * f.constant) (9 * f.slope) 512 2)

instance (f : Form) : Decidable (Safe5 f) := by
  unfold Safe5
  infer_instance

theorem safe_at5 {f : Form} (safe : Safe5 f) (k : ℕ) :
    Cheap7 (value f k) ∧ ¬ H224six (value f k) ∧ ¬ Height6 (value f k) ∧
      ¬ H314own5 (value f k) ∧ value f k % 9 = 1 := by
  obtain ⟨s, extra⟩ := safe
  obtain ⟨cheap, n224, n6, _, unit⟩ := safe_at' s k
  refine ⟨cheap, n224, n6, ?_, unit⟩
  let c := value f k
  have mul (x : ℕ) : x * c = x * f.constant + (x * f.slope) * k := by
    unfold c value
    ring
  rintro ⟨row, ⟨u, hu⟩, _⟩
  change c % 288 = 82 at row
  change 46 + 162 * (c / 288) = 32 * u at hu
  rcases s with ⟨start, stride, _⟩ | ⟨start, stride, _⟩ | ⟨start, stride, _⟩
  · have r := mod_val f k _ _ start stride
    change c % 288 = 244 at r
    omega
  · have r := mod_val f k _ _ start stride
    change c % 144 = 91 at r
    omega
  · have am := avoids_at (extra start) k
    rw [← mul 9] at am
    exact am (by omega)

def Gate.Valid5 (source : Form) (g : Gate) : Prop :=
  0 < g.form.constant ∧ 2 ^ g.clocks ∣ g.form.slope ∧ Safe5 g.form ∧
    g.form.constant ≤ 2 ^ 34 * source.constant ∧ g.form.slope ≤ 2 ^ 34 * source.slope

instance (source : Form) (g : Gate) : Decidable (Gate.Valid5 source g) := by
  unfold Gate.Valid5
  infer_instance

private theorem gate_sound5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : Gate.Valid5 source g) (k : ℕ)
    (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value source k → (P n ↔ P (9 * n - 1))) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨pos, precise, safe, base, step⟩ := ok
  obtain ⟨cheap, no224, no6, no5, unit⟩ := safe_at5 safe k
  have bound : value g.form k ≤ 2 ^ 34 * value source k := calc
    _ ≤ 2 ^ 34 * source.constant + (2 ^ 34 * source.slope) * k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value; ring
  have pay := buy (value g.form k) cheap no224 no6 no5 (by unfold value; omega) unit bound
  obtain ⟨low, high⟩ := endpoints_labels inv (k := k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using same
  · simpa [Gate.entry, Gate.exit, h] using same.symm

private theorem connects_sound5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (Gate.Valid5 source g)) = true) (path : connects x gs y = true)
    (k : ℕ) (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value source k → (P n ↔ P (9 * n - 1))) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x = y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨e, next⟩ := Bool.and_eq_true_iff.mp path
    have eq : x = g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate_sound5 inv (of_decide_eq_true first) k buy).trans (ih rest next)

/-- Source form for row 314 own height 5: `B = 2674 + 9216 * (seed + period * v)`. -/
def Leaf.source5 (l : Leaf) : Form := ⟨2674 + 9216 * l.seed, 9216 * l.period⟩

def Leaf.Valid5 (l : Leaf) : Prop :=
  2 ^ l.clocks ∣ (Leaf.source5 l).slope ∧
  (l.gates.all fun g => decide (Gate.Valid5 (Leaf.source5 l) g)) = true ∧
  connects (endpoint (Leaf.source5 l) l.clocks) l.gates
    (endpoint (upper (Leaf.source5 l)) l.clocks) = true

instance (l : Leaf) : Decidable (Leaf.Valid5 l) := by
  unfold Leaf.Valid5
  infer_instance

theorem Leaf.sound5 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : Leaf.Valid5 l) (v : ℕ)
    (buy : ∀ n, Cheap7 n → ¬ H224six n → ¬ Height6 n → ¬ H314own5 n → 0 < n → n % 9 = 1 →
      n ≤ 2 ^ 34 * value (Leaf.source5 l) v → (P n ↔ P (9 * n - 1))) :
    P (value (Leaf.source5 l) v) ↔ P (9 * value (Leaf.source5 l) v - 1) := by
  obtain ⟨precise, checked, path⟩ := valid
  have hpos : 0 < (Leaf.source5 l).constant := by
    change 0 < 2674 + 9216 * l.seed; omega
  obtain ⟨left, right⟩ := endpoints_labels inv (k := v) hpos precise
  exact left.trans ((connects_sound5 inv checked path v buy).trans right.symm)

/-! ## The 35 verified leaves (all of row 314 own height 5) -/

def leaves1 : List Leaf := [
  ⟨2, 8, 13, [⟨⟨569908, 1990656⟩, 13, false⟩, ⟨⟨23081275, 80621568⟩, 12, false⟩, ⟨⟨64842868, 226492416⟩, 23, true⟩, ⟨⟨168859, 589824⟩, 16, false⟩, ⟨⟨168850, 589824⟩, 16, false⟩, ⟨⟨1350802, 4718592⟩, 19, true⟩]⟩,
  ⟨7, 8, 13, [⟨⟨6450004, 7077888⟩, 18, false⟩, ⟨⟨21768724, 23887872⟩, 15, false⟩, ⟨⟨4837492, 5308416⟩, 16, true⟩, ⟨⟨537499, 589824⟩, 16, false⟩, ⟨⟨1612468, 1769472⟩, 16, false⟩, ⟨⟨191323, 209952⟩, 5, true⟩]⟩,
  ⟨9, 16, 14, [⟨⟨10959220, 18874368⟩, 21, false⟩, ⟨⟨93624274, 161243136⟩, 13, false⟩, ⟨⟨295898932, 509607936⟩, 21, true⟩, ⟨⟨27740530, 47775744⟩, 16, true⟩, ⟨⟨16438834, 28311552⟩, 20, true⟩, ⟨⟨49316500, 84934656⟩, 20, false⟩, ⟨⟨17554555, 30233088⟩, 9, false⟩, ⟨⟨221924251, 382205952⟩, 19, true⟩, ⟨⟨43836850, 75497472⟩, 23, true⟩, ⟨⟨684946, 1179648⟩, 17, false⟩, ⟨⟨24658066, 42467328⟩, 19, true⟩, ⟨⟨43836562, 75497472⟩, 23, false⟩, ⟨⟨147948436, 254803968⟩, 20, true⟩]⟩,
  ⟨11, 16, 14, [⟨⟨6659506, 9437184⟩, 20, false⟩, ⟨⟨296308, 419904⟩, 6, false⟩, ⟨⟨13318804, 18874368⟩, 21, true⟩, ⟨⟨1872946, 2654208⟩, 15, false⟩, ⟨⟨3160594, 4478976⟩, 11, false⟩, ⟨⟨19978075, 28311552⟩, 20, true⟩, ⟨⟨79912306, 113246208⟩, 22, true⟩, ⟨⟨25284754, 35831808⟩, 14, false⟩, ⟨⟨22475323, 31850496⟩, 17, false⟩, ⟨⟨239736763, 339738624⟩, 22, false⟩, ⟨⟨29966932, 42467328⟩, 19, false⟩, ⟨⟨134851195, 191102976⟩, 18, true⟩, ⟨⟨832411, 1179648⟩, 17, false⟩, ⟨⟨832402, 1179648⟩, 17, false⟩, ⟨⟨6659218, 9437184⟩, 20, true⟩]⟩,
  ⟨12, 16, 14, [⟨⟨173980756, 226492416⟩, 23, false⟩, ⟨⟨86990356, 113246208⟩, 22, true⟩, ⟨⟨173980594, 226492416⟩, 23, false⟩, ⟨⟨220194226, 286654464⟩, 17, false⟩, ⟨⟨16310683, 21233664⟩, 18, true⟩, ⟨⟨195728212, 254803968⟩, 20, true⟩, ⟨⟨46447444, 60466176⟩, 10, false⟩, ⟨⟨173981458, 226492416⟩, 23, false⟩, ⟨⟨146796850, 191102976⟩, 18, false⟩, ⟨⟨115987636, 150994944⟩, 24, true⟩, ⟨⟨57993076, 75497472⟩, 23, false⟩, ⟨⟨440384914, 573308928⟩, 18, false⟩, ⟨⟨55048114, 71663616⟩, 15, true⟩, ⟨⟨906130, 1179648⟩, 17, false⟩, ⟨⟨7249042, 9437184⟩, 20, true⟩]⟩,
  ⟨14, 16, 14, [⟨⟨101147860, 113246208⟩, 22, false⟩, ⟨⟨16857874, 18874368⟩, 21, false⟩, ⟨⟨134862994, 150994944⟩, 24, true⟩, ⟨⟨56895346, 63700992⟩, 18, true⟩, ⟨⟨202294612, 226492416⟩, 23, true⟩, ⟨⟨166708, 186624⟩, 8, false⟩, ⟨⟨9483796, 10616832⟩, 17, false⟩, ⟨⟨101160370, 113246208⟩, 22, false⟩, ⟨⟨16860052, 18874368⟩, 21, true⟩, ⟨⟨18523, 20736⟩, 8, true⟩, ⟨⟨6001876, 6718464⟩, 10, false⟩, ⟨⟨303502267, 339738624⟩, 22, true⟩, ⟨⟨67444948, 75497472⟩, 23, true⟩, ⟨⟨4114, 4608⟩, 9, false⟩, ⟨⟨170619220, 191102976⟩, 18, false⟩, ⟨⟨4212820, 4718592⟩, 19, true⟩, ⟨⟨749908, 839808⟩, 7, false⟩, ⟨⟨42661396, 47775744⟩, 16, false⟩, ⟨⟨134831026, 150994944⟩, 24, true⟩, ⟨⟨269662420, 301989888⟩, 25, true⟩, ⟨⟨2370196, 2654208⟩, 15, true⟩, ⟨⟨16854868, 18874368⟩, 21, true⟩, ⟨⟨37924210, 42467328⟩, 19, false⟩, ⟨⟨9481051, 10616832⟩, 17, false⟩, ⟨⟨455090482, 509607936⟩, 21, true⟩, ⟨⟨134841556, 150994944⟩, 24, true⟩, ⟨⟨33710482, 37748736⟩, 22, true⟩, ⟨⟨303395131, 339738624⟩, 22, false⟩, ⟨⟨303395122, 339738624⟩, 22, false⟩, ⟨⟨431982514, 483729408⟩, 13, true⟩, ⟨⟨85329883, 95551488⟩, 17, true⟩, ⟨⟨341319538, 382205952⟩, 19, true⟩, ⟨⟨269684596, 301989888⟩, 25, true⟩, ⟨⟨151697620, 169869312⟩, 21, true⟩, ⟨⟨113776948, 127401984⟩, 19, false⟩, ⟨⟨25283764, 28311552⟩, 20, true⟩, ⟨⟨6320980, 7077888⟩, 18, true⟩, ⟨⟨3555892, 3981312⟩, 14, false⟩, ⟨⟨144013627, 161243136⟩, 13, false⟩, ⟨⟨404581492, 452984832⟩, 24, true⟩, ⟨⟨1053595, 1179648⟩, 17, false⟩, ⟨⟨1053586, 1179648⟩, 17, false⟩, ⟨⟨8428690, 9437184⟩, 20, true⟩, ⟨⟨33714811, 37748736⟩, 22, true⟩]⟩,
  ⟨3, 32, 15, [⟨⟨9595, 93312⟩, 7, false⟩, ⟨⟨3881620, 37748736⟩, 22, false⟩, ⟨⟨86356, 839808⟩, 7, true⟩, ⟨⟨102322, 995328⟩, 12, false⟩, ⟨⟨7579, 73728⟩, 13, true⟩, ⟨⟨3881467, 37748736⟩, 22, false⟩, ⟨⟨3881458, 37748736⟩, 22, false⟩, ⟨⟨242578, 2359296⟩, 18, false⟩, ⟨⟨1940626, 18874368⟩, 21, true⟩]⟩,
  ⟨4, 32, 15, [⟨⟨1265275, 9437184⟩, 20, false⟩, ⟨⟨51243643, 382205952⟩, 19, false⟩, ⟨⟨11387476, 84934656⟩, 20, true⟩, ⟨⟨22774996, 169869312⟩, 21, false⟩, ⟨⟨948916, 7077888⟩, 18, false⟩, ⟨⟨80974171, 603979776⟩, 26, false⟩, ⟨⟨121461211, 905969664⟩, 25, true⟩, ⟨⟨38431090, 286654464⟩, 17, true⟩, ⟨⟨22773979, 169869312⟩, 21, false⟩]⟩,
  ⟨5, 32, 15, [⟨⟨24962932, 150994944⟩, 24, false⟩, ⟨⟨189562258, 1146617856⟩, 19, false⟩, ⟨⟨13328596, 80621568⟩, 12, true⟩, ⟨⟨390034, 2359296⟩, 18, false⟩, ⟨⟨3120274, 18874368⟩, 21, true⟩, ⟨⟨63185842, 382205952⟩, 19, true⟩]⟩
]

def leaves2 : List Leaf := [
  ⟨6, 32, 15, [⟨⟨89046100, 452984832⟩, 24, false⟩, ⟨⟨44523028, 226492416⟩, 23, true⟩, ⟨⟨29682100, 150994944⟩, 24, true⟩, ⟨⟨5565394, 28311552⟩, 20, false⟩, ⟨⟨5943124, 30233088⟩, 9, true⟩, ⟨⟨463762, 2359296⟩, 18, false⟩, ⟨⟨3710098, 18874368⟩, 21, true⟩, ⟨⟨133563826, 679477248⟩, 23, false⟩, ⟨⟨21130228, 107495424⟩, 14, true⟩, ⟨⟨133563988, 679477248⟩, 23, true⟩]⟩,
  ⟨16, 32, 15, [⟨⟨230601556, 452984832⟩, 24, false⟩, ⟨⟨583710418, 1146617856⟩, 19, false⟩, ⟨⟨15390802, 30233088⟩, 9, true⟩, ⟨⟨43237810, 84934656⟩, 20, true⟩, ⟨⟨10809460, 21233664⟩, 18, true⟩, ⟨⟨1201042, 2359296⟩, 18, false⟩, ⟨⟨43237522, 84934656⟩, 20, true⟩, ⟨⟨76866706, 150994944⟩, 24, false⟩, ⟨⟨14412340, 28311552⟩, 20, false⟩, ⟨⟨145924948, 286654464⟩, 17, true⟩, ⟨⟨345899323, 679477248⟩, 23, false⟩, ⟨⟨1282555, 2519424⟩, 7, true⟩, ⟨⟨153733051, 301989888⟩, 25, true⟩, ⟨⟨172949716, 339738624⟩, 22, true⟩]⟩,
  ⟨17, 32, 15, [⟨⟨4302388, 7962624⟩, 15, false⟩, ⟨⟨294041332, 544195584⟩, 10, false⟩, ⟨⟨489516148, 905969664⟩, 25, true⟩, ⟨⟨1274779, 2359296⟩, 18, false⟩, ⟨⟨1274770, 2359296⟩, 18, false⟩, ⟨⟨45891730, 84934656⟩, 20, true⟩, ⟨⟨81585298, 150994944⟩, 24, false⟩, ⟨⟨275350420, 509607936⟩, 21, true⟩]⟩,
  ⟨19, 32, 15, [⟨⟨11378098, 18874368⟩, 21, false⟩, ⟨⟨25600852, 42467328⟩, 19, true⟩, ⟨⟨711163, 1179648⟩, 17, false⟩, ⟨⟨711154, 1179648⟩, 17, false⟩, ⟨⟨22756987, 37748736⟩, 22, true⟩, ⟨⟨8533396, 14155776⟩, 19, false⟩, ⟨⟨129600946, 214990848⟩, 15, false⟩, ⟨⟨194401108, 322486272⟩, 14, false⟩, ⟨⟨14400082, 23887872⟩, 15, true⟩, ⟨⟨136534132, 226492416⟩, 23, true⟩, ⟨⟨1422226, 2359296⟩, 18, false⟩, ⟨⟨11377810, 18874368⟩, 21, true⟩]⟩,
  ⟨21, 32, 15, [⟨⟨100460404, 150994944⟩, 24, false⟩, ⟨⟨762871186, 1146617856⟩, 19, false⟩, ⟨⟨53639380, 80621568⟩, 12, true⟩, ⟨⟨84762964, 127401984⟩, 19, false⟩, ⟨⟨22628980, 34012224⟩, 6, true⟩, ⟨⟨100459828, 150994944⟩, 24, true⟩, ⟨⟨2234962, 3359232⟩, 9, false⟩, ⟨⟨200919700, 301989888⟩, 25, true⟩]⟩,
  ⟨24, 32, 15, [⟨⟨32236084, 42467328⟩, 19, false⟩, ⟨⟨326390356, 429981696⟩, 16, true⟩, ⟨⟨54398386, 71663616⟩, 15, false⟩, ⟨⟨849970, 1119744⟩, 9, false⟩, ⟨⟨229233115, 301989888⟩, 25, true⟩, ⟨⟨1790866, 2359296⟩, 18, false⟩, ⟨⟨14326930, 18874368⟩, 21, true⟩]⟩,
  ⟨29, 32, 15, [⟨⟨8638075, 9437184⟩, 20, false⟩, ⟨⟨552836827, 603979776⟩, 26, true⟩, ⟨⟨103656916, 113246208⟩, 22, true⟩, ⟨⟨3239227, 3538944⟩, 17, false⟩, ⟨⟨233224372, 254803968⟩, 20, true⟩, ⟨⟨8637940, 9437184⟩, 20, true⟩, ⟨⟨207311419, 226492416⟩, 23, false⟩, ⟨⟨3644146, 3981312⟩, 14, true⟩, ⟨⟨138207700, 150994944⟩, 24, true⟩]⟩,
  ⟨0, 64, 16, [⟨⟨1369972, 301989888⟩, 25, false⟩, ⟨⟨10403218, 2293235712⟩, 20, false⟩, ⟨⟨1300402, 286654464⟩, 17, true⟩, ⟨⟨21394, 4718592⟩, 19, false⟩, ⟨⟨171154, 37748736⟩, 22, true⟩]⟩,
  ⟨1, 64, 16, [⟨⟨18267220, 905969664⟩, 25, false⟩, ⟨⟨20550619, 1019215872⟩, 22, false⟩, ⟨⟨3853234, 191102976⟩, 18, true⟩, ⟨⟨18267058, 905969664⟩, 25, false⟩, ⟨⟨23119282, 1146617856⟩, 19, false⟩, ⟨⟨1712539, 84934656⟩, 20, true⟩, ⟨⟨20550484, 1019215872⟩, 22, true⟩, ⟨⟨7706836, 382205952⟩, 19, false⟩, ⟨⟨2283508, 113246208⟩, 22, true⟩, ⟨⟨1522324, 75497472⟩, 23, false⟩, ⟨⟨95122, 4718592⟩, 19, false⟩, ⟨⟨20546452, 1019215872⟩, 22, true⟩]⟩
]

def leaves3 : List Leaf := [
  ⟨13, 64, 16, [⟨⟨188134228, 905969664⟩, 25, false⟩, ⟨⟨79369138, 382205952⟩, 19, true⟩, ⟨⟨979858, 4718592⟩, 19, false⟩, ⟨⟨7838866, 37748736⟩, 22, true⟩, ⟨⟨158737330, 764411904⟩, 20, true⟩]⟩,
  ⟨22, 64, 16, [⟨⟨19721044, 56623104⟩, 21, false⟩, ⟨⟨9359794, 26873856⟩, 12, true⟩, ⟨⟨420715954, 1207959552⟩, 27, false⟩, ⟨⟨99837874, 286654464⟩, 17, true⟩, ⟨⟨1643419, 4718592⟩, 19, false⟩, ⟨⟨157767796, 452984832⟩, 24, false⟩, ⟨⟨105178555, 301989888⟩, 25, true⟩, ⟨⟨99837460, 286654464⟩, 17, true⟩]⟩,
  ⟨32, 64, 16, [⟨⟨152364916, 301989888⟩, 25, false⟩, ⟨⟨1157021074, 2293235712⟩, 20, false⟩, ⟨⟨144627634, 286654464⟩, 17, true⟩, ⟨⟨2380690, 4718592⟩, 19, false⟩, ⟨⟨152364178, 301989888⟩, 25, true⟩, ⟨⟨48208978, 95551488⟩, 17, false⟩, ⟨⟨32139316, 63700992⟩, 18, true⟩, ⟨⟨114273172, 226492416⟩, 23, false⟩]⟩,
  ⟨33, 64, 16, [⟨⟨157083508, 301989888⟩, 25, false⟩, ⟨⟨1192852882, 2293235712⟩, 20, false⟩, ⟨⟨83872468, 161243136⟩, 13, true⟩, ⟨⟨2454427, 4718592⟩, 19, false⟩, ⟨⟨2454418, 4718592⟩, 19, false⟩, ⟨⟨530154388, 1019215872⟩, 22, true⟩]⟩,
  ⟨40, 64, 16, [⟨⟨13367476, 21233664⟩, 18, false⟩, ⟨⟨313300, 497664⟩, 11, true⟩, ⟨⟨5013298, 7962624⟩, 15, false⟩, ⟨⟨71300242, 113246208⟩, 22, true⟩, ⟨⟨142600564, 226492416⟩, 23, true⟩, ⟨⟨95068027, 150994944⟩, 24, false⟩, ⟨⟨23767003, 37748736⟩, 22, false⟩, ⟨⟨1113940, 1769472⟩, 16, false⟩, ⟨⟨47528146, 75497472⟩, 23, false⟩, ⟨⟨120305620, 191102976⟩, 18, true⟩, ⟨⟨1283260978, 2038431744⟩, 23, true⟩, ⟨⟨427753684, 679477248⟩, 23, true⟩]⟩,
  ⟨8, 128, 17, [⟨⟨4890034, 75497472⟩, 23, false⟩, ⟨⟨1833652, 28311552⟩, 20, false⟩, ⟨⟨44007643, 679477248⟩, 23, false⟩]⟩,
  ⟨20, 128, 17, [⟨⟨191484244, 1207959552⟩, 27, false⟩, ⟨⟨90880210, 573308928⟩, 18, false⟩, ⟨⟨230040532, 1451188224⟩, 13, true⟩, ⟨⟨107709652, 679477248⟩, 23, false⟩, ⟨⟨177499, 1119744⟩, 9, false⟩, ⟨⟨574447762, 3623878656⟩, 27, true⟩, ⟨⟨646253812, 4076863488⟩, 24, true⟩, ⟨⟨287223931, 1811939328⟩, 26, true⟩, ⟨⟨181758898, 1146617856⟩, 19, true⟩]⟩,
  ⟨45, 128, 17, [⟨⟨198100, 559872⟩, 8, false⟩, ⟨⟨3339154, 9437184⟩, 20, false⟩, ⟨⟨120209554, 339738624⟩, 22, true⟩, ⟨⟨721257364, 2038431744⟩, 23, true⟩]⟩,
  ⟨52, 128, 17, [⟨⟨740211796, 1811939328⟩, 26, false⟩, ⟨⟨370105876, 905969664⟩, 25, true⟩, ⟨⟨1249108084, 3057647616⟩, 22, false⟩, ⟨⟨1110318292, 2717908992⟩, 25, true⟩, ⟨⟨1829746, 4478976⟩, 11, false⟩, ⟨⟨457435, 1119744⟩, 9, false⟩, ⟨⟨1480417426, 3623878656⟩, 27, true⟩]⟩
]

def leaves4 : List Leaf := [
  ⟨54, 128, 17, [⟨⟨48032596, 113246208⟩, 22, false⟩, ⟨⟨22796722, 53747712⟩, 13, true⟩, ⟨⟨16010875, 37748736⟩, 22, true⟩, ⟨⟨512347348, 1207959552⟩, 27, false⟩, ⟨⟨576390772, 1358954496⟩, 24, true⟩, ⟨⟨256173490, 603979776⟩, 26, true⟩]⟩,
  ⟨72, 128, 17, [⟨⟨23984308, 42467328⟩, 19, false⟩, ⟨⟨562132, 995328⟩, 12, true⟩, ⟨⟨2046507220, 3623878656⟩, 27, false⟩, ⟨⟨115246036, 204073344⟩, 7, false⟩, ⟨⟨63953362, 113246208⟩, 22, true⟩, ⟨⟨20818, 36864⟩, 12, true⟩, ⟨⟨1998676, 3538944⟩, 17, false⟩, ⟨⟨170553691, 301989888⟩, 25, false⟩, ⟨⟨1534983508, 2717908992⟩, 25, true⟩, ⟨⟨1295143282, 2293235712⟩, 20, false⟩, ⟨⟨323785819, 573308928⟩, 18, false⟩, ⟨⟨767492308, 1358954496⟩, 24, true⟩]⟩,
  ⟨116, 128, 17, [⟨⟨38582452, 42467328⟩, 19, false⟩, ⟨⟨1851957748, 2038431744⟩, 23, false⟩, ⟨⟨36623188, 40310784⟩, 11, true⟩, ⟨⟨411544468, 452984832⟩, 24, false⟩, ⟨⟨173620315, 191102976⟩, 18, true⟩, ⟨⟨68590738, 75497472⟩, 23, true⟩, ⟨⟨1388962738, 1528823808⟩, 21, true⟩]⟩,
  ⟨118, 128, 17, [⟨⟨69770674, 75497472⟩, 23, false⟩, ⟨⟨4139227, 4478976⟩, 11, false⟩, ⟨⟨272539, 294912⟩, 15, false⟩]⟩,
  ⟨84, 256, 18, [⟨⟨397734004, 1207959552⟩, 27, true⟩, ⟨⟨4660948, 14155776⟩, 19, true⟩, ⟨⟨194203, 589824⟩, 16, true⟩, ⟨⟨397731250, 1207959552⟩, 27, false⟩]⟩,
  ⟨109, 256, 18, [⟨⟨515696212, 1207959552⟩, 27, false⟩, ⟨⟨2062784818, 4831838208⟩, 29, false⟩]⟩,
  ⟨212, 256, 18, [⟨⟨1001713780, 1207959552⟩, 27, true⟩, ⟨⟨11738836, 14155776⟩, 19, true⟩, ⟨⟨2003415922, 2415919104⟩, 28, true⟩, ⟨⟨211297780, 254803968⟩, 20, true⟩, ⟨⟨19809172, 23887872⟩, 15, true⟩]⟩,
  ⟨237, 256, 18, [⟨⟨1037908, 1119744⟩, 9, false⟩, ⟨⟨52484788, 56623104⟩, 21, false⟩, ⟨⟨4478701915, 4831838208⟩, 29, false⟩, ⟨⟨1594225396, 1719926784⟩, 18, false⟩, ⟨⟨7174014292, 7739670528⟩, 17, true⟩]⟩
]

def leaves : List Leaf := leaves1 ++ leaves2 ++ leaves3 ++ leaves4

def common : ℕ := 256

def covers (t : ℕ) : Bool :=
  leaves.any (fun l => decide (t % l.period = l.seed))

private theorem checkLeaves1 :
    leaves1.all (fun l => decide (Leaf.Valid5 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves2 :
    leaves2.all (fun l => decide (Leaf.Valid5 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves3 :
    leaves3.all (fun l => decide (Leaf.Valid5 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

private theorem checkLeaves4 :
    leaves4.all (fun l => decide (Leaf.Valid5 l ∧ l.seed < l.period ∧ l.period ∣ common)) = true := by
  decide +kernel

theorem leaf_valid {l : Leaf} (mem : l ∈ leaves) :
    Leaf.Valid5 l ∧ l.seed < l.period ∧ l.period ∣ common := by
  unfold leaves at mem
  simp only [List.mem_append] at mem
  rcases mem with (((h | h) | h) | h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves1 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves2 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves3 _ h)
  · exact of_decide_eq_true (List.all_eq_true.mp checkLeaves4 _ h)

private theorem checkMod256 : ∀ r : Fin 256, covers r.val = true := by
  decide +kernel

private theorem covers_mod (t : ℕ) : covers (t % common) = covers t := by
  apply Bool.eq_iff_iff.mpr
  simp only [covers, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, mem, h⟩
    refine ⟨l, mem, ?_⟩
    rwa [Nat.mod_mod_of_dvd t (leaf_valid mem).2.2] at h
  · rintro ⟨l, mem, h⟩
    refine ⟨l, mem, ?_⟩
    rwa [Nat.mod_mod_of_dvd t (leaf_valid mem).2.2]

/-- Every cofactor `t` of row 314 own height 5 lies in some leaf's class. -/
theorem covers_all (t : ℕ) : covers t = true := by
  rw [← covers_mod t]
  exact checkMod256 ⟨t % 256, Nat.mod_lt _ (by decide)⟩

#print axioms safe_at5
#print axioms Leaf.sound5
#print axioms leaf_valid
#print axioms covers_all
end CollatzConjecture.ThreeRow314OwnHeightFiveCertificates

namespace CollatzConjecture.ThreeRow314OwnHeightFiveRank
open TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7 K)
open ThreeHeightSixGateCertificates (Height6 value)
open ThreeRow224HeightSixCertificates (H224six covered)
open ThreeRow314OwnHeightFiveCertificates (H314own5 leaves covers covers_all leaf_valid)
open private full prior_below cheap7_imp_cheap w_cheap7_le
  from Collatz.Community.Ledger.ThreeCompanionSevenRank
open private earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private cap_bound' off_price' from Collatz.Community.Ledger.ThreeRow224HeightSixRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

private instance height6Decidable5 (b : ℕ) : Decidable (Height6 b) := by
  unfold Height6
  infer_instance

private instance h224sixDecidable5 (b : ℕ) : Decidable (H224six b) := by
  unfold H224six
  infer_instance

private instance h314own5Decidable (b : ℕ) : Decidable (H314own5 b) := by
  unfold H314own5
  infer_instance

/-- One-step K-lift of `ThreeRow224HeightSixRank.W` on `H314own5` (row 314 own height 5). -/
def W (b : ℕ) : ℕ :=
  if Cheap7 b ∧ ¬ Height6 b ∧ ¬ H224six b ∧ ¬ H314own5 b then ThreeRow224HeightSixRank.W b
  else K * ThreeRow224HeightSixRank.W b

private theorem raised {b : ℕ} (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b) :
    W b = K * ThreeRow224HeightSixRank.W b := by
  apply ite_eq_right
  intro stay
  rcases scope with bad | yes | yes | yes
  · exact bad stay.1
  · exact stay.2.1 yes
  · exact stay.2.2.1 yes
  · exact stay.2.2.2 yes

private theorem bound (b : ℕ) : W b ≤ K * ThreeRow224HeightSixRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

theorem earlier_below {P : ℕ → Prop} {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeRow224HeightSixRank.W P b := by
  intro c pos unit lt
  apply below c pos unit
  rw [raised scope]
  exact (bound c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < K))

private abbrev cap5 : ℕ :=
  K * (K * (K * 221464253713733114084818657377881155357234379651943905422706614710235088513393768792064))

private theorem cap_bound5 (b : ℕ) : W b ≤ cap5 * rank b := by
  exact (bound b).trans ((Nat.mul_le_mul_left K (cap_bound' b)).trans_eq (Nat.mul_assoc ..).symm)

private theorem off_price5 (b : ℕ) (off : ¬ Bottom b) : W b = cap5 * rank b := by
  have no : ¬ Cheap7 b := by
    rintro (⟨row, _⟩ | ⟨row, _, _, _⟩ | ⟨row, _, _, _⟩)
    · exact off (Or.inl row)
    · exact off (Or.inr (Or.inl row))
    · exact off (Or.inr (Or.inr row))
  rw [raised (Or.inl no), off_price' b off]
  exact (Nat.mul_assoc ..).symm

private theorem h224_ge_comp (b : ℕ) : ThreeCompanionSevenRank.W b ≤ ThreeRow224HeightSixRank.W b := by
  have one : ThreeCompanionSevenRank.W b ≤ ThreeHeightSixRank.W b := by
    unfold ThreeHeightSixRank.W
    split
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left _ (by decide)
  refine one.trans ?_
  unfold ThreeRow224HeightSixRank.W
  split
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left _ (by decide)

private theorem new_receipt {b c : ℕ} (hb : Bottom b) (pos : 0 < b) (height : H314own5 b)
    (cheap : Cheap7 c) (no6 : ¬ Height6 c) (no224 : ¬ H224six c) (no5 : ¬ H314own5 c)
    (size : c ≤ 2 ^ 34 * b) : W c < W b := by
  have fixed : W c = ThreeCompanionSevenRank.W c := by
    unfold W
    rw [ite_eq_left ⟨cheap, no6, no224, no5⟩]
    unfold ThreeRow224HeightSixRank.W
    rw [ite_eq_left ⟨cheap, no6, no224⟩]
    unfold ThreeHeightSixRank.W
    exact ite_eq_left ⟨cheap, no6⟩
  have big : 81 * K * b ≤ W b := by
    rw [raised (Or.inr (Or.inr (Or.inr height))), show 81 * K * b = K * (81 * b) by ring]
    exact Nat.mul_le_mul_left _ ((earlier_floor b hb).trans (h224_ge_comp b))
  have factor : (2102928824402888884224 : ℕ) * 2 ^ 34 < 81 * K := by decide +kernel
  calc
    W c = ThreeCompanionSevenRank.W c := fixed
    _ ≤ 2102928824402888884224 * c := w_cheap7_le c cheap
    _ ≤ 2102928824402888884224 * (2 ^ 34 * b) := Nat.mul_le_mul_left _ size
    _ = (2102928824402888884224 * 2 ^ 34) * b := (Nat.mul_assoc ..).symm
    _ < 81 * K * b := Nat.mul_lt_mul_of_pos_right factor pos
    _ ≤ W b := big

/-- Every cofactor of row 314 own height 5 (`B = 2674 + 9216 * t`) is paid at `W`. -/
theorem h314own5_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (2674 + 9216 * t)) :
    P (2674 + 9216 * t) ↔ P (9 * (2674 + 9216 * t) - 1) := by
  obtain ⟨l, mem, hmod⟩ := List.any_eq_true.mp (covers_all t)
  have eqMod : t % l.period = l.seed := of_decide_eq_true hmod
  have tEq : t = l.seed + l.period * (t / l.period) := by
    have hdiv := Nat.mod_add_div t l.period
    rw [eqMod] at hdiv
    exact hdiv.symm
  have bEq : 2674 + 9216 * t =
      value (ThreeRow314OwnHeightFiveCertificates.Leaf.source5 l) (t / l.period) := by
    unfold value ThreeRow314OwnHeightFiveCertificates.Leaf.source5; dsimp only
    conv_lhs => rw [tEq]
    ring
  have hH : H314own5 (2674 + 9216 * t) := by
    have hquot : (2674 + 9216 * t) / 288 = 9 + 32 * t := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hquot]
      refine ⟨47 + 162 * t, ?_⟩
      change 46 + 162 * (9 + 32 * t) = 32 * (47 + 162 * t)
      omega
    · rw [hquot]
      rintro ⟨u, hu⟩
      change 46 + 162 * (9 + 32 * t) = 64 * u at hu
      omega
  have hbot : Bottom (2674 + 9216 * t) := Or.inr (Or.inr (by omega))
  rw [bEq] at below ⊢
  apply ThreeRow314OwnHeightFiveCertificates.Leaf.sound5 inv (leaf_valid mem).1 (t / l.period)
  intro n cheap no224 no6 no5 npos n9 nle
  apply below n npos n9
  rw [← bEq] at nle ⊢
  exact new_receipt hbot (by omega) hH cheap no6 no224 no5 nle

/-- Global residue agreement at `W` reduces to the three remaining callbacks of
`ThreeRow224HeightSixRank`, with the row 314 own clause lowered from `2^6` to `2^5`. -/
theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2 ^ 8 ∣ 56 + 72 * k →
        ¬ (∃ t : ℕ, k = 9 + 16 * t ∧ covered t = true) →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2 ^ 6 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2 ^ 5 ∣ 46 + 162 * h) ∨ (2 ^ 7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨row224, row303, row314⟩ n positive unit
  apply agreement_of_rank_change inv (W := W) (M := cap5) (by decide +kernel)
    (fun c _ _ => cap_bound5 c) (fun b _ _ off => off_price5 b off) ?_ positive unit
  intro b _ _ _ bottom below
  rcases bottom with row | row | row
  · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
    by_cases high : 2 ^ 8 ∣ 56 + 72 * k
    · have outside : ¬ Cheap7 (244 + 288 * k) := by
        rintro (⟨_, lo⟩ | ⟨bad, _, _, _⟩ | ⟨bad, _, _, _⟩)
        · apply lo
          simpa only [show (244 + 288 * k) / 288 = k by omega] using high
        · omega
        · omega
      obtain ⟨m, e⟩ := high
      exact ThreeDeepDropRank.q224_from8 inv k 8 m le_rfl e
        (prior_below (full _ outside)
          (ThreeHeightSixRank.earlier_below (Or.inl outside)
            (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
              (earlier_below (Or.inl outside) below))))
    · by_cases hcov : ∃ t : ℕ, k = 9 + 16 * t ∧ covered t = true
      · obtain ⟨t, hk, hit⟩ := hcov
        have h6 : H224six (244 + 288 * k) := by
          have hquot : (244 + 288 * k) / 288 = k := by omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [hquot, hk]
            refine ⟨11 + 18 * t, ?_⟩
            change 56 + 72 * (9 + 16 * t) = 64 * (11 + 18 * t)
            omega
          · rw [hquot, hk]
            rintro ⟨u, hu⟩
            change 56 + 72 * (9 + 16 * t) = 128 * u at hu
            omega
        have lower := earlier_below (Or.inr (Or.inr (Or.inl h6))) below
        have hb : 244 + 288 * k = 2836 + 4608 * t := by rw [hk]; ring
        rw [hb] at lower ⊢
        exact ThreeRow224HeightSixRank.h224six_covered_paid inv t hit lower
      · exact row224 k high hcov below
  · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
    by_cases top : 2 ^ 7 ∣ 272 + 432 * i
    · have outside : ¬ Cheap7 (91 + 144 * i) := by
        rintro (⟨bad, _⟩ | ⟨_, lo, _, _⟩ | ⟨bad, _, _, _⟩)
        · omega
        · apply lo
          simpa only [show 3 * (91 + 144 * i) - 1 = 272 + 432 * i by omega] using top
        · omega
      obtain ⟨m, e⟩ := top
      exact ThreeDeepShiftRank.q303_from7 inv i 7 m le_rfl e
        (prior_below (full _ outside)
          (ThreeHeightSixRank.earlier_below (Or.inl outside)
            (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
              (earlier_below (Or.inl outside) below))))
    · by_cases mid : 2 ^ 6 ∣ 272 + 432 * i
      · have shape : 3 * (91 + 144 * i) - 1 = 272 + 432 * i := by omega
        have h6 : Height6 (91 + 144 * i) := ⟨by omega, by rwa [shape], by rwa [shape]⟩
        exact ThreeHeightSixRank.height6_paid inv h6
          (ThreeRow224HeightSixRank.earlier_below (Or.inr (Or.inl h6))
            (earlier_below (Or.inr (Or.inl h6)) below))
      · by_cases mark : i % 576 = 76
        · have outside := fun hc => nc_mark i mark (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside)
            (ThreeHeightSixRank.earlier_below (Or.inl outside)
              (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
                (earlier_below (Or.inl outside) below)))
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u, hu⟩ : ∃ u, i = 76 + 576 * u := ⟨i / 576, by omega⟩
          have hb : 91 + 144 * i = 11035 + 82944 * u := by omega
          rw [hb] at bt ⊢
          exact selected_paid inv u bt
        · by_cases nine : Nine (91 + 144 * i)
          · have outside := fun hc => nc_nine i nine (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ outside)
              (ThreeHeightSixRank.earlier_below (Or.inl outside)
                (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
                  (earlier_below (Or.inl outside) below)))
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_nine i nine)) bd
            have b9 := all_prior_below (full_nine i nine) ba
            exact nine_paid inv _ nine b9
          · exact row303 i mid mark nine below
  · obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
    have cursor : (82 + 288 * h) / 288 = h := by omega
    by_cases own : 2 ^ 6 ∣ 46 + 162 * h
    · have outside : ¬ Cheap7 (82 + 288 * h) := by
        rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, lo, _, _⟩)
        · omega
        · omega
        · exact lo (by rwa [cursor])
      obtain ⟨m, e⟩ := own
      exact ThreeDeepShiftRank.q314_from6 inv h 6 m le_rfl e
        (prior_below (full _ outside)
          (ThreeHeightSixRank.earlier_below (Or.inl outside)
            (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
              (earlier_below (Or.inl outside) below))))
    · by_cases own5 : 2 ^ 5 ∣ 46 + 162 * h
      · obtain ⟨u, hu⟩ := own5
        have hmod : h % 32 = 9 := by
          have not64 : ¬ (46 + 162 * h) % 64 = 0 := fun z => own (Nat.dvd_of_mod_eq_zero z)
          change 46 + 162 * h = 32 * u at hu
          omega
        obtain ⟨t, ht⟩ : ∃ t, h = 9 + 32 * t := ⟨h / 32, by omega⟩
        have hb : 82 + 288 * h = 2674 + 9216 * t := by rw [ht]; ring
        rw [hb] at below ⊢
        exact h314own5_paid inv t below
      · by_cases comp : 2 ^ 7 ∣ 56 + 216 * h
        · have outside : ¬ Cheap7 (82 + 288 * h) := by
            rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, _, lo, _⟩)
            · omega
            · omega
            · exact lo (by rwa [cursor])
          obtain ⟨m, e⟩ := comp
          exact ThreeCompanionSevenRank.companion_from7 inv h 7 m le_rfl e
            (ThreeHeightSixRank.earlier_below (Or.inl outside)
              (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
                (earlier_below (Or.inl outside) below)))
        · by_cases seed : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19
          · rcases seed with ⟨g, w, e, phase⟩
            have notSeed : (82 + 288 * h) % 9437184 ≠ 6010930 := by
              have div : 256 ∣ 4 ^ (g + 11) := by
                have d := Nat.pow_dvd_pow (4 : ℕ) (by omega : 4 ≤ g + 11)
                norm_num at d
                exact d
              obtain ⟨z, hz⟩ := div
              rw [hz, Nat.mul_assoc] at e
              omega
            have outside := fun hc => nc_seed h g w e (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ outside)
              (ThreeHeightSixRank.earlier_below (Or.inl outside)
                (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
                  (earlier_below (Or.inl outside) below)))
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w e)) bd
            have b9 := all_prior_below (full314_of_ns h notSeed) ba
            have bt := nine_prior_below (nine_full314 h notSeed) b9
            have bs := original_below (scale314 h) bt
            exact seed_paid inv h g w e phase bs
          · exact row314 h (fun bad => bad.elim own5 (fun rest => rest.elim comp seed)) below

#print axioms earlier_below
#print axioms h314own5_paid
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRow314OwnHeightFiveRank
