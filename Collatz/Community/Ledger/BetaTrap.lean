import Mathlib

/-!
# Beta trap and leaf ratios (standalone conditional)

Part `lean-d72e7d6e2c9d`, from think116 ("Can the earlier purchase condition
always use a nearby external partner?"), §§1--4 and delegation 1.

Standalone: the landed/computational inputs that are not reproved here are
explicit hypotheses or explicit data:

* `Supports` is given abstractly through an invariant predicate class, a
  respect relation and a conclusion relation `Q`.  Pairing of `b` and `c`
  is the hypothesis that every invariant `P` has `Q P b ↔ Q P c`
  (arm meetings in think116 §2(a)); finiteness of the first support price
  is the hypothesis that some support level exists (think116: level
  `W x + 1` works trivially).
* The previous weight is modelled by `vOf W β x = if β ≤ x then x else W x`,
  i.e. the prepayment criterion of think116 §2(b) is built in, with the
  physical floor `x ≤ W x` as an explicit hypothesis where used.
* `β ≤ v c` for a partner (think116 §2(c): `¬Live` forces `β ≤ v`, and
  `r = e c = 2β`) is an explicit hypothesis where used.
* The 285 leaves of `Row314ExternalPartners.all_partners` are embedded as
  explicit data `leaves` (leaf `(r, m, C, Wslope)` gives
  `b = 82 + 576 * (r + m * t)`, `c = C + Wslope * t`); the endpoint ratio
  inequalities and residue conditions are then proved by `decide`, and the
  bounds for all `t` follow by linear interpolation between the endpoints.
  That these leaves indeed give external partners of every `b ∈ H` is the
  landed input, not reproved here.

What is proved: paired points have a common first support price `β`
(`beta_eq_of_paired`); the exact trap equivalence -- a partner fails
(`v c < v b`) iff `v c` lies in the trap interval `[β, v b)`, failure
splits into the prepaying mode (P) `β ≤ c = v c < v b` and the
non-prepaying mode (N) `c < β ≤ v c = W c < v b`, and failure forces
`b < β` (`partner_fails_iff`, `partner_fails_cases`,
`partner_fails_imp_lt_beta`); any partner with `v b ≤ c` rescues
(`rescue_of_le`), so nearby purchase is equivalent to a partner in the
window whose value lies outside the trap interval
(`nearby_iff_outside_trap`); the `β/r/e`/prepayment identities alone do
not exclude the trap (`trap_model`: think116 §4's abstract model); and
every one of the 285 leaves satisfies, for all `t`,
`2106 * b < 1000 * c` and `c < 245483 * b`, hence `b < c ≤ 2^24 * b`
with `c % 576 ≠ 82` and `c % 9 = 1` (`leaf_ratio_bounds`).

## Why this does not discharge `noDivergentOrbit` / `noNontrivialCycle`

Everything here concerns the complementary, already-settled case
`¬Live b`, where purchase is already known with a far witness; this file
only localises that witness to the window `(b, 2^24 * b]` modulo the trap
interval.  The Row314 callbacks quantify over Source `h`, i.e. Live buyers
`parent h`, under `Below rank ReachesOne` (`Remaining`, equivalent via
`open_steps_iff` to `NoNontrivialCycle ∧ NoDivergentOrbit`); for Live `b`
every external partner has `e c = e b + 1`, so no partner purchases it,
and deciding whether the trap is empty is the same support question that
defines Source.  Neither callback is claimed.
-/

namespace CollatzConjecture.BetaTrap

/-! ## Common first support price -/

/-- `Supports Q Inv Resp x k`: every invariant predicate `P` respecting
level `k` satisfies `Q P x`.  In the application `Resp P k` says `P`
respects eligible comparisons of tariff cost `< k`. -/
def Supports (Q : (ℕ → Prop) → ℕ → Prop) (Inv : (ℕ → Prop) → Prop)
    (Resp : (ℕ → Prop) → ℕ → Prop) (x k : ℕ) : Prop :=
  ∀ P, Inv P → Resp P k → Q P x

/-- Paired points support at exactly the same levels. -/
theorem supports_iff_of_paired {Q : (ℕ → Prop) → ℕ → Prop}
    {Inv : (ℕ → Prop) → Prop} {Resp : (ℕ → Prop) → ℕ → Prop}
    {b c : ℕ} (hpair : ∀ P, Inv P → (Q P b ↔ Q P c)) (k : ℕ) :
    Supports Q Inv Resp b k ↔ Supports Q Inv Resp c k := by
  constructor <;> intro h P hP hR
  · exact (hpair P hP).mp (h P hP hR)
  · exact (hpair P hP).mpr (h P hP hR)

/-- The first support price `β x`: least `k` with `Supports … x k`,
given that some support level exists. -/
noncomputable def beta (Q : (ℕ → Prop) → ℕ → Prop) (Inv : (ℕ → Prop) → Prop)
    (Resp : (ℕ → Prop) → ℕ → Prop) (x : ℕ)
    (h : ∃ k, Supports Q Inv Resp x k) : ℕ := by
  classical
  exact Nat.find h

theorem beta_spec {Q : (ℕ → Prop) → ℕ → Prop} {Inv : (ℕ → Prop) → Prop}
    {Resp : (ℕ → Prop) → ℕ → Prop} {x : ℕ}
    (h : ∃ k, Supports Q Inv Resp x k) :
    Supports Q Inv Resp x (beta Q Inv Resp x h) := by
  classical
  unfold beta
  exact Nat.find_spec h

theorem beta_min {Q : (ℕ → Prop) → ℕ → Prop} {Inv : (ℕ → Prop) → Prop}
    {Resp : (ℕ → Prop) → ℕ → Prop} {x k : ℕ}
    (h : ∃ k, Supports Q Inv Resp x k) (hk : Supports Q Inv Resp x k) :
    beta Q Inv Resp x h ≤ k := by
  classical
  unfold beta
  exact Nat.find_min' h hk

/-- Paired points have a common first support price. -/
theorem beta_eq_of_paired {Q : (ℕ → Prop) → ℕ → Prop}
    {Inv : (ℕ → Prop) → Prop} {Resp : (ℕ → Prop) → ℕ → Prop}
    {b c : ℕ} (hpair : ∀ P, Inv P → (Q P b ↔ Q P c))
    (hb : ∃ k, Supports Q Inv Resp b k)
    (hc : ∃ k, Supports Q Inv Resp c k) :
    beta Q Inv Resp b hb = beta Q Inv Resp c hc := by
  apply le_antisymm
  · exact beta_min hb ((supports_iff_of_paired hpair _).mpr (beta_spec hc))
  · exact beta_min hc ((supports_iff_of_paired hpair _).mp (beta_spec hb))

/-! ## Prepayment and the trap interval -/

/-- Previous weight at a point with first support price `β`:
prepays to `x` iff `β ≤ x`, else pays the tariff `W x`. -/
def vOf (W : ℕ → ℕ) (β x : ℕ) : ℕ := if β ≤ x then x else W x

theorem vOf_of_le {W : ℕ → ℕ} {β x : ℕ} (h : β ≤ x) : vOf W β x = x :=
  if_pos h

theorem vOf_of_lt {W : ℕ → ℕ} {β x : ℕ} (h : x < β) : vOf W β x = W x :=
  if_neg (not_le.mpr h)

/-- Physical floor: `x ≤ vOf W β x`, given `x ≤ W x`. -/
theorem le_vOf {W : ℕ → ℕ} {β x : ℕ} (hfloor : x ≤ W x) : x ≤ vOf W β x := by
  unfold vOf
  split
  · exact le_rfl
  · exact hfloor

/-- Exact trap equivalence: given `β ≤ v c` (the `¬Live` input), the
partner fails iff `v c` lies in the trap interval `[β, v b)`. -/
theorem partner_fails_iff {β vb vc : ℕ} (hβ : β ≤ vc) :
    vc < vb ↔ β ≤ vc ∧ vc < vb :=
  ⟨fun h => ⟨hβ, h⟩, fun h => h.2⟩

/-- Failure splits into mode (P) prepaying and mode (N) non-prepaying. -/
theorem partner_fails_cases {W : ℕ → ℕ} {β b c : ℕ}
    (hβ : β ≤ vOf W β c) (hfail : vOf W β c < vOf W β b) :
    (β ≤ c ∧ vOf W β c = c ∧ β ≤ vOf W β c ∧ vOf W β c < vOf W β b) ∨
    (c < β ∧ vOf W β c = W c ∧ β ≤ vOf W β c ∧ vOf W β c < vOf W β b) := by
  by_cases h : β ≤ c
  · exact Or.inl ⟨h, vOf_of_le h, hβ, hfail⟩
  · have h' : c < β := not_le.mp h
    exact Or.inr ⟨h', vOf_of_lt h', hβ, hfail⟩

/-- Failure forces `b < β`: `b` itself does not prepay. -/
theorem partner_fails_imp_lt_beta {W : ℕ → ℕ} {β b c : ℕ}
    (hfloor : c ≤ W c) (hbc : b < c)
    (hfail : vOf W β c < vOf W β b) : b < β := by
  by_contra h
  have hb : vOf W β b = b := vOf_of_le (not_lt.mp h)
  have hc : c ≤ vOf W β c := le_vOf hfloor
  omega

/-- Any partner at or above `v b` rescues: `v b ≤ v c`. -/
theorem rescue_of_le {W : ℕ → ℕ} {β b c : ℕ}
    (hfloor : c ≤ W c) (h : vOf W β b ≤ c) : vOf W β b ≤ vOf W β c :=
  le_trans h (le_vOf hfloor)

/-- Rank drop: if `e c = 2β`, `e b = 2 * v b + 1` and `β ≤ v b`
(the `¬Live` identities), then `e c < e b`. -/
theorem rank_lt {β vb ec eb : ℕ} (hc : ec = 2 * β) (hb : eb = 2 * vb + 1)
    (hβ : β ≤ vb) : ec < eb := by omega

/-- Nearby purchase in the window `(b, 2^24 * b]` is equivalent to a
partner in the window whose value lies outside the trap interval
`[β, v b)`, given `β ≤ v c` for every partner. -/
theorem nearby_iff_outside_trap {W : ℕ → ℕ} {β b : ℕ}
    {Partner : ℕ → ℕ → Prop}
    (hβ : ∀ c, Partner b c → β ≤ vOf W β c) :
    (∃ c, Partner b c ∧ b < c ∧ c ≤ 2 ^ 24 * b ∧ vOf W β b ≤ vOf W β c) ↔
    (∃ c, Partner b c ∧ b < c ∧ c ≤ 2 ^ 24 * b ∧
      ¬ (β ≤ vOf W β c ∧ vOf W β c < vOf W β b)) := by
  constructor
  · rintro ⟨c, hp, h1, h2, h3⟩
    exact ⟨c, hp, h1, h2, fun h => absurd h.2 (not_lt.mpr h3)⟩
  · rintro ⟨c, hp, h1, h2, h3⟩
    refine ⟨c, hp, h1, h2, ?_⟩
    by_contra hlt
    exact h3 ⟨hβ c hp, not_le.mp hlt⟩

/-- The `β`/rank/prepayment identities alone do not exclude the trap:
think116 §4's abstract model (`b = 82`, `β = 1000`, `c = 2000`,
`v b = 10^6`, `v c = c`) satisfies every identity used above yet the
nearby partner fails.  This is a conditional obstruction, not an actual
counterexample for the real tariff. -/
theorem trap_model :
    ∃ β b c vb vc : ℕ, b < c ∧ c ≤ 2 ^ 24 * b ∧ β ≤ c ∧ vc = c ∧
      β ≤ vc ∧ vc < vb ∧ 2 * β < 2 * vb + 1 ∧ b < β :=
  ⟨1000, 82, 2000, 10 ^ 6, 2000, by norm_num⟩

/-! ## The 285 leaves and their ratio bounds -/

/-- A leaf `(r, m, C, Wslope)`: `b = 82 + 576 * (r + m * t)`,
`c = C + Wslope * t` for `t ≥ 0`. -/
abbrev Leaf := ℕ × ℕ × ℕ × ℕ

/-- The 285 leaves of `Row314ExternalPartners.all_partners`, as data. -/
def leaves : List Leaf :=
  [(9, 243, 177517, 4718592),
   (90, 729, 1166923, 9437184),
   (333, 729, 34501222, 75497472),
   (576, 2187, 1243063, 4718592),
   (1305, 2187, 45054838, 75497472),
   (2034, 2187, 140441320, 150994944),
   (171, 243, 207703, 294912),
   (36, 81, 263179, 589824),
   (63, 81, 1839142, 2359296),
   (45, 243, 876574, 4718592),
   (126, 729, 13063699, 75497472),
   (369, 729, 4778686, 9437184),
   (612, 729, 3962206, 4718592),
   (207, 729, 1340767, 4718592),
   (450, 729, 23309065, 37748736),
   (693, 2187, 765695188, 2415919104),
   (1422, 2187, 392750389, 603979776),
   (2151, 2187, 148519243, 150994944),
   (240, 729, 99479458, 301989888),
   (483, 2187, 16678558, 75497472),
   (1212, 2187, 2678040757, 4831838208),
   (1941, 2187, 4288653496, 4831838208),
   (726, 6561, 2139066064, 19327352832),
   (2913, 6561, 1072689508, 2415919104),
   (5100, 6561, 60095868364, 77309411328),
   (1455, 2187, 12859646698, 19327352832),
   (2184, 2187, 38604195298, 38654705664),
   (24, 81, 1406386, 4718592),
   (51, 729, 5296474, 75497472),
   (294, 2187, 162465589, 1207959552),
   (1023, 2187, 565118614, 1207959552),
   (1752, 2187, 483885973, 603979776),
   (537, 729, 27814060, 37748736),
   (132, 243, 41055157, 75497472),
   (213, 243, 33110488, 37748736),
   (78, 243, 6069484, 18874368),
   (159, 243, 197775082, 301989888),
   (0, 27, 388, 73728),
   (18, 81, 264214, 1179648),
   (72, 81, 1050643, 1179648),
   (3, 9, 25741, 73728),
   (6, 81, 715618, 9437184),
   (33, 243, 164750905, 1207959552),
   (114, 243, 4432852, 9437184),
   (195, 243, 30314260, 37748736),
   (60, 81, 437941, 589824),
   (15, 27, 20674, 36864),
   (28, 243, 34973749, 301989888),
   (109, 729, 5651542, 37748736),
   (352, 729, 2279305, 4718592),
   (595, 2187, 82179622, 301989888),
   (1324, 6561, 975162349, 4831838208),
   (3511, 6561, 1292887540, 2415919104),
   (5698, 6561, 524548450, 603979776),
   (2053, 2187, 36288798562, 38654705664),
   (190, 729, 1260268426, 4831838208),
   (433, 729, 11214379, 18874368),
   (676, 729, 8752915, 9437184),
   (577, 19683, 141678451, 4831838208),
   (7138, 19683, 3504582316, 9663676416),
   (13699, 19683, 26903231398, 38654705664),
   (2764, 6561, 254456011, 603979776),
   (4951, 19683, 38893447918, 154618822656),
   (11512, 19683, 5652066025, 9663676416),
   (18073, 19683, 8873291494, 9663676416),
   (1306, 2187, 2885718547, 4831838208),
   (2035, 2187, 562041442, 603979776),
   (172, 729, 71310178, 301989888),
   (415, 729, 5374171, 9437184),
   (658, 2187, 90878923, 301989888),
   (1387, 6561, 31923703, 150994944),
   (3574, 6561, 658042840, 1207959552),
   (5761, 19683, 11314090594, 38654705664),
   (12322, 19683, 193591939978, 309237645312),
   (18883, 19683, 2317743397, 2415919104),
   (2116, 2187, 584411032, 603979776),
   (19, 729, 1982413, 75497472),
   (262, 729, 13899896596, 38654705664),
   (505, 729, 209256238, 301989888),
   (100, 243, 3889126, 9437184),
   (181, 729, 4689901, 18874368),
   (424, 6561, 19522423, 301989888),
   (2611, 6561, 961485751, 2415919104),
   (4798, 6561, 110424502, 150994944),
   (1153, 2187, 159230566, 301989888),
   (1882, 2187, 4158301771, 4831838208),
   (667, 729, 17272819, 18874368),
   (1, 81, 16633, 1179648),
   (55, 81, 6424516, 9437184),
   (10, 243, 196939, 4718592),
   (91, 729, 9438949, 75497472),
   (334, 729, 276838084, 603979776),
   (37, 81, 1081837, 2359296),
   (64, 243, 2491030, 9437184),
   (145, 243, 45094069, 75497472),
   (226, 243, 70259896, 75497472),
   (46, 81, 21503764, 37748736),
   (73, 243, 710137, 2359296),
   (154, 243, 11972557, 18874368),
   (235, 243, 9132013, 9437184),
   (7, 729, 47338948, 4831838208),
   (250, 2187, 276325282, 2415919104),
   (979, 2187, 16900489, 37748736),
   (1708, 6561, 1257958675, 4831838208),
   (3895, 6561, 5737142827, 9663676416),
   (6082, 6561, 35833473208, 38654705664),
   (493, 729, 6537128842, 9663676416),
   (88, 729, 2336839444, 19327352832),
   (331, 729, 274352824, 603979776),
   (574, 729, 118919854, 150994944),
   (169, 729, 70067548, 301989888),
   (412, 6561, 303521500, 4831838208),
   (2599, 6561, 15313073896, 38654705664),
   (4786, 6561, 881186743, 1207959552),
   (1141, 2187, 1260588619, 2415919104),
   (1870, 2187, 33054319828, 38654705664),
   (655, 729, 67848535, 75497472),
   (358, 6561, 515143, 9437184),
   (2545, 6561, 14994928162, 38654705664),
   (4732, 6561, 27226396, 37748736),
   (1087, 2187, 2401872589, 4831838208),
   (1816, 19683, 445831624, 4831838208),
   (8377, 19683, 257055562, 603979776),
   (14938, 19683, 114595534, 150994944),
   (4003, 6561, 188678902114, 309237645312),
   (6190, 19683, 1519573492, 4831838208),
   (12751, 19683, 3130186330, 4831838208),
   (19312, 19683, 4740798925, 4831838208),
   (115, 2187, 16280892244, 309237645312),
   (844, 2187, 466250419, 1207959552),
   (1573, 6561, 36204310, 150994944),
   (3760, 19683, 461525176, 2415919104),
   (10321, 19683, 1266831541, 2415919104),
   (16882, 19683, 1036068922, 1207959552),
   (5947, 6561, 136867618, 150994944),
   (601, 729, 15564025, 18874368),
   (16, 243, 78364, 1179648),
   (97, 243, 3772621, 9437184),
   (178, 729, 9224470, 37748736),
   (421, 2187, 29076499, 150994944),
   (1150, 2187, 9926020, 18874368),
   (1879, 2187, 129739798, 150994944),
   (664, 2187, 1467319528, 4831838208),
   (1393, 2187, 192370726, 301989888),
   (2122, 2187, 73258507, 75497472),
   (43, 2187, 5957218, 301989888),
   (772, 2187, 53310259, 150994944),
   (1501, 2187, 414567694, 603979776),
   (286, 6561, 26341102, 603979776),
   (2473, 6561, 113833846, 301989888),
   (4660, 6561, 857988568, 1207959552),
   (1015, 2187, 140174983, 301989888),
   (1744, 2187, 240838246, 301989888),
   (529, 729, 13699891, 18874368),
   (448, 2187, 7735159, 37748736),
   (1177, 6561, 216726139, 1207959552),
   (3364, 6561, 2477517292, 4831838208),
   (5551, 19683, 21803360149, 77309411328),
   (12112, 19683, 5946645556, 9663676416),
   (18673, 59049, 24447655900, 77309411328),
   (38356, 59049, 392323906, 603979776),
   (58039, 59049, 18996815863, 19327352832),
   (1906, 2187, 1052831602, 1207959552),
   (691, 59049, 56554489, 4831838208),
   (20374, 59049, 6668668909, 19327352832),
   (40057, 59049, 26222239693, 38654705664),
   (7252, 19683, 28484419348, 77309411328),
   (13813, 19683, 6781777894, 9663676416),
   (2878, 6561, 16956825364, 38654705664),
   (5065, 19683, 621702649, 2415919104),
   (11626, 19683, 11416072249, 19327352832),
   (18187, 19683, 8929261549, 9663676416),
   (124, 243, 1205299, 2359296),
   (205, 729, 10622566, 37748736),
   (1420, 6561, 261465337, 1207959552),
   (3607, 19683, 442745677, 2415919104),
   (10168, 19683, 319501332172, 618475290624),
   (16729, 19683, 262829877301, 309237645312),
   (5794, 6561, 8534173636, 9663676416),
   (2149, 2187, 74190574, 75497472),
   (70, 2187, 2421388, 75497472),
   (799, 2187, 55174393, 150994944),
   (1528, 2187, 844048324, 1207959552),
   (313, 2187, 86479876, 603979776),
   (1042, 2187, 1151226028, 2415919104),
   (1771, 2187, 61141645, 75497472),
   (556, 729, 28797904, 37748736),
   (151, 729, 3913192, 18874368),
   (394, 729, 2612388880, 4831838208),
   (637, 2187, 21994795, 75497472),
   (1366, 2187, 11790154, 18874368),
   (2095, 6561, 96435253, 301989888),
   (4282, 6561, 394197094, 603979776),
   (6469, 6561, 4764189880, 4831838208),
   (232, 243, 2253880, 2359296),
   (403, 19683, 197928856, 9663676416),
   (6964, 19683, 1709577163, 4831838208),
   (13525, 19683, 13280759704, 19327352832),
   (2590, 6561, 119219131, 301989888),
   (4777, 6561, 109941211, 150994944),
   (1132, 6561, 52110262, 301989888),
   (3319, 6561, 4888754020, 9663676416),
   (5506, 6561, 519038700688, 618475290624),
   (1861, 6561, 685317592, 2415919104),
   (4048, 6561, 372655990, 603979776),
   (6235, 6561, 4591860580, 4831838208),
   (727, 59049, 476002441, 38654705664),
   (20410, 59049, 13360904173, 38654705664),
   (40093, 59049, 6561451513, 9663676416),
   (7288, 19683, 1789113619, 4831838208),
   (13849, 19683, 108791242516, 154618822656),
   (2914, 6561, 2146115332, 4831838208),
   (5101, 6561, 234795502, 301989888),
   (1456, 2187, 100535014, 150994944),
   (2185, 6561, 50288887, 150994944),
   (4372, 6561, 1609928578, 2415919104),
   (6559, 6561, 9660940111, 9663676416),
   (34, 243, 21215242, 150994944),
   (196, 2187, 13867069204, 154618822656),
   (925, 2187, 15968422, 37748736),
   (1654, 2187, 14618285578, 19327352832),
   (439, 729, 1455325237, 2415919104),
   (682, 729, 2207647, 2359296),
   (61, 81, 14247172, 18874368),
   (25, 81, 366157, 1179648),
   (52, 81, 6075010, 9437184),
   (79, 243, 1536787, 4718592),
   (160, 729, 16584805, 75497472),
   (646, 729, 33458221, 37748736),
   (241, 729, 24973426, 75497472),
   (484, 729, 6267403, 9437184),
   (56, 729, 5814253, 75497472),
   (299, 729, 61960132, 150994944),
   (542, 729, 14036473, 18874368),
   (137, 243, 42608692, 75497472),
   (218, 2187, 3765241, 37748736),
   (947, 2187, 130785229, 301989888),
   (1676, 2187, 115724269, 150994944),
   (461, 729, 47757286, 75497472),
   (704, 729, 583384852, 603979776),
   (11, 729, 9231256, 603979776),
   (254, 6561, 23395348, 603979776),
   (2441, 6561, 224721901, 603979776),
   (4628, 6561, 1704194092, 2415919104),
   (983, 2187, 543025126, 1207959552),
   (1712, 2187, 29552446, 37748736),
   (497, 729, 6435694, 9437184),
   (92, 729, 19085113, 150994944),
   (335, 729, 1084636, 2359296),
   (578, 729, 239496652, 301989888),
   (173, 2187, 382531168, 4831838208),
   (902, 2187, 62285734, 150994944),
   (1631, 2187, 7038586, 9437184),
   (416, 729, 86193892, 150994944),
   (659, 729, 4266424, 4718592),
   (2, 81, 15598, 589824),
   (29, 243, 1131769, 9437184),
   (110, 243, 34219972, 75497472),
   (191, 243, 29692954, 37748736),
   (38, 81, 138871, 294912),
   (65, 243, 316234, 1179648),
   (146, 243, 22702393, 37748736),
   (227, 2187, 7841188, 75497472),
   (956, 2187, 16503499, 37748736),
   (1685, 2187, 232691302, 301989888),
   (470, 729, 12172339, 18874368),
   (713, 729, 36927604, 37748736),
   (20, 27, 220006, 294912),
   (8, 243, 632422, 18874368),
   (89, 729, 9231832, 75497472),
   (332, 729, 8599411, 18874368),
   (575, 729, 14890870, 18874368),
   (170, 243, 1651915, 2359296),
   (35, 81, 511795, 1179648),
   (62, 81, 1810018, 2359296),
   (17, 27, 93619, 147456),
   (26, 81, 761446, 2359296),
   (53, 243, 8255332, 37748736),
   (134, 243, 1302391, 2359296),
   (215, 243, 66842308, 75497472),
   (80, 243, 3112408, 9437184),
   (161, 243, 1564534, 2359296),
   (242, 243, 4701934, 4718592),
   (4, 9, 16966, 36864),
   (5, 9, 10531, 18432)]

set_option maxRecDepth 8192 in
theorem leaves_length : leaves.length = 285 := by decide

set_option maxRecDepth 8192 in
/-- Endpoint ratio and residue conditions for every leaf: at `t = 0`
(`C` vs `82 + 576 * r`) and in the slope (`Wslope` vs `576 * m`), the
ratio `c / b` lies strictly between `2106 / 1000` and `245483`, and the
partner residue is external and eligible. -/
theorem leaves_endpoints :
    ∀ l ∈ leaves,
      2106 * (82 + 576 * l.1) < 1000 * l.2.2.1 ∧
      2106 * (576 * l.2.1) < 1000 * l.2.2.2 ∧
      l.2.2.1 < 245483 * (82 + 576 * l.1) ∧
      l.2.2.2 < 245483 * (576 * l.2.1) ∧
      l.2.2.1 % 576 ≠ 82 ∧ l.2.2.1 % 9 = 1 ∧
      l.2.2.2 % 576 = 0 ∧ l.2.2.2 % 9 = 0 := by
  decide

/-- Ratio bounds for every leaf and every `t`: `2.106 * b < c <
245483 * b`, hence `b < c ≤ 2^24 * b`, with `c` external
(`c % 576 ≠ 82`) and eligible (`c % 9 = 1`), and `b % 576 = 82`. -/
theorem leaf_ratio_bounds {l : Leaf} (hl : l ∈ leaves) (t : ℕ) :
    let b := 82 + 576 * (l.1 + l.2.1 * t)
    let c := l.2.2.1 + l.2.2.2 * t
    2106 * b < 1000 * c ∧ c < 245483 * b ∧ b < c ∧ c ≤ 2 ^ 24 * b ∧
      b % 576 = 82 ∧ c % 576 ≠ 82 ∧ c % 9 = 1 := by
  obtain ⟨hlo0, hlo1, hhi0, hhi1, hres, h9, hW576, hW9⟩ :=
    leaves_endpoints l hl
  set b := 82 + 576 * (l.1 + l.2.1 * t) with hb
  set c := l.2.2.1 + l.2.2.2 * t with hc
  have hbpos : 0 < b := by omega
  have hlo : 2106 * b < 1000 * c := by
    calc 2106 * b = 2106 * (82 + 576 * l.1) + (2106 * (576 * l.2.1)) * t := by
            rw [hb]; ring
      _ < 1000 * l.2.2.1 + (1000 * l.2.2.2) * t :=
            Nat.add_lt_add_of_lt_of_le hlo0
              (Nat.mul_le_mul_right t hlo1.le)
      _ = 1000 * c := by rw [hc]; ring
  have hhi : c < 245483 * b := by
    calc c = l.2.2.1 + l.2.2.2 * t := hc
      _ < 245483 * (82 + 576 * l.1) + (245483 * (576 * l.2.1)) * t :=
            Nat.add_lt_add_of_lt_of_le hhi0
              (Nat.mul_le_mul_right t hhi1.le)
      _ = 245483 * b := by rw [hb]; ring
  refine ⟨hlo, hhi, by omega, ?_, by omega, ?_, ?_⟩
  · have h1 : 245483 * b ≤ 2 ^ 24 * b :=
      Nat.mul_le_mul_right b (by norm_num)
    omega
  · have : c % 576 = l.2.2.1 % 576 := by
      have h1 : (l.2.2.2 * t) % 576 = 0 := by
        rw [Nat.mul_mod, hW576]; simp
      rw [hc, Nat.add_mod, h1, Nat.add_zero, Nat.mod_mod]
    omega
  · have : c % 9 = l.2.2.1 % 9 := by
      have h1 : (l.2.2.2 * t) % 9 = 0 := by
        rw [Nat.mul_mod, hW9]; simp
      rw [hc, Nat.add_mod, h1, Nat.add_zero, Nat.mod_mod]
    omega

#print axioms beta_eq_of_paired
#print axioms partner_fails_cases
#print axioms nearby_iff_outside_trap
#print axioms leaf_ratio_bounds

end CollatzConjecture.BetaTrap
