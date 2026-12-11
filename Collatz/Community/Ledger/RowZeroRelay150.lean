import Collatz.Community.Ledger.RowZeroRelayCert
import Collatz.Community.Ledger.RowZeroRelayAndFourierCore

/-!
# All 150 deduplicated row-0 upper-arm relay classes with k = o - 1 ≤ 12 (density 704 / 3^12)

Part `lean-a110b8b3f117` (Part 1; source: findings `n-7bce6ed1a6`, building on
`RowZeroRelayCert` and `RowZeroRelayAndFourierCore`).

1. **Generic relay-arm synchronization & single-inequality slope callback (`RelayCert`):**
   For any `r : RelayCert` with `validCert r = true`:
   - `RelayCert.gate_meeting`: `T^[r.i] (rowSource (r.c s)) = T^[1] (rowSource (r.B s))`.
   - `RelayCert.upper_sync`: `T^[j] (9 * r.B s - 1) = T^[j + (r.i - 1)] (9 * r.c s - 1)`
     (exact upper-arm synchronization reducing `(c(B), 9B-1)` to `(c, 9c-1)`).
   - `RelayCert.inherited`: row-0 liveness at `r.B s` implies row-0 liveness at `r.c s`,
     `S (r.B s)`, `S (r.c s)`, and `Meet (upper (r.c s)) (upper (r.B s))`.
   - `RelayCert.callback_of_slopes`: row-0 liveness at `r.B s` plus two single-inequality
     lower-arm slope certificates (`2 * 196609 * 3 ^ oddSteps t X ≤ 2 ^ t`) discharges
     `Q P (r.B s)` at the original sparse rank `V`.
   - `RelayCert.reach_of_slopes`: equivalent wallet-graph reachability in `OriginalWalletGraph`.
2. **Complete `k ≤ 12` (`o ≤ 13`, `i ≤ 20`) relay table `classes150`:**
   - 150 valid, pairwise-disjoint row-0 relay classes covering `704` residues modulo `3^12 = 531441`
     (exact ternary density `704 / 531441 ≈ 1.324700e-3 > 13247 / 10000000`).
   - `classes150_covered_card`: the exact Finset of residues in `Finset.range (3^12)` covered by
     `classes150` has cardinality `704`.
-/

namespace CollatzConjecture.RowZeroRelay150

open Function
open CollatzConjecture.RowZeroRelayCert
open CollatzConjecture.RowZeroRelay881 (row0 sparse_of_liveRay_row0)
open CollatzConjecture.RowZeroRelayAndFourierCore (oddSteps descent_of_slope affordable_of_slope)
open CollatzConjecture.TriplingOneFamilySparseRequests (drops liveRay source parent)
open CollatzConjecture.TriplingMersenneSupport (S)
open CollatzConjecture.OriginalTwoDonorInterval (Affordable)
open CollatzConjecture.OriginalParentReturnWords (Meet)
open CollatzConjecture.OriginalSinglePairReduction (upper Q Invariant)
open CollatzConjecture.OneFamilyChainEndToEnd (V)
open CollatzConjecture.OriginalRowZeroInheritedCallback
  (rowSource row_zero row_callback direct_upper)

local notation "T" => shortcutStep

/-! ## Generic upper-arm synchronization and slope callback for any valid `RelayCert` -/

private theorem step_4x_sub_1 {x : ℕ} (hx : 1 ≤ x) :
    T (4 * x - 1) = 6 * x - 1 := by
  have hodd : (4 * x - 1) % 2 = 1 := by omega
  unfold shortcutStep
  have hne : ¬ Even (4 * x - 1) := by rw [Nat.even_iff]; omega
  simp only [hne, ↓reduceIte]
  omega

private theorem validCert_hi {r : RelayCert} (hv : validCert r = true) : 2 ≤ r.i := by
  unfold validCert at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.1.1.1.1.1

/-- `T^[r.i] (rowSource (r.c s)) = T^[1] (rowSource (r.B s))`. -/
theorem RelayCert.gate_meeting {r : RelayCert} (hv : validCert r = true) (s : ℕ) :
    T^[r.i] (rowSource (r.c s)) = T^[1] (rowSource (r.B s)) := by
  have ⟨_, _, hc_ge, hc_lt⟩ := r.basic_props hv s
  change T^[r.i] (4 * r.c s - 1) = T (4 * r.B s - 1)
  rw [r.gate_iterate hv s, step_4x_sub_1 (by omega)]

/-- Exact upper-arm synchronization for any valid relay certificate:
`T^[j] (9 * r.B s - 1) = T^[j + (r.i - 1)] (9 * r.c s - 1)`. -/
theorem RelayCert.upper_sync {r : RelayCert} (hv : validCert r = true) (s j : ℕ) :
    T^[j] (upper (r.B s)) = T^[j + (r.i - 1)] (upper (r.c s)) := by
  have hi : 1 ≤ r.i := le_trans (by decide : 1 ≤ 2) (validCert_hi hv)
  have h0 : T^[r.i - 1] (upper (r.c s)) = upper (r.B s) :=
    direct_upper hi (RelayCert.gate_meeting hv s)
  rw [← h0, ← iterate_add_apply]

/-- Prefix non-drop for `0 ≤ k ≤ r.i` (including `k = 0`). -/
theorem RelayCert.prefix_live {r : RelayCert} (hv : validCert r = true) (s : ℕ) :
    ∀ k ≤ r.i, rowSource (r.c s) ≤ T^[k] (rowSource (r.c s)) := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact le_rfl
  · exact r.gate_prefix_ge hv s k hkpos hk

/-- Horizon transfer inequality `1 + (rowSource (r.c s)).size ≤ r.i + (rowSource (r.B s)).size`. -/
private theorem RelayCert.horizon_le {r : RelayCert} (hv : validCert r = true) (s : ℕ) :
    1 + (rowSource (r.c s)).size ≤ r.i + (rowSource (r.B s)).size := by
  have hi := validCert_hi hv
  have ⟨_, _, _, hc_lt⟩ := r.basic_props hv s
  have hle : rowSource (r.c s) ≤ rowSource (r.B s) := by unfold rowSource; omega
  have hsz : (rowSource (r.c s)).size ≤ (rowSource (r.B s)).size := Nat.size_le_size hle
  omega

/-- Row-0 liveness at `r.B s` inherits liveness to `r.c s`, sparse membership of both,
and upper-arm meeting. -/
theorem RelayCert.inherited {r : RelayCert} (hv : validCert r = true) (s : ℕ)
    (liveB : drops (rowSource (r.B s)) (rowSource (r.B s)).size (rowSource (r.B s)) = false) :
    drops (rowSource (r.c s)) (rowSource (r.c s)).size (rowSource (r.c s)) = false ∧
      S (r.B s) ∧ S (r.c s) ∧ Meet (upper (r.c s)) (upper (r.B s)) := by
  have ⟨hc_mod, hB_mod, hc_ge, hc_lt⟩ := r.basic_props hv s
  exact row_zero hc_ge hc_lt hB_mod hc_mod liveB
    (RelayCert.gate_meeting hv s) (RelayCert.prefix_live hv s) (RelayCert.horizon_le hv s)

/-- Relay callback on any valid certificate from two `Affordable` lower arms. -/
theorem RelayCert.callback {r : RelayCert} (hv : validCert r = true) (s : ℕ)
    (liveB : drops (rowSource (r.B s)) (rowSource (r.B s)).size (rowSource (r.B s)) = false)
    (parentCash : Affordable (r.B s) (r.B s))
    (childCash : Affordable (r.B s) (r.c s))
    {P : ℕ → Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P (r.B s)) :
    Q P (r.B s) := by
  have ⟨hc_mod, hB_mod, hc_ge, hc_lt⟩ := r.basic_props hv s
  exact row_callback hc_ge hc_lt hB_mod hc_mod liveB
    (RelayCert.gate_meeting hv s) (RelayCert.prefix_live hv s) (RelayCert.horizon_le hv s)
    childCash parentCash inv below

/-- Complete relay `Step` callback on any valid certificate from two single-inequality
lower-arm slope certificates (generalizing `relay881_callback_of_slopes`). -/
theorem RelayCert.callback_of_slopes {r : RelayCert} (hv : validCert r = true) (s tB tC : ℕ)
    (liveB : drops (rowSource (r.B s)) (rowSource (r.B s)).size (rowSource (r.B s)) = false)
    (hB1 : 2 ^ tB ≤ r.B s) (hB2 : 2 ^ tC ≤ r.B s)
    (hslopeB : 2 * 196609 * 3 ^ oddSteps tB (r.B s) ≤ 2 ^ tB)
    (hslopeC : 2 * 196609 * 3 ^ oddSteps tC (r.c s) ≤ 2 ^ tC)
    {P : ℕ → Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P (r.B s)) :
    Q P (r.B s) := by
  have ⟨_, _, hc_ge, hc_lt⟩ := r.basic_props hv s
  have cashB : Affordable (r.B s) (r.B s) :=
    affordable_of_slope (by omega) le_rfl hB1 hslopeB
  have cashC : Affordable (r.B s) (r.c s) :=
    affordable_of_slope (by omega) hc_lt.le hB2 hslopeC
  exact RelayCert.callback hv s liveB cashB cashC inv below

/-- Conversion from `OriginalTwoDonorInterval.Affordable` to `OriginalWalletGraph.Funded`. -/
theorem funded_of_affordable {B X : ℕ} (h : Affordable B X) :
    OriginalWalletGraph.Funded B X := by
  obtain ⟨z, hzpos, hcost, a, b, heq⟩ := h
  exact ⟨z, hzpos, hcost, b, a, heq.symm⟩

/-- Single-inequality slope certificate directly gives `OriginalWalletGraph.Funded`. -/
theorem funded_of_slope {B X t : ℕ} (hXpos : 0 < X) (hXB : X ≤ B) (hB : 2 ^ t ≤ B)
    (hslope : 2 * 196609 * 3 ^ oddSteps t X ≤ 2 ^ t) :
    OriginalWalletGraph.Funded B X :=
  funded_of_affordable (affordable_of_slope hXpos hXB hB hslope)

/-- Equivalence between `liveRay Nat.size row0 B = true` and `drops (rowSource B) ... = false`
for row-0 parents `154 ≤ B ∧ B % 144 = 10`. -/
theorem liveRay_row0_iff_drops {B : ℕ} (hge : 154 ≤ B) (hmod : B % 144 = 10) :
    liveRay Nat.size row0 B = true ↔
      drops (rowSource B) (rowSource B).size (rowSource B) = false := by
  have hguard : 0 < row0.parentStride ∧ row0.parentBase ≤ B ∧ B % 144 = 10 := by
    dsimp [row0]; omega
  have hsrc : source row0 ((B - row0.parentBase) / row0.parentStride) = rowSource B := by
    dsimp [source, row0, rowSource]; omega
  unfold liveRay
  rw [ite_eq_left hguard]
  dsimp only
  rw [hsrc]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hd
    refine ⟨?_, hd⟩
    dsimp [parent, row0]; omega

/-- Wallet-graph reachability on any valid certificate from two single-inequality slope certificates. -/
theorem RelayCert.reach_of_slopes {r : RelayCert} (hv : validCert r = true) (s tB tC : ℕ)
    (liveB : drops (rowSource (r.B s)) (rowSource (r.B s)).size (rowSource (r.B s)) = false)
    (hB1 : 2 ^ tB ≤ r.B s) (hB2 : 2 ^ tC ≤ r.B s)
    (hslopeB : 2 * 196609 * 3 ^ oddSteps tB (r.B s) ≤ 2 ^ tB)
    (hslopeC : 2 * 196609 * 3 ^ oddSteps tC (r.c s) ≤ 2 ^ tC) :
    OriginalWalletGraph.Reach (r.B s)
      (OriginalWalletGraph.vB (r.B s)) (OriginalWalletGraph.vU (r.B s)) := by
  have ⟨_, hB_mod, hc_ge, hc_lt⟩ := r.basic_props hv s
  have hlive : liveRay Nat.size row0 (r.B s) = true :=
    (liveRay_row0_iff_drops (by omega) hB_mod).mpr liveB
  have fB : OriginalWalletGraph.Funded (r.B s) (r.B s) :=
    funded_of_slope (by omega) le_rfl hB1 hslopeB
  have fc : OriginalWalletGraph.Funded (r.B s) (r.c s) :=
    funded_of_slope (by omega) hc_lt.le hB2 hslopeC
  exact r.reach_of_funded hv s hlive fB fc

/-! ## Fast linear-time pairwise-disjointness verifier for lists sorted by `rowIdx % 2187` -/

private def key2187 (r : RelayCert) : ℕ := r.rowIdx % 2187

private def checkSameKey (r : RelayCert) : List RelayCert → Bool
  | [] => true
  | x :: xs =>
      if key2187 r < key2187 x then true
      else decide (key2187 r = key2187 x) && disjointPair r x && checkSameKey r xs

private def sortedDisjoint : List RelayCert → Bool
  | [] => true
  | r :: rs => checkSameKey r rs && sortedDisjoint rs

private theorem key2187_mono :
    ∀ {L : List RelayCert}, sortedDisjoint L = true →
      L.Pairwise (fun r1 r2 => key2187 r1 ≤ key2187 r2)
  | [], _ => List.Pairwise.nil
  | r :: rs, h => by
    simp only [sortedDisjoint, Bool.and_eq_true] at h
    have htail := key2187_mono h.2
    refine List.Pairwise.cons ?_ htail
    have hhead : ∀ x ∈ rs, key2187 r ≤ key2187 x := by
      have h1 : ∀ l : List RelayCert, checkSameKey r l = true →
          l.Pairwise (fun a b => key2187 a ≤ key2187 b) →
          ∀ x ∈ l, key2187 r ≤ key2187 x := by
        intro l
        induction l with
        | nil => intro _ _ _ hx; cases hx
        | cons y ys ih =>
          intro hchk hpw x hx
          simp only [checkSameKey] at hchk
          rcases List.mem_cons.mp hx with rfl | hmem
          · split_ifs at hchk with hlt
            · exact hlt.le
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
              exact hchk.1.1.le
          · split_ifs at hchk with hlt
            · have hyx := (List.pairwise_cons.mp hpw).1 x hmem
              exact le_trans hlt.le hyx
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
              exact ih hchk.2 (List.pairwise_cons.mp hpw).2 x hmem
      exact h1 rs h.1 htail
    exact hhead

private theorem disjointPair_of_key2187_ne {r1 r2 : RelayCert}
    (ho1 : 8 ≤ r1.o) (ho2 : 8 ≤ r2.o) (hne : key2187 r1 ≠ key2187 r2) :
    disjointPair r1 r2 = true := by
  simp only [disjointPair, decide_eq_true_eq]
  intro heq
  have hle : 7 ≤ min (r1.o - 1) (r2.o - 1) := by omega
  have hdvd : 2187 ∣ 3 ^ (min (r1.o - 1) (r2.o - 1)) := by
    rw [show (2187 : ℕ) = 3 ^ 7 by decide]
    exact Nat.pow_dvd_pow 3 hle
  have h1 : r1.rowIdx % 2187 = (r1.rowIdx % 3 ^ min (r1.o - 1) (r2.o - 1)) % 2187 :=
    (Nat.mod_mod_of_dvd r1.rowIdx hdvd).symm
  have h2 : r2.rowIdx % 2187 = (r2.rowIdx % 3 ^ min (r1.o - 1) (r2.o - 1)) % 2187 :=
    (Nat.mod_mod_of_dvd r2.rowIdx hdvd).symm
  exact hne (by unfold key2187; rw [h1, heq, ← h2])

private theorem pairwiseDisjoint_of_sortedDisjoint :
    ∀ {L : List RelayCert},
      (∀ r ∈ L, 8 ≤ r.o) →
      sortedDisjoint L = true →
      pairwiseDisjoint L = true
  | [], _, _ => rfl
  | r :: rs, ho, hsd => by
    simp only [sortedDisjoint, Bool.and_eq_true] at hsd
    have hr8 := ho r List.mem_cons_self
    have hrs8 : ∀ x ∈ rs, 8 ≤ x.o := fun x hx => ho x (List.mem_cons_of_mem r hx)
    have hpw := key2187_mono hsd.2
    have hall : rs.all (disjointPair r) = true := by
      rw [List.all_eq_true]
      have hstep : ∀ l : List RelayCert,
          (∀ x ∈ l, 8 ≤ x.o) →
          checkSameKey r l = true →
          l.Pairwise (fun a b => key2187 a ≤ key2187 b) →
          ∀ x ∈ l, disjointPair r x = true := by
        intro l
        induction l with
        | nil => intro _ _ _ _ hx; cases hx
        | cons y ys ih =>
          intro hl8 hchk hpwl x hx
          simp only [checkSameKey] at hchk
          split_ifs at hchk with hlt
          · rcases List.mem_cons.mp hx with rfl | hmem
            · exact disjointPair_of_key2187_ne hr8 (hl8 x List.mem_cons_self) (Nat.ne_of_lt hlt)
            · have hyx := (List.pairwise_cons.mp hpwl).1 x hmem
              exact disjointPair_of_key2187_ne hr8 (hl8 x (List.mem_cons_of_mem y hmem))
                (Nat.ne_of_lt (lt_of_lt_of_le hlt hyx))
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact hchk.1.2
            · exact ih (fun z hz => hl8 z (List.mem_cons_of_mem y hz)) hchk.2
                (List.pairwise_cons.mp hpwl).2 x hmem
      exact hstep rs hrs8 hsd.1 hpw
    simp only [pairwiseDisjoint, Bool.and_eq_true]
    exact ⟨hall, pairwiseDisjoint_of_sortedDisjoint hrs8 hsd.2⟩

/-! ## The 150 deduplicated `k ≤ 12` (`o ≤ 13`, `i ≤ 20`) row-0 relay classes -/

private def chunk0 : List RelayCert :=
  [
    ⟨16, 11, 6299722, 3495898⟩,
    ⟨19, 13, 74954026, 36972586⟩,
    ⟨20, 13, 42516442, 41944186⟩,
    ⟨20, 13, 45982810, 45363898⟩,
    ⟨15, 10, 2525914, 2102554⟩,
    ⟨19, 13, 13233466, 6527674⟩,
    ⟨20, 13, 57323386, 56551834⟩,
    ⟨18, 12, 18273034, 13520314⟩,
    ⟨18, 12, 25205770, 18649882⟩,
    ⟨14, 10, 12826, 5338⟩,
    ⟨18, 13, 24262282, 5983930⟩,
    ⟨19, 13, 35914618, 17715610⟩,
    ⟨20, 13, 1273114, 1255978⟩,
    ⟨15, 10, 329914, 274618⟩,
    ⟨19, 13, 39380986, 19425466⟩,
    ⟨20, 13, 6943402, 6849946⟩,
    ⟨16, 11, 7576426, 4204378⟩,
    ⟨19, 13, 50721562, 25019434⟩,
    ⟨20, 13, 18283978, 18037882⟩,
    ⟨20, 13, 13876138, 13689370⟩,
    ⟨20, 13, 27420634, 27051562⟩,
    ⟨20, 13, 40965130, 40413754⟩,
    ⟨16, 11, 8214778, 4558618⟩,
    ⟨19, 13, 341578, 168490⟩,
    ⟨20, 13, 44431498, 43833466⟩,
    ⟨18, 12, 973306, 720154⟩,
    ⟨15, 11, 4445146, 1233370⟩,
    ⟨18, 13, 22710970, 5601322⟩,
    ⟨19, 13, 34363306, 16950394⟩,
    ⟨20, 13, 66171178, 65280538⟩
  ]

private def chunk1 : List RelayCert :=
  [
    ⟨18, 12, 1611658, 1192474⟩,
    ⟨20, 13, 15791194, 15578650⟩,
    ⟨20, 13, 25869322, 25521130⟩,
    ⟨19, 13, 71851402, 35442154⟩,
    ⟨20, 13, 36268426, 35780266⟩,
    ⟨17, 12, 25251130, 9341722⟩,
    ⟨20, 13, 52337818, 51633370⟩,
    ⟨20, 13, 1957834, 1931482⟩,
    ⟨20, 13, 12035962, 11873962⟩,
    ⟨16, 12, 19596682, 3624922⟩,
    ⟨19, 13, 53610202, 26444314⟩,
    ⟨20, 13, 21172618, 20887642⟩,
    ⟨20, 13, 28105354, 27727066⟩,
    ⟨20, 13, 38183482, 37669546⟩,
    ⟨18, 12, 18030538, 13340890⟩,
    ⟨20, 13, 45116218, 44508970⟩,
    ⟨20, 13, 58660714, 57871162⟩,
    ⟨20, 13, 57719242, 56942362⟩,
    ⟨18, 12, 18668890, 13813210⟩,
    ⟨18, 12, 15840874, 11720746⟩,
    ⟨20, 13, 7339258, 7240474⟩,
    ⟨18, 12, 19307242, 14285530⟩,
    ⟨20, 13, 20883754, 20602666⟩,
    ⟨18, 13, 50805658, 12530458⟩,
    ⟨19, 13, 62457994, 30808666⟩,
    ⟨20, 13, 33486778, 33036058⟩,
    ⟨20, 13, 36953146, 36455770⟩,
    ⟨20, 13, 47031274, 46398250⟩,
    ⟨18, 12, 17117578, 12665386⟩,
    ⟨20, 13, 67508506, 66599866⟩
  ]

private def chunk2 : List RelayCert :=
  [
    ⟨18, 12, 14289562, 10572922⟩,
    ⟨18, 12, 17755930, 13137706⟩,
    ⟨20, 13, 12720682, 12549466⟩,
    ⟨19, 13, 60906682, 30043450⟩,
    ⟨20, 13, 28469098, 28085914⟩,
    ⟨12, 8, 126874, 118810⟩,
    ⟨20, 13, 38868202, 38345050⟩,
    ⟨19, 13, 1711018, 843994⟩,
    ⟨20, 13, 45800938, 45184474⟩,
    ⟨16, 11, 4231306, 2348074⟩,
    ⟨19, 13, 21867274, 10786474⟩,
    ⟨20, 13, 65957194, 65069434⟩,
    ⟨20, 13, 71948458, 70980058⟩,
    ⟨20, 13, 6761530, 6670522⟩,
    ⟨20, 13, 12431818, 12264490⟩,
    ⟨19, 13, 54006058, 26639578⟩,
    ⟨20, 13, 21568474, 21278170⟩,
    ⟨20, 13, 38579338, 38060074⟩,
    ⟨18, 13, 68501242, 16894810⟩,
    ⟨19, 13, 3626074, 1788634⟩,
    ⟨20, 13, 61260490, 60435946⟩,
    ⟨20, 13, 59056570, 58261690⟩,
    ⟨20, 13, 64726858, 63855658⟩,
    ⟨20, 13, 8676586, 8559802⟩,
    ⟨17, 12, 9623962, 3560410⟩,
    ⟨18, 12, 6475978, 4791610⟩,
    ⟨20, 13, 37028026, 36529642⟩,
    ⟨15, 10, 2704618, 2251306⟩,
    ⟨19, 13, 2074762, 1023418⟩,
    ⟨20, 13, 46164682, 45543322⟩
  ]

private def chunk3 : List RelayCert :=
  [
    ⟨20, 13, 59709178, 58905514⟩,
    ⟨20, 13, 63175546, 62325226⟩,
    ⟨19, 13, 12473866, 6152986⟩,
    ⟨20, 13, 56563786, 55802458⟩,
    ⟨17, 12, 10900666, 4032730⟩,
    ⟨16, 11, 4920778, 2730682⟩,
    ⟨19, 13, 39562858, 19515178⟩,
    ⟨20, 13, 7125274, 7029370⟩,
    ⟨17, 12, 11539018, 4268890⟩,
    ⟨20, 13, 17524378, 17288506⟩,
    ⟨13, 9, 837082, 522586⟩,
    ⟨18, 12, 15323770, 11338138⟩,
    ⟨19, 13, 64768906, 31948570⟩,
    ⟨20, 13, 32331322, 31896154⟩,
    ⟨20, 13, 55012474, 54272026⟩,
    ⟨19, 13, 14388922, 7097626⟩,
    ⟨20, 13, 58478842, 57691738⟩,
    ⟨20, 13, 69819418, 68879674⟩,
    ⟨19, 13, 21321658, 10517338⟩,
    ⟨20, 13, 65411578, 64531162⟩,
    ⟨17, 12, 6521338, 2412586⟩,
    ⟨20, 13, 19439434, 19177786⟩,
    ⟨18, 12, 13772458, 10190314⟩,
    ⟨20, 13, 26372170, 26017210⟩,
    ⟨19, 13, 73616698, 36312922⟩,
    ⟨20, 13, 41179114, 40624858⟩,
    ⟨18, 12, 5595130, 4139866⟩,
    ⟨19, 13, 23236714, 11461978⟩,
    ⟨20, 13, 67326634, 66420442⟩,
    ⟨20, 13, 877258, 865450⟩
  ]

private def chunk4 : List RelayCert :=
  [
    ⟨20, 13, 70793002, 69840154⟩,
    ⟨20, 13, 2139706, 2110906⟩,
    ⟨18, 12, 6871834, 5084506⟩,
    ⟨20, 13, 28287226, 27906490⟩,
    ⟨20, 13, 23879386, 23557978⟩,
    ⟨20, 13, 46560538, 45933850⟩,
    ⟨18, 12, 7510186, 5556826⟩,
    ⟨20, 13, 50026906, 49353562⟩,
    ⟨20, 13, 72708058, 71729434⟩,
    ⟨20, 13, 76174426, 75149146⟩,
    ⟨20, 13, 9725050, 9594154⟩,
    ⟨17, 13, 4060234, 500698⟩,
    ⟨18, 13, 27364906, 6749146⟩,
    ⟨19, 13, 65164762, 32143834⟩,
    ⟨20, 13, 32727178, 32286682⟩,
    ⟨18, 12, 5958874, 4409002⟩,
    ⟨18, 12, 16357978, 12103354⟩,
    ⟨18, 13, 3132442, 772570⟩,
    ⟨19, 13, 14784778, 7292890⟩,
    ⟨20, 13, 8173738, 8063722⟩,
    ⟨20, 13, 70215274, 69270202⟩,
    ⟨15, 10, 1249210, 1039834⟩,
    ⟨19, 13, 37465930, 18480826⟩,
    ⟨20, 13, 5028346, 4960666⟩,
    ⟨18, 13, 29279962, 7221466⟩,
    ⟨19, 13, 40932298, 20190682⟩,
    ⟨20, 13, 19835290, 19568314⟩,
    ⟨20, 13, 25505578, 25162282⟩,
    ⟨17, 12, 7555546, 2795194⟩,
    ⟨18, 12, 17634682, 13047994⟩
  ]

/-- All 150 deduplicated `j = 1` row-0 upper-arm relay classes with `k = o - 1 ≤ 12`
(necessarily `i ≤ 20`), covering `704` residues modulo `3^12 = 531441`. -/
def classes150 : List RelayCert :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4

theorem classes150_length : classes150.length = 150 := by decide +kernel

private theorem chunk0_valid : chunk0.all validCert = true := by decide +kernel
private theorem chunk1_valid : chunk1.all validCert = true := by decide +kernel
private theorem chunk2_valid : chunk2.all validCert = true := by decide +kernel
private theorem chunk3_valid : chunk3.all validCert = true := by decide +kernel
private theorem chunk4_valid : chunk4.all validCert = true := by decide +kernel

theorem classes150_all_valid : classes150.all validCert = true := by
  simp only [classes150, List.all_append, chunk0_valid, chunk1_valid, chunk2_valid,
    chunk3_valid, chunk4_valid, Bool.and_self]

/-- Every one of the 150 classes passes `RowZeroRelayCert.validCert`. -/
theorem classes150_valid : ∀ r ∈ classes150, validCert r = true :=
  List.all_eq_true.mp classes150_all_valid

theorem classes150_o_bounds : ∀ r ∈ classes150, 8 ≤ r.o ∧ r.o ≤ 13 := by
  have h : classes150.all (fun x => decide (8 ≤ x.o ∧ x.o ≤ 13)) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem classes150_max_o : ∀ r ∈ classes150, r.o ≤ 13 :=
  fun r hr => (classes150_o_bounds r hr).2

theorem classes150_max_i : ∀ r ∈ classes150, r.i ≤ 20 := by
  have h : classes150.all (fun x => decide (x.i ≤ 20)) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem classes150_sortedDisjoint : sortedDisjoint classes150 = true := by
  decide +kernel

theorem classes150_pairwise_disjoint_bool : pairwiseDisjoint classes150 = true :=
  pairwiseDisjoint_of_sortedDisjoint (fun r hr => (classes150_o_bounds r hr).1)
    classes150_sortedDisjoint

/-- The 150 parent progressions `r.B s` (`r ∈ classes150`) are pairwise disjoint. -/
theorem classes150_pairwise_disjoint :
    classes150.Pairwise (fun r1 r2 => ∀ s1 s2, r1.B s1 ≠ r2.B s2) :=
  pairwiseDisjoint_sound classes150_valid classes150_pairwise_disjoint_bool

/-- Exact number of residue classes modulo `3^12 = 531441` covered by `classes150`: `704`. -/
theorem classes150_density_num : (classes150.map fun r => 3 ^ (13 - r.o)).sum = 704 := by
  decide +kernel

/-- The ternary density `704 / 3^12` strictly exceeds `13247 / 10000000 = 1.3247e-3`. -/
theorem classes150_density_gt :
    13247 * 3 ^ 12 < 10000000 * (classes150.map fun r => 3 ^ (13 - r.o)).sum := by
  decide +kernel

/-- Exact residue-set formulation modulo `3^12`: the 150 classes cover `704` distinct
row-0 indices `a ∈ Finset.range (3^12)`. -/
def coveredResidues150 : Finset ℕ :=
  (Finset.range (3 ^ 12)).filter (fun a =>
    classes150.any (fun r => decide (a % 3 ^ (r.o - 1) = r.rowIdx % 3 ^ (r.o - 1))))

private def classMod12 (r : RelayCert) : Finset ℕ :=
  (Finset.range (3 ^ (13 - r.o))).image (fun q => r.rowIdx % 3 ^ (r.o - 1) + 3 ^ (r.o - 1) * q)

private theorem classMod12_card {r : RelayCert} :
    (classMod12 r).card = 3 ^ (13 - r.o) := by
  unfold classMod12
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro q1 q2 heq
    have hpos : 0 < 3 ^ (r.o - 1) := by positivity
    exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel heq)

private theorem mem_classMod12_iff {r : RelayCert} (ho1 : 1 ≤ r.o) (ho13 : r.o ≤ 13) (a : ℕ) :
    a ∈ classMod12 r ↔ a < 3 ^ 12 ∧ a % 3 ^ (r.o - 1) = r.rowIdx % 3 ^ (r.o - 1) := by
  set m := 3 ^ (r.o - 1)
  set d := 3 ^ (13 - r.o)
  have hmpos : 0 < m := by positivity
  have hmd : m * d = 3 ^ 12 := by
    dsimp [m, d]
    rw [← pow_add, show r.o - 1 + (13 - r.o) = 12 by omega]
    decide
  unfold classMod12
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · change r.rowIdx % m + m * q < 3 ^ 12
      have hrlt : r.rowIdx % m < m := Nat.mod_lt _ hmpos
      have hmul : m * q + m ≤ m * d := by
        calc m * q + m = m * (q + 1) := by ring
          _ ≤ m * d := Nat.mul_le_mul_left m hq
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  · rintro ⟨ha, hmod⟩
    refine ⟨a / m, ?_, ?_⟩
    · change a / m < d
      rw [← hmd] at ha
      exact Nat.div_lt_of_lt_mul ha
    · rw [← hmod, Nat.mod_add_div]

private theorem classMod12_disjoint {r1 r2 : RelayCert}
    (h1 : 1 ≤ r1.o ∧ r1.o ≤ 13) (h2 : 1 ≤ r2.o ∧ r2.o ≤ 13)
    (hd : disjointPair r1 r2 = true) :
    Disjoint (classMod12 r1) (classMod12 r2) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  have hm1 := ((mem_classMod12_iff h1.1 h1.2 a).mp ha1).2
  have hm2 := ((mem_classMod12_iff h2.1 h2.2 a).mp ha2).2
  simp only [disjointPair, decide_eq_true_eq] at hd
  set m := 3 ^ (min (r1.o - 1) (r2.o - 1))
  have hdvd1 : m ∣ 3 ^ (r1.o - 1) := Nat.pow_dvd_pow 3 (Nat.min_le_left _ _)
  have hdvd2 : m ∣ 3 ^ (r2.o - 1) := Nat.pow_dvd_pow 3 (Nat.min_le_right _ _)
  have e1 : a % m = r1.rowIdx % m := by
    rw [← Nat.mod_mod_of_dvd a hdvd1, hm1, Nat.mod_mod_of_dvd _ hdvd1]
  have e2 : a % m = r2.rowIdx % m := by
    rw [← Nat.mod_mod_of_dvd a hdvd2, hm2, Nat.mod_mod_of_dvd _ hdvd2]
  exact hd (e1.symm.trans e2)

private theorem disjoint_foldr (r : RelayCert) (hr : 1 ≤ r.o ∧ r.o ≤ 13) :
    ∀ (L : List RelayCert),
      (∀ x ∈ L, 1 ≤ x.o ∧ x.o ≤ 13) →
      (∀ x ∈ L, disjointPair r x = true) →
      Disjoint (classMod12 r) (L.foldr (fun x acc => classMod12 x ∪ acc) ∅)
  | [], _, _ => by simp
  | x :: xs, hl, hdisj => by
    simp only [List.foldr_cons]
    exact Finset.disjoint_union_right.mpr
      ⟨classMod12_disjoint hr (hl x List.mem_cons_self) (hdisj x List.mem_cons_self),
       disjoint_foldr r hr xs
         (fun y hy => hl y (List.mem_cons_of_mem x hy))
         (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩

private theorem biUnion_card_eq_sum :
    ∀ (L : List RelayCert),
      (∀ r ∈ L, 1 ≤ r.o ∧ r.o ≤ 13) →
      pairwiseDisjoint L = true →
      (L.foldr (fun r acc => classMod12 r ∪ acc) ∅).card =
        (L.map fun r => 3 ^ (13 - r.o)).sum
  | [], _, _ => by simp
  | r :: rs, ho, hpd => by
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at hpd
    have hr := ho r List.mem_cons_self
    have hrs : ∀ x ∈ rs, 1 ≤ x.o ∧ x.o ≤ 13 := fun x hx => ho x (List.mem_cons_of_mem r hx)
    have hdisj := disjoint_foldr r hr rs hrs hpd.1
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj, classMod12_card,
      biUnion_card_eq_sum rs hrs hpd.2]

private theorem mem_foldr_classMod12 :
    ∀ (L : List RelayCert) (a : ℕ),
      (∀ r ∈ L, 1 ≤ r.o ∧ r.o ≤ 13) →
      (a ∈ L.foldr (fun r acc => classMod12 r ∪ acc) ∅ ↔
        a < 3 ^ 12 ∧ L.any (fun r => decide (a % 3 ^ (r.o - 1) = r.rowIdx % 3 ^ (r.o - 1))) = true)
  | [], a, _ => by simp
  | r :: rs, a, ho => by
    have hr := ho r List.mem_cons_self
    have hrs : ∀ x ∈ rs, 1 ≤ x.o ∧ x.o ≤ 13 := fun x hx => ho x (List.mem_cons_of_mem r hx)
    simp only [List.foldr_cons, Finset.mem_union, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
    rw [mem_classMod12_iff hr.1 hr.2 a, mem_foldr_classMod12 rs a hrs]
    tauto

/-- Exact cardinality of the covered residue set modulo `3^12 = 531441`: `704`. -/
theorem classes150_covered_card : coveredResidues150.card = 704 := by
  have ho : ∀ r ∈ classes150, 1 ≤ r.o ∧ r.o ≤ 13 := by
    intro r hr
    have hb := classes150_o_bounds r hr
    exact ⟨by omega, hb.2⟩
  have hset : coveredResidues150 = classes150.foldr (fun r acc => classMod12 r ∪ acc) ∅ := by
    ext a
    rw [coveredResidues150, Finset.mem_filter, Finset.mem_range, mem_foldr_classMod12 classes150 a ho]
  rw [hset, biUnion_card_eq_sum classes150 ho classes150_pairwise_disjoint_bool,
    classes150_density_num]

/-- Exact upper-arm synchronization on every class in `classes150`. -/
theorem classes150_upper_sync {r : RelayCert} (hr : r ∈ classes150) (s j : ℕ) :
    T^[j] (upper (r.B s)) = T^[j + (r.i - 1)] (upper (r.c s)) :=
  RelayCert.upper_sync (classes150_valid r hr) s j

/-- Inherited row-0 liveness and sparse membership on every class in `classes150`. -/
theorem classes150_inherited {r : RelayCert} (hr : r ∈ classes150) (s : ℕ)
    (liveB : drops (rowSource (r.B s)) (rowSource (r.B s)).size (rowSource (r.B s)) = false) :
    drops (rowSource (r.c s)) (rowSource (r.c s)).size (rowSource (r.c s)) = false ∧
      S (r.B s) ∧ S (r.c s) ∧ Meet (upper (r.c s)) (upper (r.B s)) :=
  RelayCert.inherited (classes150_valid r hr) s liveB

/-- Complete Step callback on every class in `classes150` from two single-inequality
lower-arm slope certificates (generalizing `relay881_callback_of_slopes` to all 150 classes). -/
theorem classes150_callback_of_slopes {r : RelayCert} (hr : r ∈ classes150) (s tB tC : ℕ)
    (liveB : drops (rowSource (r.B s)) (rowSource (r.B s)).size (rowSource (r.B s)) = false)
    (hB1 : 2 ^ tB ≤ r.B s) (hB2 : 2 ^ tC ≤ r.B s)
    (hslopeB : 2 * 196609 * 3 ^ oddSteps tB (r.B s) ≤ 2 ^ tB)
    (hslopeC : 2 * 196609 * 3 ^ oddSteps tC (r.c s) ≤ 2 ^ tC)
    {P : ℕ → Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P (r.B s)) :
    Q P (r.B s) :=
  RelayCert.callback_of_slopes (classes150_valid r hr) s tB tC liveB hB1 hB2 hslopeB hslopeC inv below

/-- Wallet-graph reachability on every class in `classes150` from two single-inequality
lower-arm slope certificates. -/
theorem classes150_reach_of_slopes {r : RelayCert} (hr : r ∈ classes150) (s tB tC : ℕ)
    (liveB : drops (rowSource (r.B s)) (rowSource (r.B s)).size (rowSource (r.B s)) = false)
    (hB1 : 2 ^ tB ≤ r.B s) (hB2 : 2 ^ tC ≤ r.B s)
    (hslopeB : 2 * 196609 * 3 ^ oddSteps tB (r.B s) ≤ 2 ^ tB)
    (hslopeC : 2 * 196609 * 3 ^ oddSteps tC (r.c s) ≤ 2 ^ tC) :
    OriginalWalletGraph.Reach (r.B s)
      (OriginalWalletGraph.vB (r.B s)) (OriginalWalletGraph.vU (r.B s)) :=
  RelayCert.reach_of_slopes (classes150_valid r hr) s tB tC liveB hB1 hB2 hslopeB hslopeC

#print axioms RelayCert.upper_sync
#print axioms RelayCert.callback_of_slopes
#print axioms classes150_valid
#print axioms classes150_pairwise_disjoint
#print axioms classes150_covered_card
#print axioms classes150_upper_sync
#print axioms classes150_inherited
#print axioms classes150_callback_of_slopes
#print axioms classes150_reach_of_slopes

end CollatzConjecture.RowZeroRelay150
