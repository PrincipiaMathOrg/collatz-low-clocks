import Collatz.Community.Ledger.OneFamilyOffsetSourceBypass
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! # Fifty-eight additional whole offset-parent progressions omitted from `SStarAvoidOffset`

Part lean-05ccf2ecd74d. Formalizes the frozen SPARSE58-ED2-270afef7 certificate package
(authored by @kolpakovalexander: CONTRACT 51af55e1, NATIVE-CERTIFICATES cc774ec9,
ROOT-OPTIMIZED-GROUPS e90a091e, ROOT-PHASE-PREFILTER 88854665) reusing the intersection and
affine-drop proof structure of `OneFamilyScaledOffsetParentOmission`.

Every pair `(B, S)` in the displayed 58-element list and every `n : ℕ` satisfies
`¬ OneFamilyOffsetSourceBypass.SStarAvoidOffset (B + S * n)`, verified across all 18,822
canonical request rays in `TriplingMersenneSupport.paperRequests` via the 2-level coarse
prefilter (3 residues mod 432 → 12 coarse subgroups → 58 exact rays) and the 183 frozen
contact certificates (58 X-source exclusions + 125 fixed positive strict-drop certificates).
-/

namespace CollatzConjecture.OneFamilyAdditionalOffsetParentOmission
open TriplingOneFamilySparseRequests
open OneFamilyPaperRequestBounds (decodeChunk)

set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem intersection_complete (p0 pS A B t0 n0 T N g : ℕ) (u v : ℤ)
    (hg : 0 < g) (hN : 0 < N) (hT : 0 < T)
    (hs : pS = g * N) (hB : B = g * T)
    (base : p0 + pS * t0 = A + B * n0) (minimal : n0 < N)
    (bezout : u * (N : ℤ) + v * (T : ℤ) = 1)
    (t n : ℕ) (eqn : p0 + pS * t = A + B * n) :
    ∃ m : ℕ, t = t0 + T * m ∧ n = n0 + N * m := by
  have rel0 : (pS : ℤ) * ((t : ℤ) - t0) = (B : ℤ) * ((n : ℤ) - n0) := by
    have b : (p0 : ℤ) + (pS : ℤ) * t0 = A + (B : ℤ) * n0 := by exact_mod_cast base
    have e : (p0 : ℤ) + (pS : ℤ) * t = A + (B : ℤ) * n := by exact_mod_cast eqn
    nlinarith only [b, e]
  have rel : (N : ℤ) * ((t : ℤ) - t0) = (T : ℤ) * ((n : ℤ) - n0) := by
    have gs : (pS : ℤ) = (g : ℤ) * N := by exact_mod_cast hs
    have gb : (B : ℤ) = (g : ℤ) * T := by exact_mod_cast hB
    rw [gs, gb, mul_assoc, mul_assoc] at rel0
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hg)) rel0
  let z : ℤ := u * ((n : ℤ) - n0) + v * ((t : ℤ) - t0)
  have dt : (t : ℤ) - t0 = (T : ℤ) * z := by
    calc
      (t : ℤ) - t0 = (u * (N : ℤ) + v * (T : ℤ)) * ((t : ℤ) - t0) := by rw [bezout]; ring
      _ = u * ((N : ℤ) * ((t : ℤ) - t0)) + v * (T : ℤ) * ((t : ℤ) - t0) := by ring
      _ = u * ((T : ℤ) * ((n : ℤ) - n0)) + v * (T : ℤ) * ((t : ℤ) - t0) := by rw [rel]
      _ = (T : ℤ) * z := by dsimp [z]; ring
  have dn : (n : ℤ) - n0 = (N : ℤ) * z := by
    have h : (T : ℤ) * ((n : ℤ) - n0) = (T : ℤ) * ((N : ℤ) * z) := by
      rw [← rel, dt]; ring
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hT)) h
  have nonneg : 0 ≤ z := by
    by_contra bad
    have zz : z ≤ -1 := by omega
    have nn : (0 : ℤ) < N := by exact_mod_cast hN
    have mm : (n0 : ℤ) < N := by exact_mod_cast minimal
    have prod : (N : ℤ) * z ≤ -(N : ℤ) := by nlinarith only [zz, nn]
    have pn : (0 : ℤ) ≤ n := by omega
    linarith only [dn, mm, prod, pn]
  refine ⟨z.toNat, ?_, ?_⟩
  · have e : (t : ℤ) = (t0 : ℤ) + (T : ℤ) * (z.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg nonneg]
      linarith only [dt]
    exact_mod_cast e
  · have e : (n : ℤ) = (n0 : ℤ) + (N : ℤ) * (z.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg nonneg]
      linarith only [dn]
    exact_mod_cast e

private theorem drop_of_iterate (n f d x : ℕ) (hd : d ≤ f)
    (pos : 0 < shortcutStep^[d] x) (lt : shortcutStep^[d] x < n) :
    drops n f x = true := by
  induction f generalizing d x with
  | zero =>
    have : d = 0 := by omega
    subst d
    simpa [drops] using And.intro pos lt
  | succ f ih =>
    cases d with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at pos lt
      simp only [drops, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨pos, lt⟩
    | succ d =>
      simp only [Function.iterate_succ_apply] at pos lt
      simp only [drops, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr (ih d (shortcutStep x) (by omega) pos lt)

private theorem affine_drop (A S d q : ℕ)
    (stride : S = 2 ^ d * q)
    (endpoint_pos : 0 < shortcutStep^[d] A)
    (endpoint_lt : shortcutStep^[d] A < A)
    (slope : shortcutSlope d A * q ≤ S)
    (horizon : d ≤ Nat.size A) (m : ℕ) :
    drops (A + S * m) (Nat.size (A + S * m)) (A + S * m) = true := by
  have trace : shortcutStep^[d] (A + S * m) =
      shortcutStep^[d] A + (shortcutSlope d A * q) * m := by
    rw [stride, Nat.mul_assoc, shortcutIterate_add_pow]
    ring
  apply drop_of_iterate (A + S * m) (Nat.size (A + S * m)) d (A + S * m)
  · exact horizon.trans (Nat.size_le_size (by omega))
  · rw [trace]
    omega
  · rw [trace]
    have := Nat.mul_le_mul_right m slope
    omega

private def offsetSourceBase : ℕ := 1079428281107955455

private def Good (x : ℕ) : Prop :=
  drops x (Nat.size x) x = true ∨ ∃ j : ℕ, x = offsetSourceBase + 2 ^ 60 * j

private structure Hit where
  t0 : ℕ
  n0 : ℕ
  d : ℕ
  u : ℤ
  v : ℤ

private structure FullHit where
  t0 : ℕ
  T : ℕ
  n0 : ℕ
  N : ℕ
  g : ℕ
  A : ℕ
  S : ℕ
  d : ℕ
  j : ℕ
  u : ℤ
  v : ℤ

private def expand (_B S : ℕ) (q : RequestRay) (c : Hit) : FullHit :=
  let g := Nat.gcd q.parentStride S
  let T := S / g
  let A := q.sourceBase + q.sourceStride * c.t0
  ⟨c.t0, T, c.n0, q.parentStride / g, g, A, q.sourceStride * T, c.d,
    (A - offsetSourceBase) / 2 ^ 60, c.u, c.v⟩

private def hitOK (B S : ℕ) (q : RequestRay) (c : FullHit) : Bool := decide (
  0 < c.g ∧ 0 < c.N ∧ 0 < c.T ∧
  q.parentStride = c.g * c.N ∧ S = c.g * c.T ∧
  q.parentBase + q.parentStride * c.t0 = B + S * c.n0 ∧
  c.n0 < c.N ∧ c.u * (c.N : ℤ) + c.v * (c.T : ℤ) = 1 ∧
  c.A = q.sourceBase + q.sourceStride * c.t0 ∧ c.S = q.sourceStride * c.T ∧
  (if c.d = 0 then c.A = offsetSourceBase + 2 ^ 60 * c.j ∧ c.S = 2 ^ 60 * 243
   else c.S = 2 ^ c.d * (c.S / 2 ^ c.d) ∧ 0 < shortcutStep^[c.d] c.A ∧
     shortcutStep^[c.d] c.A < c.A ∧
     shortcutSlope c.d c.A * (c.S / 2 ^ c.d) ≤ c.S ∧ c.d ≤ Nat.size c.A))

private theorem hit_sound (B S : ℕ) (q : RequestRay) (c : FullHit) (ok : hitOK B S q c = true)
    (t n : ℕ) (contact : parent q t = B + S * n) : Good (source q t) := by
  simp only [hitOK, decide_eq_true_eq] at ok
  obtain ⟨pg, pN, pT, slope1, slope2, base, minimal, bezout, srcBase, srcStride, tail⟩ := ok
  obtain ⟨m, tm, nm⟩ := intersection_complete q.parentBase q.parentStride
    B S c.t0 c.n0 c.T c.N c.g c.u c.v
    pg pN pT slope1 slope2 base minimal bezout t n contact
  have src : source q t = c.A + c.S * m := by
    change q.sourceBase + q.sourceStride * t = c.A + c.S * m
    rw [tm, srcBase, srcStride]
    ring
  rw [src]
  unfold Good
  by_cases hd : c.d = 0
  · simp only [hd, ite_true] at tail
    obtain ⟨a, s⟩ := tail
    right
    refine ⟨c.j + 243 * m, ?_⟩
    rw [a, s]
    ring
  · simp only [hd, ite_false] at tail
    obtain ⟨stride, ep, elt, sl, hor⟩ := tail
    exact Or.inl (affine_drop c.A c.S c.d (c.S / 2 ^ c.d) stride ep elt sl hor m)

private def missOK (a s : ℕ) (q : RequestRay) : Bool :=
  decide (q.parentBase % Nat.gcd q.parentStride s ≠ a % Nat.gcd q.parentStride s)

private theorem miss_sound (a s : ℕ) (q : RequestRay) (ok : missOK a s q = true)
    (t n : ℕ) (contact : parent q t = a + s * n) : False := by
  simp only [missOK, decide_eq_true_eq] at ok
  have left : q.parentStride % Nat.gcd q.parentStride s = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have right : s % Nat.gcd q.parentStride s = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have e := congrArg (fun x => x % Nat.gcd q.parentStride s) contact
  change (q.parentBase + q.parentStride * t) % Nat.gcd q.parentStride s =
    (a + s * n) % Nat.gcd q.parentStride s at e
  simp only [Nat.add_mod, Nat.mul_mod, left, right, zero_mul,
    Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at e
  exact ok e

private theorem coarse_miss_sound {B S R G : ℕ} (hBR : B % G = R) (hSG : S % G = 0)
    (q : RequestRay) (ok : missOK R G q = true) (t n : ℕ)
    (contact : parent q t = B + S * n) : False := by
  have hB : B = R + G * (B / G) := by
    have := Nat.mod_add_div B G
    rw [hBR] at this
    exact this.symm
  have hS : S = G * (S / G) := by
    have := Nat.mod_add_div S G
    rw [hSG, Nat.zero_add] at this
    exact this.symm
  have broad : parent q t = R + G * (B / G + (S / G) * n) := by
    rw [contact]
    conv_lhs => rw [hB, hS]
    ring
  exact miss_sound R G q ok t (B / G + (S / G) * n) broad

/-! ## Two-level prefilter (mod 432 → 12 coarse subgroups → 58 exact rays) -/

private structure RaySpec where
  B : ℕ
  S : ℕ
  contacts : List (ℕ × Hit)

private structure SubGroup where
  R : ℕ
  G : ℕ
  rays : List RaySpec

private structure PhaseGroup where
  R432 : ℕ
  groups : List SubGroup

private def findHit (occ : ℕ) : List (ℕ × Hit) → Option Hit
  | [] => none
  | (k, h) :: rest => if k == occ then some h else findHit occ rest

/-- Check one exact ray: evaluate `missOK` first; only on a genuine contact look up
its tiny (≤ 6-entry) per-ray certificate list. -/
private def rayOK (occ : ℕ) (q : RequestRay) (r : RaySpec) : Bool :=
  if missOK r.B r.S q then true
  else match findHit occ r.contacts with
    | none => false
    | some c => hitOK r.B r.S q (expand r.B r.S q c)

private theorem ray_sound (occ : ℕ) (q : RequestRay) (r : RaySpec)
    (ok : rayOK occ q r = true) (t n : ℕ)
    (contact : parent q t = r.B + r.S * n) : Good (source q t) := by
  unfold rayOK at ok
  cases hm : missOK r.B r.S q
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at ok
    cases hf : findHit occ r.contacts with
    | none => rw [hf] at ok; contradiction
    | some c =>
      rw [hf] at ok
      exact hit_sound r.B r.S q (expand r.B r.S q c) ok t n contact
  · exact False.elim (miss_sound r.B r.S q hm t n contact)

private def subGroupOK (occ : ℕ) (q : RequestRay) (sg : SubGroup) : Bool :=
  missOK sg.R sg.G q || sg.rays.all (rayOK occ q)

private def subGroupValid (r432 : ℕ) (sg : SubGroup) : Bool :=
  decide (sg.R % 432 = r432 ∧ sg.G % 432 = 0) &&
  sg.rays.all (fun r => decide (r.B % sg.G = sg.R ∧ r.S % sg.G = 0))

private theorem subGroup_sound (occ : ℕ) (q : RequestRay) (sg : SubGroup)
    (hval : ∀ r ∈ sg.rays, r.B % sg.G = sg.R ∧ r.S % sg.G = 0)
    (ok : subGroupOK occ q sg = true) :
    ∀ r ∈ sg.rays, ∀ t n, parent q t = r.B + r.S * n → Good (source q t) := by
  simp only [subGroupOK, Bool.or_eq_true] at ok
  intro r hr t n contact
  rcases ok with miss | allRays
  · have hv := hval r hr
    exact False.elim (coarse_miss_sound hv.1 hv.2 q miss t n contact)
  · exact ray_sound occ q r (List.all_eq_true.mp allRays r hr) t n contact

private def phaseGroupOK (occ : ℕ) (q : RequestRay) (pg : PhaseGroup) : Bool :=
  missOK pg.R432 432 q || pg.groups.all (subGroupOK occ q)

private def phaseGroupValid (pg : PhaseGroup) : Bool :=
  pg.groups.all (subGroupValid pg.R432)

private theorem phaseGroup_sound (occ : ℕ) (q : RequestRay) (pg : PhaseGroup)
    (hval : phaseGroupValid pg = true)
    (ok : phaseGroupOK occ q pg = true) :
    ∀ sg ∈ pg.groups, ∀ r ∈ sg.rays, ∀ t n,
      parent q t = r.B + r.S * n → Good (source q t) := by
  simp only [phaseGroupOK, Bool.or_eq_true] at ok
  intro sg hsg r hr t n contact
  have hsgVal : subGroupValid pg.R432 sg = true :=
    List.all_eq_true.mp hval sg hsg
  simp only [subGroupValid, Bool.and_eq_true, decide_eq_true_eq] at hsgVal
  have hrVal : r.B % sg.G = sg.R ∧ r.S % sg.G = 0 := by
    have := List.all_eq_true.mp hsgVal.2 r hr
    exact decide_eq_true_eq.mp this
  rcases ok with miss | allSG
  · have hBR432 : r.B % 432 = pg.R432 := by
      have hdvd : 432 ∣ sg.G := Nat.dvd_of_mod_eq_zero hsgVal.1.2
      calc r.B % 432 = (r.B % sg.G) % 432 := (Nat.mod_mod_of_dvd r.B hdvd).symm
        _ = sg.R % 432 := by rw [hrVal.1]
        _ = pg.R432 := hsgVal.1.1
    have hSR432 : r.S % 432 = 0 := by
      have hdvd : 432 ∣ sg.G := Nat.dvd_of_mod_eq_zero hsgVal.1.2
      calc r.S % 432 = (r.S % sg.G) % 432 := (Nat.mod_mod_of_dvd r.S hdvd).symm
        _ = 0 % 432 := by rw [hrVal.2]
        _ = 0 := rfl
    exact False.elim (coarse_miss_sound hBR432 hSR432 q miss t n contact)
  · exact subGroup_sound occ q sg
      (fun r' hr' => decide_eq_true_eq.mp (List.all_eq_true.mp hsgVal.2 r' hr'))
      (List.all_eq_true.mp allSG sg hsg) r hr t n contact

private def plan : List PhaseGroup := [
    ⟨10, [
      ⟨393451608463849763722, 420239888429195722752, [
        ⟨99149825389324844610442, 102118292888294560628736, [(0, ⟨688540454092533643127, 0, 8, 1, 0⟩), (43, ⟨168100696799934970, 0, 18, 1, 0⟩), (12212, ⟨546585611705320, 0, 0, 1, 0⟩)]⟩,
        ⟨53763917438971706553226, 102118292888294560628736, [(0, ⟨373360537770636851063, 0, 8, 1, 0⟩), (43, ⟨91152475041659386, 0, 18, 1, 0⟩), (12222, ⟨296385632406959, 0, 0, 1, 0⟩)]⟩,
        ⟨42417440451383422038922, 102118292888294560628736, [(0, ⟨294565558690162653047, 0, 8, 1, 0⟩), (43, ⟨71915419602090490, 0, 18, 1, 0⟩), (12228, ⟨233835637582369, 0, 0, 1, 0⟩)]⟩,
        ⟨61328235430697229562762, 102118292888294560628736, [(0, ⟨425890523824286316407, 0, 8, 1, 0⟩), (43, ⟨103977178668038650, 0, 18, 1, 0⟩), (12368, ⟨338085628956686, 0, 0, 1, 0⟩)]⟩,
        ⟨27288804467932376019850, 102118292888294560628736, [(0, ⟨189505586582863722359, 0, 8, 1, 0⟩), (43, ⟨46266012349331962, 0, 18, 1, 0⟩), (12371, ⟨150435644482915, 0, 0, 1, 0⟩)]⟩,
        ⟨15942327480344091505546, 102118292888294560628736, [(0, ⟨110710607502389524343, 0, 8, 1, 0⟩), (43, ⟨27028956909763066, 0, 18, 1, 0⟩), (12382, ⟨87885649658325, 0, 0, 1, 0⟩)]⟩,
        ⟨84021189405873798591370, 102118292888294560628736, [(0, ⟨583480481985234712439, 0, 8, 1, 0⟩), (43, ⟨142451289547176442, 0, 18, 1, 0⟩), (12385, ⟨463185618605866, 0, 0, 1, 0⟩)]⟩,
        ⟨49981758443108945048458, 102118292888294560628736, [(0, ⟨347095544743812118391, 0, 8, 1, 0⟩), (43, ⟨84740123228469754, 0, 18, 1, 0⟩), (12388, ⟨275535634132095, 0, 0, 1, 0⟩)]⟩,
        ⟨23506645472069614515082, 102118292888294560628736, [(0, ⟨163240593556038989687, 0, 8, 1, 0⟩), (43, ⟨39853660536142330, 0, 18, 1, 0⟩), (12508, ⟨129585646208052, 0, 0, 1, 0⟩)]⟩,
        ⟨91585507397599321600906, 102118292888294560628736, [(0, ⟨636010468038884177783, 0, 8, 1, 0⟩), (43, ⟨155275993173555706, 0, 18, 1, 0⟩), (12511, ⟨504885615155593, 0, 0, 1, 0⟩)]⟩,
        ⟨57546076434834468057994, 102118292888294560628736, [(0, ⟨399625530797461583735, 0, 8, 1, 0⟩), (43, ⟨97564826854849018, 0, 18, 1, 0⟩), (12514, ⟨317235630681822, 0, 0, 1, 0⟩)]⟩,
        ⟨80239030410011037086602, 102118292888294560628736, [(0, ⟨557215488958409979767, 0, 8, 1, 0⟩), (43, ⟨136038937733986810, 0, 18, 1, 0⟩), (12538, ⟨442335620331003, 0, 0, 1, 0⟩)]⟩,
        ⟨34853122459657899029386, 102118292888294560628736, [(0, ⟨242035572636513187703, 0, 8, 1, 0⟩), (43, ⟨59090715975711226, 0, 18, 1, 0⟩), (12551, ⟨192135641032642, 0, 0, 1, 0⟩)]⟩,
        ⟨68892553422422752572298, 102118292888294560628736, [(0, ⟨478420509877935781751, 0, 8, 1, 0⟩), (43, ⟨116801882294417914, 0, 18, 1, 0⟩), (12554, ⟨379785625506412, 0, 0, 1, 0⟩)]⟩,
        ⟨30230483686936746079114, 102118292888294560628736, [(0, ⟨209933914492616292215, 0, 8, 1, 0⟩), (43, ⟨51253397092923898, 0, 18, 1, 0⟩), (13163, ⟨166652309807809, 0, 0, 1, 0⟩)]⟩,
        ⟨64269914649701599622026, 102118292888294560628736, [(0, ⟨446318851734038886263, 0, 8, 1, 0⟩), (43, ⟨108964563411630586, 0, 18, 1, 0⟩), (13166, ⟨354302294281579, 0, 0, 1, 0⟩)]⟩,
        ⟨18884006699348461564810, 102118292888294560628736, [(0, ⟨131138935412142094199, 0, 8, 1, 0⟩), (43, ⟨32016341653355002, 0, 18, 1, 0⟩), (13169, ⟨104102314983219, 0, 0, 1, 0⟩)]⟩,
        ⟨86962868624878168650634, 102118292888294560628736, [(0, ⟨603908809894987282295, 0, 8, 1, 0⟩), (43, ⟨147438674290768378, 0, 18, 1, 0⟩), (13172, ⟨479402283930760, 0, 0, 1, 0⟩)]⟩,
        ⟨75616391637289884136330, 102118292888294560628736, [(0, ⟨525113830814513084279, 0, 8, 1, 0⟩), (43, ⟨128201618851199482, 0, 18, 1, 0⟩), (13175, ⟨416852289106170, 0, 0, 1, 0⟩)]⟩,
        ⟨41576960674525030593418, 102118292888294560628736, [(0, ⟨288728893573090490231, 0, 8, 1, 0⟩), (43, ⟨70490452532492794, 0, 18, 1, 0⟩), (13178, ⟨229202304632399, 0, 0, 1, 0⟩)]⟩,
        ⟨3755370715897415545738, 102118292888294560628736, [(0, ⟨26078963304843163511, 0, 8, 1, 0⟩), (43, ⟨6366934400596474, 0, 18, 1, 0⟩), (13183, ⟨20702321883765, 0, 0, 1, 0⟩)]⟩,
        ⟨71834232641427122631562, 102118292888294560628736, [(0, ⟨498848837787688351607, 0, 8, 1, 0⟩), (43, ⟨121789267038009850, 0, 18, 1, 0⟩), (13186, ⟨396002290831306, 0, 0, 1, 0⟩)]⟩,
        ⟨94527186616603691660170, 102118292888294560628736, [(0, ⟨656438795948636747639, 0, 8, 1, 0⟩), (43, ⟨160263377917147642, 0, 18, 1, 0⟩), (13189, ⟨521102280480487, 0, 0, 1, 0⟩)]⟩,
        ⟨60487755653838838117258, 102118292888294560628736, [(0, ⟨420053858707214153591, 0, 8, 1, 0⟩), (43, ⟨102552211598440954, 0, 18, 1, 0⟩), (13192, ⟨333452296006716, 0, 0, 1, 0⟩)]⟩,
        ⟨26448324691073984574346, 102118292888294560628736, [(0, ⟨183668921465791559543, 0, 8, 1, 0⟩), (43, ⟨44841045279734266, 0, 18, 1, 0⟩), (13195, ⟨145802311532945, 0, 0, 1, 0⟩)]⟩,
        ⟨44098400005100204929930, 102118292888294560628736, [(0, ⟨306238888924306978679, 0, 8, 1, 0⟩), (43, ⟨74765353741285882, 0, 18, 1, 0⟩), (13730, ⟨243102303482308, 0, 0, 1, 0⟩)]⟩,
        ⟨32751923017511920415626, 102118292888294560628736, [(0, ⟨227443909843832780663, 0, 8, 1, 0⟩), (43, ⟨55528298301716986, 0, 18, 1, 0⟩), (13746, ⟨180552308657718, 0, 0, 1, 0⟩)]⟩,
        ⟨66791353980276773958538, 102118292888294560628736, [(0, ⟨463828847085255374711, 0, 8, 1, 0⟩), (43, ⟨113239464620423674, 0, 18, 1, 0⟩), (13749, ⟨368202293131488, 0, 0, 1, 0⟩)]⟩,
        ⟨55444876992688489444234, 102118292888294560628736, [(0, ⟨385033868004781176695, 0, 8, 1, 0⟩), (43, ⟨94002409180854778, 0, 18, 1, 0⟩), (13755, ⟨305652298306898, 0, 0, 1, 0⟩)]⟩,
        ⟨21405446029923635901322, 102118292888294560628736, [(0, ⟨148648930763358582647, 0, 8, 1, 0⟩), (43, ⟨36291242862148090, 0, 18, 1, 0⟩), (13758, ⟨118002313833127, 0, 0, 1, 0⟩)]⟩,
        ⟨40316241009237443425162, 102118292888294560628736, [(0, ⟨279973895897482246007, 0, 8, 1, 0⟩), (43, ⟨68353001928096250, 0, 18, 1, 0⟩), (13921, ⟨222252305207445, 0, 0, 1, 0⟩)]⟩,
        ⟨6276810046472589882250, 102118292888294560628736, [(0, ⟨43588958656059651959, 0, 8, 1, 0⟩), (43, ⟨10641835609389562, 0, 18, 1, 0⟩), (13924, ⟨34602320733674, 0, 0, 1, 0⟩)]⟩,
        ⟨97048625947178865996682, 102118292888294560628736, [(0, ⟨673948791299853236087, 0, 8, 1, 0⟩), (43, ⟨164538279125940730, 0, 18, 1, 0⟩), (13931, ⟨535002279330396, 0, 0, 1, 0⟩)]⟩,
        ⟨63009194984414012453770, 102118292888294560628736, [(0, ⟨437563854058430642039, 0, 8, 1, 0⟩), (43, ⟨106827112807234042, 0, 18, 1, 0⟩), (13934, ⟨347352294856625, 0, 0, 1, 0⟩)]⟩,
        ⟨28969764021649158910858, 102118292888294560628736, [(0, ⟨201178916817008047991, 0, 8, 1, 0⟩), (43, ⟨49115946488527354, 0, 18, 1, 0⟩), (13937, ⟨159702310382854, 0, 0, 1, 0⟩)]⟩,
        ⟨51662717996825727939466, 102118292888294560628736, [(0, ⟨358768874977956444023, 0, 8, 1, 0⟩), (43, ⟨87590057367665146, 0, 18, 1, 0⟩), (13961, ⟨284802300032035, 0, 0, 1, 0⟩)]⟩,
        ⟨17623287034060874396554, 102118292888294560628736, [(0, ⟨122383937736533849975, 0, 8, 1, 0⟩), (43, ⟨29878891048958458, 0, 18, 1, 0⟩), (13964, ⟨97152315558264, 0, 0, 1, 0⟩)]⟩,
        ⟨85702148959590581482378, 102118292888294560628736, [(0, ⟨595153812219379038071, 0, 8, 1, 0⟩), (43, ⟨145301223686371834, 0, 18, 1, 0⟩), (13967, ⟨472452284505805, 0, 0, 1, 0⟩)]⟩,
        ⟨70573512976139535463306, 102118292888294560628736, [(0, ⟨490093840112080107383, 0, 8, 1, 0⟩), (43, ⟨119651816433613306, 0, 18, 1, 0⟩), (13975, ⟨389052291406352, 0, 0, 1, 0⟩)]⟩,
        ⟨36534082013374681920394, 102118292888294560628736, [(0, ⟨253708902870657513335, 0, 8, 1, 0⟩), (43, ⟨61940650114906618, 0, 18, 1, 0⟩), (13978, ⟨201402306932581, 0, 0, 1, 0⟩)]⟩,
        ⟨25187605025786397406090, 102118292888294560628736, [(0, ⟨174913923790183315319, 0, 8, 1, 0⟩), (43, ⟨42703594675337722, 0, 18, 1, 0⟩), (13981, ⟨138852312107991, 0, 0, 1, 0⟩)]⟩,
        ⟨93266466951316104491914, 102118292888294560628736, [(0, ⟨647683798273028503415, 0, 8, 1, 0⟩), (43, ⟨158125927312751098, 0, 18, 1, 0⟩), (13984, ⟨514152281055532, 0, 0, 1, 0⟩)]⟩
      ]⟩,
      ⟨122480500311159315890122, 127503895037480420769792, [
        ⟨1142511660611002682048458, 1147535055337323786928128, [(0, ⟨7934108754243074180891, 0, 8, 1, 0⟩), (5052, ⟨76471974476403610382, 6, 35, 120245442850847447571, (-11)⟩), (5058, ⟨185786013431719471810, 16, 35, 120245442850847447571, (-11)⟩), (11389, ⟨560485610555229, 0, 0, 1, 0⟩)]⟩,
        ⟨504992185423600578199498, 1147535055337323786928128, [(0, ⟨3506890176552781793051, 0, 8, 1, 0⟩), (7355, ⟨1981885091458231, 0, 23, 1, 0⟩), (11402, ⟨247735636432278, 0, 0, 1, 0⟩)]⟩
      ]⟩,
      ⟨962459677775053244587114, 1147535055337323786928128, [
        ⟨3257529788449700818443370, 3442605166011971360784384, [(0, ⟨22621734642011811239189, 0, 10, 1, 0⟩), (12167, ⟨532685612855411, 0, 0, 1, 0⟩), (17454, ⟨5171864344309970561, 0, 16, (-27328509738828965357), 5⟩), (17457, ⟨103554499404094245846, 18, 16, (-27328509738828965357), 5⟩)]⟩,
        ⟨962459677775053244587114, 3442605166011971360784384, [(0, ⟨6683747762326758642965, 0, 10, 1, 0⟩), (12169, ⟨157385643907869, 0, 0, 1, 0⟩), (14438, ⟨140345225021175684800, 4, 16, 65588423373189516857, (-2)⟩), (14450, ⟨9168378274796651086, 0, 16, 65588423373189516857, (-2)⟩)]⟩
      ]⟩
    ]⟩,
    ⟨154, [
      ⟨15195413550432741474250, 17930235239645684170752, [
        ⟨15195413550432741474250, 17930235239645684170752, [(0, ⟨105523705211338482459, 0, 8, 1, 0⟩), (5447, ⟨477085617455775, 0, 0, 1, 0⟩), (7245, ⟨970565299737296583, 306, 13, (-670560655628673687), 212⟩)]⟩
      ]⟩,
      ⟨5825805649461588285802, 19147179916555230117888, [
        ⟨5825805649461588285802, 19147179916555230117888, [(0, ⟨40456983676816585317, 0, 10, 1, 0⟩), (12217, ⟨171285642757778, 0, 0, 1, 0⟩)]⟩
      ]⟩,
      ⟨19965403495397635806538, 23906980319527578894336, [
        ⟨19965403495397635806538, 23906980319527578894336, [(0, ⟨138648635384705804211, 0, 8, 1, 0⟩), (1, ⟨270798115985753522, 0, 23, 1, 0⟩), (6126, ⟨470135618030821, 0, 0, 1, 0⟩), (7245, ⟨3773844217153171723, 894, 13, (-223520218542891229), 53⟩), (12665, ⟨117533904507704, 0, 16, 1, 0⟩), (18335, ⟨10293749642376015845, 32950, 32, 7848668023300627865, (-25124)⟩), (18337, ⟨16442664333612533050, 52633, 32, 7848668023300627865, (-25124)⟩)]⟩
      ]⟩,
      ⟨182916444150335887113610, 286883763834330946732032, [
        ⟨182916444150335887113610, 286883763834330946732032, [(0, ⟨1270253084377332549399, 0, 8, 1, 0⟩), (12215, ⟨358935627231549, 0, 0, 1, 0⟩), (18335, ⟨9096898384484579721, 2426, 20, 23546004069901883595, (-6281)⟩), (18337, ⟨33692557149430648542, 8987, 20, 23546004069901883595, (-6281)⟩)]⟩
      ]⟩,
      ⟨79351277624542370856970, 143441881917165473366016, [
        ⟨796560687210369737687050, 1290976937254489260294144, [(0, ⟨5531671438960900956159, 0, 8, 1, 0⟩), (4, ⟨22764079995723872246, 0, 13, 1, 0⟩), (1475, ⟨1583260746993653201, 55, 13, 882483126983018673, (-31)⟩), (13933, ⟨347352294856625, 0, 0, 1, 0⟩)]⟩,
        ⟨653118805293204264321034, 1290976937254489260294144, [(0, ⟨4535547258980585168895, 0, 8, 1, 0⟩), (2842, ⟨27103464249785513803, 59, 15, 3188326136196712625, (-7)⟩), (13960, ⟨284802300032035, 0, 0, 1, 0⟩), (15957, ⟨4365418987526313603, 57, 15, 7211690069968754747, (-95)⟩)]⟩
      ]⟩
    ]⟩,
    ⟨298, [
      ⟨59751576262543186667386, 60514543933804184076288, [
        ⟨59751576262543186667386, 60514543933804184076288, [(0, ⟨414941501823216574078, 0, 12, 1, 0⟩), (281, ⟨45024034486026102, 0, 24, 1, 0⟩), (7307, ⟨555852277605259, 0, 0, 1, 0⟩)]⟩
      ]⟩,
      ⟨83194080730146064432810, 143441881917165473366016, [
        ⟨83194080730146064432810, 143441881917165473366016, [(0, ⟨577736671737125447449, 0, 16, 1, 0⟩), (7376, ⟨326502296581762, 0, 0, 1, 0⟩), (18571, ⟨16458173225059620422, 8780, 16, (-13347484077517219637), 7121⟩)]⟩
      ]⟩,
      ⟨17483103128172574799722, 31875973759370105192448, [
        ⟨17483103128172574799722, 860651291502992840196096, [(0, ⟨121410438390087324997, 0, 10, 1, 0⟩), (12030, ⟨11435655983826, 0, 0, 1, 0⟩)]⟩,
        ⟨591250630796834468263786, 860651291502992840196096, [(0, ⟨4105907158311350474053, 0, 10, 1, 0⟩), (12032, ⟨386735624931367, 0, 0, 1, 0⟩), (18784, ⟨11144692455574152475, 8918, 21, 7848668023300627865, (-6281)⟩), (18788, ⟨35740351220520221296, 28601, 21, 7848668023300627865, (-6281)⟩)]⟩,
        ⟨559374657037464363071338, 860651291502992840196096, [(0, ⟨3884546229426835854661, 0, 10, 1, 0⟩), (3169, ⟨56160035985706815117, 61, 16, (-33705162011222390607), 37⟩), (10106, ⟨64358588907355504724, 70, 16, (-33705162011222390607), 37⟩), (12157, ⟨365885626656504, 0, 0, 1, 0⟩)]⟩
      ]⟩,
      ⟨261865568616676714607770, 860651291502992840196096, [
        ⟨261865568616676714607770, 860651291502992840196096, [(0, ⟨1818510893171366073664, 0, 12, 1, 0⟩), (12218, ⟨171285642757778, 0, 0, 1, 0⟩)]⟩
      ]⟩
    ]⟩
]

private theorem plan_valid : plan.all phaseGroupValid = true := by decide +kernel

private def requestOK (occ : ℕ) (q : RequestRay) : Bool :=
  plan.all (phaseGroupOK occ q)

private theorem request_sound (occ : ℕ) (q : RequestRay) (ok : requestOK occ q = true) :
    ∀ pg ∈ plan, ∀ sg ∈ pg.groups, ∀ r ∈ sg.rays, ∀ t n,
      parent q t = r.B + r.S * n → Good (source q t) := by
  intro pg hpg sg hsg r hr t n contact
  exact phaseGroup_sound occ q pg
    (List.all_eq_true.mp plan_valid pg hpg)
    (List.all_eq_true.mp ok pg hpg) sg hsg r hr t n contact

private def listOK : ℕ → List RequestRay → Bool
  | _, [] => true
  | i, q :: qs => requestOK i q && listOK (i + 1) qs

private theorem list_sound (i : ℕ) (qs : List RequestRay) (ok : listOK i qs = true) :
    ∀ q ∈ qs, ∀ pg ∈ plan, ∀ sg ∈ pg.groups, ∀ r ∈ sg.rays, ∀ t n,
      parent q t = r.B + r.S * n → Good (source q t) := by
  induction qs generalizing i with
  | nil => simp
  | cons q qs ih =>
    simp only [listOK, Bool.and_eq_true] at ok
    intro q' mem pg hpg sg hsg r hr t n contact
    rcases List.mem_cons.mp mem with eq | mem
    · subst q'
      exact request_sound i q ok.1 pg hpg sg hsg r hr t n contact
    · exact ih (i + 1) ok.2 q' mem pg hpg sg hsg r hr t n contact

private def targetPairs : List (ℕ × ℕ) :=
  (([8, 14, 37, 41, 44, 50, 55, 59, 62, 64, 68, 71, 77, 82, 86, 95, 98, 100, 104, 118, 122, 127, 131, 136, 143, 145, 149, 152, 158, 163, 167, 170, 179, 190, 199, 203, 206, 217, 221, 224, 230, 235] : List ℕ).map
    (fun r => (393451608463849763722 + 420239888429195722752 * r,
      102118292888294560628736)) ++
   [(15195413550432741474250, 17930235239645684170752),
    (5825805649461588285802, 19147179916555230117888),
    (19965403495397635806538, 23906980319527578894336),
    (59751576262543186667386, 60514543933804184076288),
    (83194080730146064432810, 143441881917165473366016),
    (182916444150335887113610, 286883763834330946732032),
    (17483103128172574799722, 860651291502992840196096),
    (261865568616676714607770, 860651291502992840196096),
    (559374657037464363071338, 860651291502992840196096),
    (591250630796834468263786, 860651291502992840196096),
    (504992185423600578199498, 1147535055337323786928128),
    (1142511660611002682048458, 1147535055337323786928128),
    (653118805293204264321034, 1290976937254489260294144),
    (796560687210369737687050, 1290976937254489260294144),
    (962459677775053244587114, 3442605166011971360784384),
    (3257529788449700818443370, 3442605166011971360784384)])

private def pairInPlan (p : ℕ × ℕ) : Bool :=
  plan.any (fun pg => pg.groups.any (fun sg => sg.rays.any (fun r => r.B == p.1 && r.S == p.2)))

private theorem targetPairs_covered : targetPairs.all pairInPlan = true := by decide +kernel

private theorem exists_ray_of_target {B S : ℕ} (h : (B, S) ∈ targetPairs) :
    ∃ pg ∈ plan, ∃ sg ∈ pg.groups, ∃ r ∈ sg.rays, r.B = B ∧ r.S = S := by
  have hp := List.all_eq_true.mp targetPairs_covered (B, S) h
  obtain ⟨pg, hpg, h1⟩ := List.any_eq_true.mp hp
  obtain ⟨sg, hsg, h2⟩ := List.any_eq_true.mp h1
  obtain ⟨r, hr, h3⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨pg, hpg, sg, hsg, r, hr, h3.1, h3.2⟩

private theorem chunk_count : TriplingMersenneSupport.chunks.length = 295 := by decide +kernel

private def chunkOK (i : ℕ) : Bool :=
  listOK (2 + 64 * i) (decodeChunk (TriplingMersenneSupport.chunks[i]!))

private theorem initial_checked : listOK 0 TriplingMersenneSupport.initialRequests = true := by
  decide +kernel

private theorem checked_000 : chunkOK 0 = true := by decide +kernel
private theorem checked_001 : chunkOK 1 = true := by decide +kernel
private theorem checked_002 : chunkOK 2 = true := by decide +kernel
private theorem checked_003 : chunkOK 3 = true := by decide +kernel
private theorem checked_004 : chunkOK 4 = true := by decide +kernel
private theorem checked_005 : chunkOK 5 = true := by decide +kernel
private theorem checked_006 : chunkOK 6 = true := by decide +kernel
private theorem checked_007 : chunkOK 7 = true := by decide +kernel
private theorem checked_008 : chunkOK 8 = true := by decide +kernel
private theorem checked_009 : chunkOK 9 = true := by decide +kernel
private theorem checked_010 : chunkOK 10 = true := by decide +kernel
private theorem checked_011 : chunkOK 11 = true := by decide +kernel
private theorem checked_012 : chunkOK 12 = true := by decide +kernel
private theorem checked_013 : chunkOK 13 = true := by decide +kernel
private theorem checked_014 : chunkOK 14 = true := by decide +kernel
private theorem checked_015 : chunkOK 15 = true := by decide +kernel
private theorem checked_016 : chunkOK 16 = true := by decide +kernel
private theorem checked_017 : chunkOK 17 = true := by decide +kernel
private theorem checked_018 : chunkOK 18 = true := by decide +kernel
private theorem checked_019 : chunkOK 19 = true := by decide +kernel
private theorem checked_020 : chunkOK 20 = true := by decide +kernel
private theorem checked_021 : chunkOK 21 = true := by decide +kernel
private theorem checked_022 : chunkOK 22 = true := by decide +kernel
private theorem checked_023 : chunkOK 23 = true := by decide +kernel
private theorem checked_024 : chunkOK 24 = true := by decide +kernel
private theorem checked_025 : chunkOK 25 = true := by decide +kernel
private theorem checked_026 : chunkOK 26 = true := by decide +kernel
private theorem checked_027 : chunkOK 27 = true := by decide +kernel
private theorem checked_028 : chunkOK 28 = true := by decide +kernel
private theorem checked_029 : chunkOK 29 = true := by decide +kernel
private theorem checked_030 : chunkOK 30 = true := by decide +kernel
private theorem checked_031 : chunkOK 31 = true := by decide +kernel
private theorem checked_032 : chunkOK 32 = true := by decide +kernel
private theorem checked_033 : chunkOK 33 = true := by decide +kernel
private theorem checked_034 : chunkOK 34 = true := by decide +kernel
private theorem checked_035 : chunkOK 35 = true := by decide +kernel
private theorem checked_036 : chunkOK 36 = true := by decide +kernel
private theorem checked_037 : chunkOK 37 = true := by decide +kernel
private theorem checked_038 : chunkOK 38 = true := by decide +kernel
private theorem checked_039 : chunkOK 39 = true := by decide +kernel
private theorem checked_040 : chunkOK 40 = true := by decide +kernel
private theorem checked_041 : chunkOK 41 = true := by decide +kernel
private theorem checked_042 : chunkOK 42 = true := by decide +kernel
private theorem checked_043 : chunkOK 43 = true := by decide +kernel
private theorem checked_044 : chunkOK 44 = true := by decide +kernel
private theorem checked_045 : chunkOK 45 = true := by decide +kernel
private theorem checked_046 : chunkOK 46 = true := by decide +kernel
private theorem checked_047 : chunkOK 47 = true := by decide +kernel
private theorem checked_048 : chunkOK 48 = true := by decide +kernel
private theorem checked_049 : chunkOK 49 = true := by decide +kernel
private theorem checked_050 : chunkOK 50 = true := by decide +kernel
private theorem checked_051 : chunkOK 51 = true := by decide +kernel
private theorem checked_052 : chunkOK 52 = true := by decide +kernel
private theorem checked_053 : chunkOK 53 = true := by decide +kernel
private theorem checked_054 : chunkOK 54 = true := by decide +kernel
private theorem checked_055 : chunkOK 55 = true := by decide +kernel
private theorem checked_056 : chunkOK 56 = true := by decide +kernel
private theorem checked_057 : chunkOK 57 = true := by decide +kernel
private theorem checked_058 : chunkOK 58 = true := by decide +kernel
private theorem checked_059 : chunkOK 59 = true := by decide +kernel
private theorem checked_060 : chunkOK 60 = true := by decide +kernel
private theorem checked_061 : chunkOK 61 = true := by decide +kernel
private theorem checked_062 : chunkOK 62 = true := by decide +kernel
private theorem checked_063 : chunkOK 63 = true := by decide +kernel
private theorem checked_064 : chunkOK 64 = true := by decide +kernel
private theorem checked_065 : chunkOK 65 = true := by decide +kernel
private theorem checked_066 : chunkOK 66 = true := by decide +kernel
private theorem checked_067 : chunkOK 67 = true := by decide +kernel
private theorem checked_068 : chunkOK 68 = true := by decide +kernel
private theorem checked_069 : chunkOK 69 = true := by decide +kernel
private theorem checked_070 : chunkOK 70 = true := by decide +kernel
private theorem checked_071 : chunkOK 71 = true := by decide +kernel
private theorem checked_072 : chunkOK 72 = true := by decide +kernel
private theorem checked_073 : chunkOK 73 = true := by decide +kernel
private theorem checked_074 : chunkOK 74 = true := by decide +kernel
private theorem checked_075 : chunkOK 75 = true := by decide +kernel
private theorem checked_076 : chunkOK 76 = true := by decide +kernel
private theorem checked_077 : chunkOK 77 = true := by decide +kernel
private theorem checked_078 : chunkOK 78 = true := by decide +kernel
private theorem checked_079 : chunkOK 79 = true := by decide +kernel
private theorem checked_080 : chunkOK 80 = true := by decide +kernel
private theorem checked_081 : chunkOK 81 = true := by decide +kernel
private theorem checked_082 : chunkOK 82 = true := by decide +kernel
private theorem checked_083 : chunkOK 83 = true := by decide +kernel
private theorem checked_084 : chunkOK 84 = true := by decide +kernel
private theorem checked_085 : chunkOK 85 = true := by decide +kernel
private theorem checked_086 : chunkOK 86 = true := by decide +kernel
private theorem checked_087 : chunkOK 87 = true := by decide +kernel
private theorem checked_088 : chunkOK 88 = true := by decide +kernel
private theorem checked_089 : chunkOK 89 = true := by decide +kernel
private theorem checked_090 : chunkOK 90 = true := by decide +kernel
private theorem checked_091 : chunkOK 91 = true := by decide +kernel
private theorem checked_092 : chunkOK 92 = true := by decide +kernel
private theorem checked_093 : chunkOK 93 = true := by decide +kernel
private theorem checked_094 : chunkOK 94 = true := by decide +kernel
private theorem checked_095 : chunkOK 95 = true := by decide +kernel
private theorem checked_096 : chunkOK 96 = true := by decide +kernel
private theorem checked_097 : chunkOK 97 = true := by decide +kernel
private theorem checked_098 : chunkOK 98 = true := by decide +kernel
private theorem checked_099 : chunkOK 99 = true := by decide +kernel
private theorem checked_100 : chunkOK 100 = true := by decide +kernel
private theorem checked_101 : chunkOK 101 = true := by decide +kernel
private theorem checked_102 : chunkOK 102 = true := by decide +kernel
private theorem checked_103 : chunkOK 103 = true := by decide +kernel
private theorem checked_104 : chunkOK 104 = true := by decide +kernel
private theorem checked_105 : chunkOK 105 = true := by decide +kernel
private theorem checked_106 : chunkOK 106 = true := by decide +kernel
private theorem checked_107 : chunkOK 107 = true := by decide +kernel
private theorem checked_108 : chunkOK 108 = true := by decide +kernel
private theorem checked_109 : chunkOK 109 = true := by decide +kernel
private theorem checked_110 : chunkOK 110 = true := by decide +kernel
private theorem checked_111 : chunkOK 111 = true := by decide +kernel
private theorem checked_112 : chunkOK 112 = true := by decide +kernel
private theorem checked_113 : chunkOK 113 = true := by decide +kernel
private theorem checked_114 : chunkOK 114 = true := by decide +kernel
private theorem checked_115 : chunkOK 115 = true := by decide +kernel
private theorem checked_116 : chunkOK 116 = true := by decide +kernel
private theorem checked_117 : chunkOK 117 = true := by decide +kernel
private theorem checked_118 : chunkOK 118 = true := by decide +kernel
private theorem checked_119 : chunkOK 119 = true := by decide +kernel
private theorem checked_120 : chunkOK 120 = true := by decide +kernel
private theorem checked_121 : chunkOK 121 = true := by decide +kernel
private theorem checked_122 : chunkOK 122 = true := by decide +kernel
private theorem checked_123 : chunkOK 123 = true := by decide +kernel
private theorem checked_124 : chunkOK 124 = true := by decide +kernel
private theorem checked_125 : chunkOK 125 = true := by decide +kernel
private theorem checked_126 : chunkOK 126 = true := by decide +kernel
private theorem checked_127 : chunkOK 127 = true := by decide +kernel
private theorem checked_128 : chunkOK 128 = true := by decide +kernel
private theorem checked_129 : chunkOK 129 = true := by decide +kernel
private theorem checked_130 : chunkOK 130 = true := by decide +kernel
private theorem checked_131 : chunkOK 131 = true := by decide +kernel
private theorem checked_132 : chunkOK 132 = true := by decide +kernel
private theorem checked_133 : chunkOK 133 = true := by decide +kernel
private theorem checked_134 : chunkOK 134 = true := by decide +kernel
private theorem checked_135 : chunkOK 135 = true := by decide +kernel
private theorem checked_136 : chunkOK 136 = true := by decide +kernel
private theorem checked_137 : chunkOK 137 = true := by decide +kernel
private theorem checked_138 : chunkOK 138 = true := by decide +kernel
private theorem checked_139 : chunkOK 139 = true := by decide +kernel
private theorem checked_140 : chunkOK 140 = true := by decide +kernel
private theorem checked_141 : chunkOK 141 = true := by decide +kernel
private theorem checked_142 : chunkOK 142 = true := by decide +kernel
private theorem checked_143 : chunkOK 143 = true := by decide +kernel
private theorem checked_144 : chunkOK 144 = true := by decide +kernel
private theorem checked_145 : chunkOK 145 = true := by decide +kernel
private theorem checked_146 : chunkOK 146 = true := by decide +kernel
private theorem checked_147 : chunkOK 147 = true := by decide +kernel
private theorem checked_148 : chunkOK 148 = true := by decide +kernel
private theorem checked_149 : chunkOK 149 = true := by decide +kernel
private theorem checked_150 : chunkOK 150 = true := by decide +kernel
private theorem checked_151 : chunkOK 151 = true := by decide +kernel
private theorem checked_152 : chunkOK 152 = true := by decide +kernel
private theorem checked_153 : chunkOK 153 = true := by decide +kernel
private theorem checked_154 : chunkOK 154 = true := by decide +kernel
private theorem checked_155 : chunkOK 155 = true := by decide +kernel
private theorem checked_156 : chunkOK 156 = true := by decide +kernel
private theorem checked_157 : chunkOK 157 = true := by decide +kernel
private theorem checked_158 : chunkOK 158 = true := by decide +kernel
private theorem checked_159 : chunkOK 159 = true := by decide +kernel
private theorem checked_160 : chunkOK 160 = true := by decide +kernel
private theorem checked_161 : chunkOK 161 = true := by decide +kernel
private theorem checked_162 : chunkOK 162 = true := by decide +kernel
private theorem checked_163 : chunkOK 163 = true := by decide +kernel
private theorem checked_164 : chunkOK 164 = true := by decide +kernel
private theorem checked_165 : chunkOK 165 = true := by decide +kernel
private theorem checked_166 : chunkOK 166 = true := by decide +kernel
private theorem checked_167 : chunkOK 167 = true := by decide +kernel
private theorem checked_168 : chunkOK 168 = true := by decide +kernel
private theorem checked_169 : chunkOK 169 = true := by decide +kernel
private theorem checked_170 : chunkOK 170 = true := by decide +kernel
private theorem checked_171 : chunkOK 171 = true := by decide +kernel
private theorem checked_172 : chunkOK 172 = true := by decide +kernel
private theorem checked_173 : chunkOK 173 = true := by decide +kernel
private theorem checked_174 : chunkOK 174 = true := by decide +kernel
private theorem checked_175 : chunkOK 175 = true := by decide +kernel
private theorem checked_176 : chunkOK 176 = true := by decide +kernel
private theorem checked_177 : chunkOK 177 = true := by decide +kernel
private theorem checked_178 : chunkOK 178 = true := by decide +kernel
private theorem checked_179 : chunkOK 179 = true := by decide +kernel
private theorem checked_180 : chunkOK 180 = true := by decide +kernel
private theorem checked_181 : chunkOK 181 = true := by decide +kernel
private theorem checked_182 : chunkOK 182 = true := by decide +kernel
private theorem checked_183 : chunkOK 183 = true := by decide +kernel
private theorem checked_184 : chunkOK 184 = true := by decide +kernel
private theorem checked_185 : chunkOK 185 = true := by decide +kernel
private theorem checked_186 : chunkOK 186 = true := by decide +kernel
private theorem checked_187 : chunkOK 187 = true := by decide +kernel
private theorem checked_188 : chunkOK 188 = true := by decide +kernel
private theorem checked_189 : chunkOK 189 = true := by decide +kernel
private theorem checked_190 : chunkOK 190 = true := by decide +kernel
private theorem checked_191 : chunkOK 191 = true := by decide +kernel
private theorem checked_192 : chunkOK 192 = true := by decide +kernel
private theorem checked_193 : chunkOK 193 = true := by decide +kernel
private theorem checked_194 : chunkOK 194 = true := by decide +kernel
private theorem checked_195 : chunkOK 195 = true := by decide +kernel
private theorem checked_196 : chunkOK 196 = true := by decide +kernel
private theorem checked_197 : chunkOK 197 = true := by decide +kernel
private theorem checked_198 : chunkOK 198 = true := by decide +kernel
private theorem checked_199 : chunkOK 199 = true := by decide +kernel
private theorem checked_200 : chunkOK 200 = true := by decide +kernel
private theorem checked_201 : chunkOK 201 = true := by decide +kernel
private theorem checked_202 : chunkOK 202 = true := by decide +kernel
private theorem checked_203 : chunkOK 203 = true := by decide +kernel
private theorem checked_204 : chunkOK 204 = true := by decide +kernel
private theorem checked_205 : chunkOK 205 = true := by decide +kernel
private theorem checked_206 : chunkOK 206 = true := by decide +kernel
private theorem checked_207 : chunkOK 207 = true := by decide +kernel
private theorem checked_208 : chunkOK 208 = true := by decide +kernel
private theorem checked_209 : chunkOK 209 = true := by decide +kernel
private theorem checked_210 : chunkOK 210 = true := by decide +kernel
private theorem checked_211 : chunkOK 211 = true := by decide +kernel
private theorem checked_212 : chunkOK 212 = true := by decide +kernel
private theorem checked_213 : chunkOK 213 = true := by decide +kernel
private theorem checked_214 : chunkOK 214 = true := by decide +kernel
private theorem checked_215 : chunkOK 215 = true := by decide +kernel
private theorem checked_216 : chunkOK 216 = true := by decide +kernel
private theorem checked_217 : chunkOK 217 = true := by decide +kernel
private theorem checked_218 : chunkOK 218 = true := by decide +kernel
private theorem checked_219 : chunkOK 219 = true := by decide +kernel
private theorem checked_220 : chunkOK 220 = true := by decide +kernel
private theorem checked_221 : chunkOK 221 = true := by decide +kernel
private theorem checked_222 : chunkOK 222 = true := by decide +kernel
private theorem checked_223 : chunkOK 223 = true := by decide +kernel
private theorem checked_224 : chunkOK 224 = true := by decide +kernel
private theorem checked_225 : chunkOK 225 = true := by decide +kernel
private theorem checked_226 : chunkOK 226 = true := by decide +kernel
private theorem checked_227 : chunkOK 227 = true := by decide +kernel
private theorem checked_228 : chunkOK 228 = true := by decide +kernel
private theorem checked_229 : chunkOK 229 = true := by decide +kernel
private theorem checked_230 : chunkOK 230 = true := by decide +kernel
private theorem checked_231 : chunkOK 231 = true := by decide +kernel
private theorem checked_232 : chunkOK 232 = true := by decide +kernel
private theorem checked_233 : chunkOK 233 = true := by decide +kernel
private theorem checked_234 : chunkOK 234 = true := by decide +kernel
private theorem checked_235 : chunkOK 235 = true := by decide +kernel
private theorem checked_236 : chunkOK 236 = true := by decide +kernel
private theorem checked_237 : chunkOK 237 = true := by decide +kernel
private theorem checked_238 : chunkOK 238 = true := by decide +kernel
private theorem checked_239 : chunkOK 239 = true := by decide +kernel
private theorem checked_240 : chunkOK 240 = true := by decide +kernel
private theorem checked_241 : chunkOK 241 = true := by decide +kernel
private theorem checked_242 : chunkOK 242 = true := by decide +kernel
private theorem checked_243 : chunkOK 243 = true := by decide +kernel
private theorem checked_244 : chunkOK 244 = true := by decide +kernel
private theorem checked_245 : chunkOK 245 = true := by decide +kernel
private theorem checked_246 : chunkOK 246 = true := by decide +kernel
private theorem checked_247 : chunkOK 247 = true := by decide +kernel
private theorem checked_248 : chunkOK 248 = true := by decide +kernel
private theorem checked_249 : chunkOK 249 = true := by decide +kernel
private theorem checked_250 : chunkOK 250 = true := by decide +kernel
private theorem checked_251 : chunkOK 251 = true := by decide +kernel
private theorem checked_252 : chunkOK 252 = true := by decide +kernel
private theorem checked_253 : chunkOK 253 = true := by decide +kernel
private theorem checked_254 : chunkOK 254 = true := by decide +kernel
private theorem checked_255 : chunkOK 255 = true := by decide +kernel
private theorem checked_256 : chunkOK 256 = true := by decide +kernel
private theorem checked_257 : chunkOK 257 = true := by decide +kernel
private theorem checked_258 : chunkOK 258 = true := by decide +kernel
private theorem checked_259 : chunkOK 259 = true := by decide +kernel
private theorem checked_260 : chunkOK 260 = true := by decide +kernel
private theorem checked_261 : chunkOK 261 = true := by decide +kernel
private theorem checked_262 : chunkOK 262 = true := by decide +kernel
private theorem checked_263 : chunkOK 263 = true := by decide +kernel
private theorem checked_264 : chunkOK 264 = true := by decide +kernel
private theorem checked_265 : chunkOK 265 = true := by decide +kernel
private theorem checked_266 : chunkOK 266 = true := by decide +kernel
private theorem checked_267 : chunkOK 267 = true := by decide +kernel
private theorem checked_268 : chunkOK 268 = true := by decide +kernel
private theorem checked_269 : chunkOK 269 = true := by decide +kernel
private theorem checked_270 : chunkOK 270 = true := by decide +kernel
private theorem checked_271 : chunkOK 271 = true := by decide +kernel
private theorem checked_272 : chunkOK 272 = true := by decide +kernel
private theorem checked_273 : chunkOK 273 = true := by decide +kernel
private theorem checked_274 : chunkOK 274 = true := by decide +kernel
private theorem checked_275 : chunkOK 275 = true := by decide +kernel
private theorem checked_276 : chunkOK 276 = true := by decide +kernel
private theorem checked_277 : chunkOK 277 = true := by decide +kernel
private theorem checked_278 : chunkOK 278 = true := by decide +kernel
private theorem checked_279 : chunkOK 279 = true := by decide +kernel
private theorem checked_280 : chunkOK 280 = true := by decide +kernel
private theorem checked_281 : chunkOK 281 = true := by decide +kernel
private theorem checked_282 : chunkOK 282 = true := by decide +kernel
private theorem checked_283 : chunkOK 283 = true := by decide +kernel
private theorem checked_284 : chunkOK 284 = true := by decide +kernel
private theorem checked_285 : chunkOK 285 = true := by decide +kernel
private theorem checked_286 : chunkOK 286 = true := by decide +kernel
private theorem checked_287 : chunkOK 287 = true := by decide +kernel
private theorem checked_288 : chunkOK 288 = true := by decide +kernel
private theorem checked_289 : chunkOK 289 = true := by decide +kernel
private theorem checked_290 : chunkOK 290 = true := by decide +kernel
private theorem checked_291 : chunkOK 291 = true := by decide +kernel
private theorem checked_292 : chunkOK 292 = true := by decide +kernel
private theorem checked_293 : chunkOK 293 = true := by decide +kernel
private theorem checked_294 : chunkOK 294 = true := by decide +kernel

private theorem all_checked (i : Fin 295) : chunkOK i.val = true := by
  fin_cases i
  · exact checked_000
  · exact checked_001
  · exact checked_002
  · exact checked_003
  · exact checked_004
  · exact checked_005
  · exact checked_006
  · exact checked_007
  · exact checked_008
  · exact checked_009
  · exact checked_010
  · exact checked_011
  · exact checked_012
  · exact checked_013
  · exact checked_014
  · exact checked_015
  · exact checked_016
  · exact checked_017
  · exact checked_018
  · exact checked_019
  · exact checked_020
  · exact checked_021
  · exact checked_022
  · exact checked_023
  · exact checked_024
  · exact checked_025
  · exact checked_026
  · exact checked_027
  · exact checked_028
  · exact checked_029
  · exact checked_030
  · exact checked_031
  · exact checked_032
  · exact checked_033
  · exact checked_034
  · exact checked_035
  · exact checked_036
  · exact checked_037
  · exact checked_038
  · exact checked_039
  · exact checked_040
  · exact checked_041
  · exact checked_042
  · exact checked_043
  · exact checked_044
  · exact checked_045
  · exact checked_046
  · exact checked_047
  · exact checked_048
  · exact checked_049
  · exact checked_050
  · exact checked_051
  · exact checked_052
  · exact checked_053
  · exact checked_054
  · exact checked_055
  · exact checked_056
  · exact checked_057
  · exact checked_058
  · exact checked_059
  · exact checked_060
  · exact checked_061
  · exact checked_062
  · exact checked_063
  · exact checked_064
  · exact checked_065
  · exact checked_066
  · exact checked_067
  · exact checked_068
  · exact checked_069
  · exact checked_070
  · exact checked_071
  · exact checked_072
  · exact checked_073
  · exact checked_074
  · exact checked_075
  · exact checked_076
  · exact checked_077
  · exact checked_078
  · exact checked_079
  · exact checked_080
  · exact checked_081
  · exact checked_082
  · exact checked_083
  · exact checked_084
  · exact checked_085
  · exact checked_086
  · exact checked_087
  · exact checked_088
  · exact checked_089
  · exact checked_090
  · exact checked_091
  · exact checked_092
  · exact checked_093
  · exact checked_094
  · exact checked_095
  · exact checked_096
  · exact checked_097
  · exact checked_098
  · exact checked_099
  · exact checked_100
  · exact checked_101
  · exact checked_102
  · exact checked_103
  · exact checked_104
  · exact checked_105
  · exact checked_106
  · exact checked_107
  · exact checked_108
  · exact checked_109
  · exact checked_110
  · exact checked_111
  · exact checked_112
  · exact checked_113
  · exact checked_114
  · exact checked_115
  · exact checked_116
  · exact checked_117
  · exact checked_118
  · exact checked_119
  · exact checked_120
  · exact checked_121
  · exact checked_122
  · exact checked_123
  · exact checked_124
  · exact checked_125
  · exact checked_126
  · exact checked_127
  · exact checked_128
  · exact checked_129
  · exact checked_130
  · exact checked_131
  · exact checked_132
  · exact checked_133
  · exact checked_134
  · exact checked_135
  · exact checked_136
  · exact checked_137
  · exact checked_138
  · exact checked_139
  · exact checked_140
  · exact checked_141
  · exact checked_142
  · exact checked_143
  · exact checked_144
  · exact checked_145
  · exact checked_146
  · exact checked_147
  · exact checked_148
  · exact checked_149
  · exact checked_150
  · exact checked_151
  · exact checked_152
  · exact checked_153
  · exact checked_154
  · exact checked_155
  · exact checked_156
  · exact checked_157
  · exact checked_158
  · exact checked_159
  · exact checked_160
  · exact checked_161
  · exact checked_162
  · exact checked_163
  · exact checked_164
  · exact checked_165
  · exact checked_166
  · exact checked_167
  · exact checked_168
  · exact checked_169
  · exact checked_170
  · exact checked_171
  · exact checked_172
  · exact checked_173
  · exact checked_174
  · exact checked_175
  · exact checked_176
  · exact checked_177
  · exact checked_178
  · exact checked_179
  · exact checked_180
  · exact checked_181
  · exact checked_182
  · exact checked_183
  · exact checked_184
  · exact checked_185
  · exact checked_186
  · exact checked_187
  · exact checked_188
  · exact checked_189
  · exact checked_190
  · exact checked_191
  · exact checked_192
  · exact checked_193
  · exact checked_194
  · exact checked_195
  · exact checked_196
  · exact checked_197
  · exact checked_198
  · exact checked_199
  · exact checked_200
  · exact checked_201
  · exact checked_202
  · exact checked_203
  · exact checked_204
  · exact checked_205
  · exact checked_206
  · exact checked_207
  · exact checked_208
  · exact checked_209
  · exact checked_210
  · exact checked_211
  · exact checked_212
  · exact checked_213
  · exact checked_214
  · exact checked_215
  · exact checked_216
  · exact checked_217
  · exact checked_218
  · exact checked_219
  · exact checked_220
  · exact checked_221
  · exact checked_222
  · exact checked_223
  · exact checked_224
  · exact checked_225
  · exact checked_226
  · exact checked_227
  · exact checked_228
  · exact checked_229
  · exact checked_230
  · exact checked_231
  · exact checked_232
  · exact checked_233
  · exact checked_234
  · exact checked_235
  · exact checked_236
  · exact checked_237
  · exact checked_238
  · exact checked_239
  · exact checked_240
  · exact checked_241
  · exact checked_242
  · exact checked_243
  · exact checked_244
  · exact checked_245
  · exact checked_246
  · exact checked_247
  · exact checked_248
  · exact checked_249
  · exact checked_250
  · exact checked_251
  · exact checked_252
  · exact checked_253
  · exact checked_254
  · exact checked_255
  · exact checked_256
  · exact checked_257
  · exact checked_258
  · exact checked_259
  · exact checked_260
  · exact checked_261
  · exact checked_262
  · exact checked_263
  · exact checked_264
  · exact checked_265
  · exact checked_266
  · exact checked_267
  · exact checked_268
  · exact checked_269
  · exact checked_270
  · exact checked_271
  · exact checked_272
  · exact checked_273
  · exact checked_274
  · exact checked_275
  · exact checked_276
  · exact checked_277
  · exact checked_278
  · exact checked_279
  · exact checked_280
  · exact checked_281
  · exact checked_282
  · exact checked_283
  · exact checked_284
  · exact checked_285
  · exact checked_286
  · exact checked_287
  · exact checked_288
  · exact checked_289
  · exact checked_290
  · exact checked_291
  · exact checked_292
  · exact checked_293
  · exact checked_294

private theorem all_requests :
    ∀ q ∈ TriplingMersenneSupport.paperRequests,
      ∀ pg ∈ plan, ∀ sg ∈ pg.groups, ∀ r ∈ sg.rays, ∀ t n,
        parent q t = r.B + r.S * n → Good (source q t) := by
  intro q mem
  change q ∈ TriplingMersenneSupport.initialRequests ++
    TriplingMersenneSupport.chunks.flatMap decodeChunk at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact list_sound 0 _ initial_checked q mem
  · obtain ⟨c, cm, qm⟩ := List.mem_flatMap.mp mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp cm
    have small : i < 295 := by simpa only [chunk_count] using hi
    have checked := all_checked ⟨i, small⟩
    change listOK (2 + 64 * i) (decodeChunk (TriplingMersenneSupport.chunks[i]!)) = true at checked
    rw [getElem!_pos TriplingMersenneSupport.chunks i hi, eq] at checked
    exact list_sound (2 + 64 * i) _ checked q qm

theorem additional_offset_not_requested (B S n : ℕ)
    (family : (B, S) ∈
      (([8, 14, 37, 41, 44, 50, 55, 59, 62, 64, 68, 71, 77, 82, 86, 95, 98, 100, 104, 118, 122, 127, 131, 136, 143, 145, 149, 152, 158, 163, 167, 170, 179, 190, 199, 203, 206, 217, 221, 224, 230, 235] : List ℕ).map
        (fun r => (393451608463849763722 + 420239888429195722752 * r,
          102118292888294560628736)) ++
       [(15195413550432741474250, 17930235239645684170752),
        (5825805649461588285802, 19147179916555230117888),
        (19965403495397635806538, 23906980319527578894336),
        (59751576262543186667386, 60514543933804184076288),
        (83194080730146064432810, 143441881917165473366016),
        (182916444150335887113610, 286883763834330946732032),
        (17483103128172574799722, 860651291502992840196096),
        (261865568616676714607770, 860651291502992840196096),
        (559374657037464363071338, 860651291502992840196096),
        (591250630796834468263786, 860651291502992840196096),
        (504992185423600578199498, 1147535055337323786928128),
        (1142511660611002682048458, 1147535055337323786928128),
        (653118805293204264321034, 1290976937254489260294144),
        (796560687210369737687050, 1290976937254489260294144),
        (962459677775053244587114, 3442605166011971360784384),
        (3257529788449700818443370, 3442605166011971360784384)])) :
    ¬ OneFamilyOffsetSourceBypass.SStarAvoidOffset (B + S * n) := by
  intro requested
  obtain ⟨q, mem, t, _, contact, _, live, _, avoid⟩ := requested
  obtain ⟨pg, hpg, sg, hsg, r, hr, hB, hS⟩ := exists_ray_of_target family
  have contact' : parent q t = r.B + r.S * n := by rw [hB, hS]; exact contact
  have checked := all_requests q mem pg hpg sg hsg r hr t n contact'
  rcases checked with drop | ray
  · unfold OneFamilyRetainedSource.live at live
    rw [drop] at live
    contradiction
  · apply avoid
    simpa only [offsetSourceBase] using ray

end CollatzConjecture.OneFamilyAdditionalOffsetParentOmission
#print axioms CollatzConjecture.OneFamilyAdditionalOffsetParentOmission.additional_offset_not_requested
