import Collatz.Community.Ledger.LiftCount

namespace CollatzConjecture.DistinctLiftCutoff

open ExactJoin

set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Potential `Φ(w)`, as a rational, defined from the offset formula.
For a word with `p` letters `true` (inverse odds), `wt w = offset w / 3^p - 1 + 2^length / 3^p`. -/
def wt (w : List Bool) : ℚ :=
  (offset w : ℚ) / (3 : ℚ) ^ (w.count true) - 1 +
    (2 : ℚ) ^ (w.length) / (3 : ℚ) ^ (w.count true)

theorem wt_nil : wt [] = 0 := by simp [wt, offset]

theorem count_true_replicate_false (g : ℕ) :
    (List.replicate g false).count true = 0 := by
  induction g with
  | zero => rfl
  | succ g ih => rw [List.replicate_succ]; simp [List.count_cons, ih]

theorem count_false_replicate_false (g : ℕ) :
    (List.replicate g false).count false = g := by
  induction g with
  | zero => rfl
  | succ g ih => rw [List.replicate_succ]; simp [List.count_cons, ih]

theorem count_true_replicate_true (g : ℕ) :
    (List.replicate g true).count true = g := by
  induction g with
  | zero => rfl
  | succ g ih => rw [List.replicate_succ]; simp [List.count_cons, ih]

theorem count_add_len (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      have h1 : (false :: w).count true = w.count true := by
        simp [List.count_cons]
      have h2 : (false :: w).count false = w.count false + 1 := by
        simp [List.count_cons]
      rw [h1, h2]
      simp only [List.length_cons]
      omega
    | true =>
      have h1 : (false :: w).count true = w.count true := by
        simp [List.count_cons]
      have h2 : (true :: w).count true = w.count true + 1 := by
        simp [List.count_cons]
      have h3 : (true :: w).count false = w.count false := by
        simp [List.count_cons]
      rw [h2, h3]
      simp only [List.length_cons]
      omega

theorem count_false_eq {w : List Bool} {p b : ℕ}
    (hlen : w.length = p + b) (hcnt : w.count true = p) :
    w.count false = b := by
  have h := count_add_len w
  rw [hcnt, hlen] at h
  omega

theorem wt_append (u v : List Bool) :
    wt (u ++ v) = ((2 : ℚ) ^ v.length / (3 : ℚ) ^ (v.count true)) * wt u + wt v := by
  have h3u : (3 : ℚ) ^ (u.count true) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3v : (3 : ℚ) ^ (v.count true) ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold wt
  rw [offset_append, List.length_append, List.count_append]
  push_cast
  simp only [pow_add]
  field_simp [h3u, h3v] <;> ring

theorem wt_true_singleton : wt [true] = 0 := by norm_num [wt, offset]

theorem wt_false_singleton : wt [false] = 1 := by norm_num [wt, offset]

theorem wt_snoc_true (u : List Bool) : wt (u ++ [true]) = (2 / 3 : ℚ) * wt u := by
  have hlen : ([true] : List Bool).length = 1 := rfl
  have hcnt : ([true] : List Bool).count true = 1 := rfl
  rw [wt_append, wt_true_singleton, hlen, hcnt]
  simp only [pow_one]
  ring

theorem wt_snoc_false (u : List Bool) :
    wt (u ++ [false]) = 2 * wt u + 1 := by
  have hlen : ([false] : List Bool).length = 1 := rfl
  have hcnt : ([false] : List Bool).count true = 0 := rfl
  rw [wt_append, wt_false_singleton, hlen, hcnt]
  simp only [pow_one, pow_zero]
  ring

theorem wt_bounds (w : List Bool) :
    0 ≤ wt w ∧ wt w ≤ (2 : ℚ) ^ (w.count false) - 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [wt_nil], by simp [wt_nil]⟩
  | append_singleton u b ih =>
    cases b with
    | false =>
      have hcnt : (u ++ [false]).count false = u.count false + 1 := by
        simp [List.count_append]
      rw [wt_snoc_false, hcnt, pow_succ]
      constructor <;> linarith only [ih.1, ih.2]
    | true =>
      have hcnt : (u ++ [true]).count false = u.count false := by
        simp [List.count_append]
      rw [wt_snoc_true, hcnt]
      constructor <;> linarith only [ih.1, ih.2]

theorem wt_replicate_false (g : ℕ) :
    wt (List.replicate g false) = (2 : ℚ) ^ g - 1 := by
  unfold wt
  rw [JoinMiddle.doubles_offset, count_true_replicate_false,
    List.length_replicate]
  simp
  ring

theorem wt_append_replicate_false (u : List Bool) (g : ℕ) :
    wt (u ++ List.replicate g false) =
      (2 : ℚ) ^ g * wt u + ((2 : ℚ) ^ g - 1) := by
  induction g generalizing u with
  | zero => simp
  | succ g ih =>
    have eq : u ++ List.replicate (g + 1) false =
        (u ++ List.replicate g false) ++ [false] := by
      rw [List.replicate_succ', List.append_assoc]
    rw [eq, wt_snoc_false, ih, pow_succ]
    ring

theorem wt_prefix_segment (u : List Bool) (g : ℕ) :
    wt (u ++ List.replicate g false ++ [true]) =
      (2 / 3 : ℚ) * ((2 : ℚ) ^ g * wt u + ((2 : ℚ) ^ g - 1)) := by
  have eq : u ++ List.replicate g false ++ [true] =
      (u ++ List.replicate g false) ++ [true] := by
    simp only [List.append_assoc]
  rw [eq, wt_snoc_true, wt_append_replicate_false]

theorem exists_int_three_pow_wt (w : List Bool) :
    ∃ m : ℤ, (m : ℚ) = (3 : ℚ) ^ (w.count true) * wt w := by
  have h3 : (3 : ℚ) ^ (w.count true) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨offset w - (3 : ℤ) ^ (w.count true) + (2 : ℤ) ^ (w.length), ?_⟩
  unfold wt
  push_cast
  field_simp [h3] <;> ring

theorem wt_diff_eq_d {U V : List Bool} {p B : ℕ} {d : ℤ}
    (hlenU : U.length = p + B) (hlenV : V.length = p + B)
    (hcntU : U.count true = p) (hcntV : V.count true = p)
    (hoff : offset U - offset V = (3 : ℤ) ^ p * d) :
    wt U - wt V = (d : ℚ) := by
  have hoffQ : (offset U : ℚ) - (offset V : ℚ) = (3 : ℚ) ^ p * (d : ℚ) := by
    exact_mod_cast hoff
  calc wt U - wt V = ((offset U : ℚ) - (offset V : ℚ)) / (3 : ℚ) ^ p := by
        unfold wt
        rw [hlenU, hlenV, hcntU, hcntV]
        ring
    _ = (d : ℚ) := by
        rw [hoffQ]
        field_simp [pow_ne_zero p (show (3 : ℚ) ≠ 0 by norm_num)] <;> ring

/-- Synchronized state after processing prefixes: `2^a Φ(prefixU) - 2^b Φ(prefixV)`,
where `a`, `b` are the numbers of doubles remaining in the suffixes. -/
def dState (PU PV : List Bool) (a b : ℕ) : ℚ :=
  (2 : ℚ) ^ a * wt PU - (2 : ℚ) ^ b * wt PV

theorem wt_diff_eq (PU PV SU SV : List Bool)
    (hSU : SU.count true = SV.count true) :
    wt (PU ++ SU) - wt (PV ++ SV) =
      (2 / 3 : ℚ) ^ (SU.count true) *
          dState PU PV (SU.count false) (SV.count false) +
        (wt SU - wt SV) := by
  have hlenU : SU.length = SU.count true + SU.count false :=
    (count_add_len SU).symm
  have hlenV : SV.length = SU.count true + SV.count false := by
    have h2 := count_add_len SV
    omega
  rw [wt_append, wt_append, hlenU, hlenV]
  unfold dState
  simp only [pow_add, div_pow]
  rw [← hSU]
  ring

theorem dState_step (PU PV : List Bool) (g h a' b' a b : ℕ)
    (ha : a = g + a') (hb : b = h + b') :
    dState (PU ++ List.replicate g false ++ [true])
        (PV ++ List.replicate h false ++ [true]) a' b' =
      (2 / 3 : ℚ) * (dState PU PV a b +
        (((2 : ℚ) ^ a - (2 : ℚ) ^ a' - (2 : ℚ) ^ b + (2 : ℚ) ^ b'))) := by
  have e1 : (2 : ℚ) ^ a = (2 : ℚ) ^ g * (2 : ℚ) ^ a' := by
    rw [ha, pow_add]
  have e2 : (2 : ℚ) ^ b = (2 : ℚ) ^ h * (2 : ℚ) ^ b' := by
    rw [hb, pow_add]
  unfold dState
  rw [wt_prefix_segment, wt_prefix_segment, e1, e2]
  ring

/-- Word built from gaps before each inverse odd, plus a trailing gap of doubles. -/
def segsToWord : List ℕ → ℕ → List Bool
  | [], t => List.replicate t false
  | g :: gs, t => List.replicate g false ++ [true] ++ segsToWord gs t

theorem count_true_segsToWord (gs : List ℕ) (t : ℕ) :
    (segsToWord gs t).count true = gs.length := by
  induction gs generalizing t with
  | nil => simp [segsToWord, count_true_replicate_false]
  | cons g gs ih =>
    show (List.replicate g false ++ [true] ++ segsToWord gs t).count true =
      (g :: gs).length
    have h1 : ([true] : List Bool).count true = 1 := rfl
    rw [List.count_append, List.count_append, count_true_replicate_false, ih, h1]
    simp only [List.length_cons]
    omega

theorem count_false_segsToWord (gs : List ℕ) (t : ℕ) :
    (segsToWord gs t).count false = gs.sum + t := by
  induction gs generalizing t with
  | nil => simp [segsToWord, count_false_replicate_false]
  | cons g gs ih =>
    show (List.replicate g false ++ [true] ++ segsToWord gs t).count false =
      (g :: gs).sum + t
    rw [List.count_append, List.count_append, count_false_replicate_false, ih,
      List.sum_cons]
    have h1 : ([true] : List Bool).count false = 0 := rfl
    rw [h1]
    omega

theorem length_segsToWord (gs : List ℕ) (t : ℕ) :
    (segsToWord gs t).length = gs.sum + t + gs.length := by
  induction gs generalizing t with
  | nil => simp [segsToWord]
  | cons g gs ih =>
    show (List.replicate g false ++ [true] ++ segsToWord gs t).length =
      (g :: gs).sum + t + (g :: gs).length
    simp only [List.length_append, List.length_replicate, ih, List.sum_cons,
      List.length_cons, List.length_singleton, List.length_nil]
    omega

theorem exists_segsToWord (w : List Bool) :
    ∃ gs t, w = segsToWord gs t ∧ w.count true = gs.length ∧
      w.count false = gs.sum + t := by
  induction w with
  | nil =>
    exact ⟨[], 0, rfl, rfl, by simp [segsToWord]⟩
  | cons b w ih =>
    obtain ⟨gs, t, rfl, -, -⟩ := ih
    cases gs with
    | nil =>
      cases b with
      | false =>
        refine ⟨[], t + 1, ?_, ?_, ?_⟩
        · show false :: segsToWord [] t = segsToWord [] (t + 1)
          simp [segsToWord, List.replicate_succ]
        · simp [count_true_segsToWord]
        · simp [count_false_segsToWord]
      | true =>
        refine ⟨[0], t, ?_, ?_, ?_⟩
        · show true :: segsToWord [] t = segsToWord [0] t
          simp [segsToWord]
        · simp [count_true_segsToWord]
        · simp [count_false_segsToWord]
    | cons g gs =>
      cases b with
      | false =>
        refine ⟨(g + 1) :: gs, t, ?_, ?_, ?_⟩
        · show false :: segsToWord (g :: gs) t = segsToWord ((g + 1) :: gs) t
          show false :: (List.replicate g false ++ [true] ++ segsToWord gs t) =
            List.replicate (g + 1) false ++ [true] ++ segsToWord gs t
          simp only [List.replicate_succ, List.cons_append, List.append_assoc]
        · simp [count_true_segsToWord]
        · have h1 : (false :: segsToWord (g :: gs) t).count false =
              (segsToWord (g :: gs) t).count false + 1 := by simp
          rw [h1, count_false_segsToWord]
          simp only [List.sum_cons]
          omega
      | true =>
        refine ⟨0 :: g :: gs, t, ?_, ?_, ?_⟩
        · show true :: segsToWord (g :: gs) t = segsToWord (0 :: g :: gs) t
          show true :: (List.replicate g false ++ [true] ++ segsToWord gs t) =
            List.replicate 0 false ++ [true] ++
              (List.replicate g false ++ [true] ++ segsToWord gs t)
          simp
        · simp [count_true_segsToWord]
        · simp [count_false_segsToWord]

theorem exists_first_segment {w : List Bool} {r : ℕ}
    (hw : w.count true = r + 1) :
    ∃ g w', w = List.replicate g false ++ [true] ++ w' ∧
      w'.count true = r ∧ w.count false = g + w'.count false := by
  obtain ⟨gs, t, rfl, hct, hcf⟩ := exists_segsToWord w
  cases gs with
  | nil =>
    have h0 : (segsToWord [] t).count true = 0 := count_true_segsToWord [] t
    omega
  | cons g gs =>
    refine ⟨g, segsToWord gs t, rfl, ?_, ?_⟩
    · rw [count_true_segsToWord]
      simp only [List.length_cons] at hct
      omega
    · rw [hcf, count_false_segsToWord]
      simp only [List.sum_cons]
      omega

theorem eq_replicate_false {w : List Bool} (h : w.count true = 0) :
    w = List.replicate w.length false := by
  have hmem : true ∉ w := List.count_eq_zero.mp h
  rw [List.eq_replicate_iff]
  refine ⟨rfl, ?_⟩
  intro b hb
  cases b with
  | false => rfl
  | true => exact absurd hb hmem

theorem eq_replicate_false_of_count {w : List Bool} {a : ℕ}
    (hct : w.count true = 0) (hcf : w.count false = a) :
    w = List.replicate a false := by
  have h := eq_replicate_false hct
  have hlen : w.length = a := by
    have h2 := count_add_len w
    omega
  rw [hlen] at h
  exact h

/-- A witness at terminal-odd count `l` and doubles `b`: two words of a common
shape `(p, b)`, `p ≥ 1`, whose normalized offset difference `d` is a nonzero
multiple of `3^l`. -/
def HasWitness (l b : ℕ) : Prop :=
  ∃ U V : List Bool, ∃ p : ℕ, ∃ d : ℤ,
    1 ≤ p ∧ U.length = p + b ∧ V.length = p + b ∧
      U.count true = p ∧ V.count true = p ∧ d ≠ 0 ∧
      (3 : ℤ) ^ l ∣ d ∧ offset U - offset V = (3 : ℤ) ^ p * d

def cTable (l : ℕ) : ℕ :=
  match ([2, 4, 5, 6, 8, 9, 11, 12] : List ℕ).drop l with
  | [] => 0
  | c :: _ => c

def u0Table (l : ℕ) : ℕ :=
  match ([2, 3, 2, 1, 2, 1, 1, 0] : List ℕ).drop l with
  | [] => 0
  | c :: _ => c

theorem cTable_pos {l : ℕ} (hl : l ≤ 7) : 1 ≤ cTable l := by
  interval_cases l <;> decide

def getGroup (C : List (List ℕ)) (i : ℕ) : List ℕ :=
  match C.drop i with
  | [] => []
  | g :: _ => g

/-- Membership in a grouped certificate: `C` is a list of 256 groups indexed
by `a * 16 + b`; the group contains codes `d + 2048` (as naturals). -/
def memCert (C : List (List ℕ)) (a b : ℕ) (d : ℤ) : Prop :=
  (d + 2048).toNat ∈ getGroup C (a * 16 + b)

theorem pow_three_lt_of_hasWitness {l B : ℕ} (h : HasWitness l B) :
    (3 : ℕ) ^ l < (2 : ℕ) ^ B := by
  obtain ⟨U, V, p, d, -, hlenU, hlenV, hcntU, hcntV, hd0, hdvd, hoff⟩ := h
  have hcfU : U.count false = B := count_false_eq hlenU hcntU
  have hcfV : V.count false = B := count_false_eq hlenV hcntV
  have hdiff : wt U - wt V = (d : ℚ) :=
    wt_diff_eq_d hlenU hlenV hcntU hcntV hoff
  obtain ⟨hU0, hU1⟩ := wt_bounds U
  obtain ⟨hV0, hV1⟩ := wt_bounds V
  rw [hcfU] at hU1
  rw [hcfV] at hV1
  have hltQ : (-(2 : ℚ) ^ B) < (d : ℚ) ∧ (d : ℚ) < (2 : ℚ) ^ B := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
    constructor <;> linarith only [hdiff, hU0, hU1, hV0, hV1, hpos]
  have hltZ1 : (-(2 : ℤ) ^ B) < d := by exact_mod_cast hltQ.1
  have hltZ2 : d < (2 : ℤ) ^ B := by exact_mod_cast hltQ.2
  have habs : d.natAbs < (2 : ℕ) ^ B := by
    have h2 : ((2 : ℤ) ^ B).natAbs = (2 : ℕ) ^ B := by simp
    omega
  have hdvdN : (3 : ℕ) ^ l ∣ d.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h
  have hle : (3 : ℕ) ^ l ≤ d.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) hdvdN
  omega

theorem no_witness_of_size {l B : ℕ} (h : (2 : ℕ) ^ B ≤ (3 : ℕ) ^ l) :
    ¬ HasWitness l B := by
  intro hw
  have hlt := pow_three_lt_of_hasWitness hw
  omega

theorem hasWitness_mono {l B B' : ℕ} (h : HasWitness l B) (hle : B ≤ B') :
    HasWitness l B' := by
  obtain ⟨U, V, p, d, hp, hlenU, hlenV, hcntU, hcntV, hd0, hdvd, hoff⟩ := h
  refine ⟨List.replicate (B' - B) false ++ U,
    List.replicate (B' - B) false ++ V, p, d, hp, ?_, ?_, ?_, ?_, hd0, hdvd, ?_⟩
  · rw [List.length_append, List.length_replicate, hlenU]
    omega
  · rw [List.length_append, List.length_replicate, hlenV]
    omega
  · simp [List.count_append, count_true_replicate_false, hcntU]
  · simp [List.count_append, count_true_replicate_false, hcntV]
  · simp only [offset_append, JoinMiddle.doubles_offset, count_true_replicate_false]
    linarith only [hoff]

theorem three_pow_wt_value (w : List Bool) :
    ∃ m : ℤ, (m : ℚ) = (3 : ℚ) ^ (w.count true) * wt w ∧
      m = offset w - (3 : ℤ) ^ (w.count true) + (2 : ℤ) ^ w.length := by
  have h3 : (3 : ℚ) ^ (w.count true) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨offset w - (3 : ℤ) ^ (w.count true) + (2 : ℤ) ^ w.length, ?_, rfl⟩
  unfold wt
  push_cast
  field_simp [h3] <;> ring

theorem odd_offset_snoc_true (w : List Bool) : Odd (offset (w ++ [true])) := by
  have h1 : offset [true] = (1 : ℤ) := by simp [offset]
  rw [offset_append, h1, List.length_singleton, pow_one]
  simp only [mul_one]
  exact Even.add_odd ⟨offset w, by ring⟩ (Odd.pow (by norm_num))

theorem even_of_odd_pow_mul {t : ℕ} {m s : ℤ} (hs : s = (3 : ℤ) ^ t * m)
    (hev : Even s) : Even m := by
  rw [hs] at hev
  obtain ⟨j, hj⟩ := (Odd.pow (by norm_num) : Odd ((3 : ℤ) ^ t))
  obtain ⟨k, hk⟩ := hev
  rw [hj] at hk
  exact ⟨k - j * m, by linarith only [hk]⟩

theorem three_pow_dState_even {t a b : ℕ} {PU PV : List Bool}
    (hPU : PU.count true = t) (hPV : PV.count true = t)
    (hlU : ∃ w', PU = w' ++ [true]) (hlV : ∃ w', PV = w' ++ [true]) :
    ∃ s : ℤ, (s : ℚ) = (3 : ℚ) ^ t * dState PU PV a b ∧ Even s := by
  obtain ⟨mU, hmU, hmUval⟩ := three_pow_wt_value PU
  obtain ⟨mV, hmV, hmVval⟩ := three_pow_wt_value PV
  obtain ⟨wU, rfl⟩ := hlU
  obtain ⟨wV, rfl⟩ := hlV
  rw [hPU] at hmU
  rw [hPV] at hmV
  have hmUeven : Even mU := by
    have hodd1 : Odd (offset (wU ++ [true])) := odd_offset_snoc_true wU
    have hodd2 : Odd ((3 : ℤ) ^ ((wU ++ [true]).count true)) :=
      Odd.pow (by norm_num)
    have hev3 : Even ((2 : ℤ) ^ ((wU ++ [true]).length)) := by
      have hlen : (wU ++ [true]).length = wU.length + 1 := by simp
      refine ⟨(2 : ℤ) ^ wU.length, ?_⟩
      rw [hlen, pow_succ]
      ring
    rw [hmUval]
    obtain ⟨i, hi⟩ := hodd1
    obtain ⟨j, hj⟩ := hodd2
    obtain ⟨k2, hk2⟩ := hev3
    exact ⟨i - j + k2, by linarith only [hi, hj, hk2]⟩
  have hmVeven : Even mV := by
    have hodd1 : Odd (offset (wV ++ [true])) := odd_offset_snoc_true wV
    have hodd2 : Odd ((3 : ℤ) ^ ((wV ++ [true]).count true)) :=
      Odd.pow (by norm_num)
    have hev3 : Even ((2 : ℤ) ^ ((wV ++ [true]).length)) := by
      have hlen : (wV ++ [true]).length = wV.length + 1 := by simp
      refine ⟨(2 : ℤ) ^ wV.length, ?_⟩
      rw [hlen, pow_succ]
      ring
    rw [hmVval]
    obtain ⟨i, hi⟩ := hodd1
    obtain ⟨j, hj⟩ := hodd2
    obtain ⟨k2, hk2⟩ := hev3
    exact ⟨i - j + k2, by linarith only [hi, hj, hk2]⟩
  obtain ⟨rU, hrU⟩ := hmUeven
  obtain ⟨rV, hrV⟩ := hmVeven
  refine ⟨(2 : ℤ) ^ a * mU - (2 : ℤ) ^ b * mV, ?_, ?_⟩
  · push_cast
    unfold dState
    linear_combination (2 : ℚ) ^ a * hmU - (2 : ℚ) ^ b * hmV
  · exact ⟨(2 : ℤ) ^ a * rU - (2 : ℤ) ^ b * rV, by rw [hrU, hrV]; ring⟩

theorem dState_even_of_int {t a b : ℕ} {PU PV : List Bool} {m : ℤ}
    (hPU : PU.count true = t) (hPV : PV.count true = t)
    (hlU : ∃ w', PU = w' ++ [true]) (hlV : ∃ w', PV = w' ++ [true])
    (hm : dState PU PV a b = (m : ℚ)) (ht : 1 ≤ t) : Even m := by
  obtain ⟨s, hs, hev⟩ := three_pow_dState_even hPU hPV hlU hlV
  rw [hm] at hs
  have hsZ : s = (3 : ℤ) ^ t * m := by exact_mod_cast hs
  exact even_of_odd_pow_mul hsZ hev

theorem wt_diff_peel {s g h a' b' a b : ℕ} {SU SV SU' SV' : List Bool}
    (hSU : SU.count true = s + 1) (hSV : SV.count true = s + 1)
    (hSU' : SU'.count true = s) (hSV' : SV'.count true = s)
    (hcfSU : SU.count false = a) (hcfSU' : SU'.count false = a')
    (hcfSV : SV.count false = b) (hcfSV' : SV'.count false = b')
    (hsegU : SU = List.replicate g false ++ [true] ++ SU')
    (hsegV : SV = List.replicate h false ++ [true] ++ SV')
    (ha : a = g + a') (hb : b = h + b') :
    wt SU - wt SV = (wt SU' - wt SV') +
      (2 / 3 : ℚ) ^ (s + 1) * ((2 : ℚ) ^ a - (2 : ℚ) ^ a' - (2 : ℚ) ^ b + (2 : ℚ) ^ b') := by
  have hsegwtU : wt (List.replicate g false ++ [true]) =
      (2 / 3 : ℚ) * ((2 : ℚ) ^ g - 1) := by
    have h1 := wt_prefix_segment ([] : List Bool) g
    simpa [wt_nil] using h1
  have hsegwtV : wt (List.replicate h false ++ [true]) =
      (2 / 3 : ℚ) * ((2 : ℚ) ^ h - 1) := by
    have h1 := wt_prefix_segment ([] : List Bool) h
    simpa [wt_nil] using h1
  have hlenU' : SU'.length = s + a' := by
    rw [← count_add_len SU', hSU', hcfSU']
  have hlenV' : SV'.length = s + b' := by
    rw [← count_add_len SV', hSV', hcfSV']
  have hwU : wt SU = (2 : ℚ) ^ (s + a') / (3 : ℚ) ^ s *
      wt (List.replicate g false ++ [true]) + wt SU' := by
    have eU : SU = (List.replicate g false ++ [true]) ++ SU' := by
      simp only [hsegU, List.append_assoc]
    rw [eU, wt_append, hlenU', hSU']
  have hwV : wt SV = (2 : ℚ) ^ (s + b') / (3 : ℚ) ^ s *
      wt (List.replicate h false ++ [true]) + wt SV' := by
    have eV : SV = (List.replicate h false ++ [true]) ++ SV' := by
      simp only [hsegV, List.append_assoc]
    rw [eV, wt_append, hlenV', hSV']
  have h2a : (2 : ℚ) ^ a = (2 : ℚ) ^ g * (2 : ℚ) ^ a' := by rw [ha, pow_add]
  have h2b : (2 : ℚ) ^ b = (2 : ℚ) ^ h * (2 : ℚ) ^ b' := by rw [hb, pow_add]
  rw [hwU, hwV, hsegwtU, hsegwtV, h2a, h2b, pow_add (2 : ℚ) s a',
    pow_add (2 : ℚ) s b', pow_succ (2 / 3 : ℚ) s, div_pow]
  have h3s : (3 : ℚ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h3s, show (3 : ℚ) ≠ 0 by norm_num] <;> ring

theorem final_step {s g h a' b' a b : ℕ} {PU PV SU SV SU' SV' : List Bool}
    (hSU : SU.count true = s + 1) (hSV : SV.count true = s + 1)
    (hSU' : SU'.count true = s) (hSV' : SV'.count true = s)
    (hcfSU : SU.count false = a) (hcfSU' : SU'.count false = a')
    (hcfSV : SV.count false = b) (hcfSV' : SV'.count false = b')
    (hsegU : SU = List.replicate g false ++ [true] ++ SU')
    (hsegV : SV = List.replicate h false ++ [true] ++ SV')
    (ha : a = g + a') (hb : b = h + b') :
    (2 / 3 : ℚ) ^ (s + 1) * dState PU PV a b + (wt SU - wt SV) =
      (2 / 3 : ℚ) ^ s * dState (PU ++ List.replicate g false ++ [true])
          (PV ++ List.replicate h false ++ [true]) a' b' +
        (wt SU' - wt SV') := by
  rw [dState_step PU PV g h a' b' a b ha hb,
    wt_diff_peel hSU hSV hSU' hSV' hcfSU hcfSU' hcfSV hcfSV' hsegU hsegV ha hb,
    pow_succ (2 / 3 : ℚ) s]
  ring

theorem dState_int_of_final {n : ℤ} {r : ℕ} :
    ∀ {t : ℕ} {PU PV SU SV : List Bool} {a b : ℕ},
      PU.count true = t → PV.count true = t → SU.count true = r → SV.count true = r →
      SU.count false = a → SV.count false = b →
      (1 ≤ t → ∃ w', PU = w' ++ [true]) → (1 ≤ t → ∃ w', PV = w' ++ [true]) →
      (2 / 3 : ℚ) ^ r * dState PU PV a b + (wt SU - wt SV) = (n : ℚ) →
      ∃ m : ℤ, dState PU PV a b = (m : ℚ) ∧ (1 ≤ t → Even m) := by
  induction r with
  | zero =>
    intro t PU PV SU SV a b hPU hPV hSU hSV hcfSU hcfSV hlU hlV hfin
    have hSUw : SU = List.replicate a false :=
      eq_replicate_false_of_count hSU hcfSU
    have hSVw : SV = List.replicate b false :=
      eq_replicate_false_of_count hSV hcfSV
    rw [hSUw, hSVw, wt_replicate_false, wt_replicate_false] at hfin
    refine ⟨n - (2 : ℤ) ^ a + (2 : ℤ) ^ b, ?_, ?_⟩
    · simp only [pow_zero, one_mul] at hfin
      push_cast
      linarith only [hfin]
    · intro ht
      simp only [pow_zero, one_mul] at hfin
      have hm : dState PU PV a b = ((n - (2 : ℤ) ^ a + (2 : ℤ) ^ b : ℤ) : ℚ) := by
        push_cast
        linarith only [hfin]
      exact dState_even_of_int hPU hPV (hlU ht) (hlV ht) hm ht
  | succ s ih =>
    intro t PU PV SU SV a b hPU hPV hSU hSV hcfSU hcfSV hlU hlV hfin
    obtain ⟨g, SU', hsegU, hcntU', hcfU2⟩ := exists_first_segment hSU
    obtain ⟨h, SV', hsegV, hcntV', hcfV2⟩ := exists_first_segment hSV
    have ha : a = g + SU'.count false := by omega
    have hb : b = h + SV'.count false := by omega
    have hfin' : (2 / 3 : ℚ) ^ s *
        dState (PU ++ List.replicate g false ++ [true])
          (PV ++ List.replicate h false ++ [true]) (SU'.count false) (SV'.count false) +
        (wt SU' - wt SV') = (n : ℚ) := by
      rw [← final_step hSU hSV hcntU' hcntV' hcfSU rfl hcfSV rfl hsegU hsegV ha hb]
      exact hfin
    have hPU1 : (PU ++ List.replicate g false ++ [true]).count true =
        PU.count true + 1 := by
      have h1 : ([true] : List Bool).count true = 1 := rfl
      rw [List.count_append, List.count_append, count_true_replicate_false, h1]
    have hPV1 : (PV ++ List.replicate h false ++ [true]).count true =
        PV.count true + 1 := by
      have h1 : ([true] : List Bool).count true = 1 := rfl
      rw [List.count_append, List.count_append, count_true_replicate_false, h1]
    have hPV1' : (PV ++ List.replicate h false ++ [true]).count true =
        PU.count true + 1 := by omega
    have hlU1 : ∃ w', PU ++ List.replicate g false ++ [true] = w' ++ [true] :=
      ⟨PU ++ List.replicate g false,
        by simp only [List.append_assoc]⟩
    have hlV1 : ∃ w', PV ++ List.replicate h false ++ [true] = w' ++ [true] :=
      ⟨PV ++ List.replicate h false,
        by simp only [List.append_assoc]⟩
    obtain ⟨m', hm', hev'⟩ := ih (t := PU.count true + 1)
      (PU := PU ++ List.replicate g false ++ [true])
      (PV := PV ++ List.replicate h false ++ [true]) (SU := SU') (SV := SV')
      (a := SU'.count false) (b := SV'.count false)
      hPU1 hPV1' hcntU' hcntV' rfl rfl
      (fun _ => hlU1) (fun _ => hlV1) hfin'
    obtain ⟨kk, hkk⟩ := hev' (by omega)
    have hstep := dState_step PU PV g h (SU'.count false) (SV'.count false) a b ha hb
    rw [hm'] at hstep
    have hkkQ : (m' : ℚ) = (kk : ℚ) + (kk : ℚ) := by exact_mod_cast hkk
    rw [hkkQ] at hstep
    refine ⟨3 * kk - ((2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
      (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false), ?_, ?_⟩
    · push_cast
      linarith only [hstep]
    · intro ht
      have hm : dState PU PV a b =
          ((3 * kk - ((2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
            (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false) : ℤ) : ℚ) := by
        push_cast
        linarith only [hstep]
      exact dState_even_of_int hPU hPV (hlU ht) (hlV ht) hm ht

theorem closed_of_halves {P : ℕ → Prop}
    (h1 : ∀ a ∈ List.range 8, P a)
    (h2 : ∀ a ∈ List.range 16, 8 ≤ a → P a) :
    ∀ a ∈ List.range 16, P a := by
  intro a ha
  have ha16 : a < 16 := List.mem_range.mp ha
  by_cases h8 : a < 8
  · exact h1 a (List.mem_range.mpr h8)
  · exact h2 a ha (by omega)

theorem cert_key {C : List (List ℕ)} {B l p : ℕ} {U V : List Bool} {d0 : ℤ}
    (hB : B < 16) (hcfU : U.count false = B) (hcfV : V.count false = B)
    (hd0 : d0 ≠ 0) (hdvd : (3 : ℤ) ^ l ∣ d0)
    (hrange : ∀ a ∈ List.range 16, ∀ b ∈ List.range 16,
      ∀ dc ∈ getGroup C (a * 16 + b), 1 ≤ dc ∧ dc ≤ 4095)
    (hclosed : ∀ a ∈ List.range 16, ∀ b ∈ List.range 16,
      ∀ dc ∈ getGroup C (a * 16 + b),
        ((((dc : ℤ) - 2048) + (2 : ℤ) ^ a - (2 : ℤ) ^ b) = 0 ∨
          ((((dc : ℤ) - 2048) + (2 : ℤ) ^ a - (2 : ℤ) ^ b) % (3 : ℤ) ^ l ≠ 0)) ∧
        ∀ i ∈ List.range (a + 1), ∀ j ∈ List.range (b + 1),
          ((((dc : ℤ) - 2048) + (2 : ℤ) ^ a - (2 : ℤ) ^ i - (2 : ℤ) ^ b +
              (2 : ℤ) ^ j) % 3 = 0 →
            ((2 * ((((dc : ℤ) - 2048) + (2 : ℤ) ^ a - (2 : ℤ) ^ i - (2 : ℤ) ^ b +
                (2 : ℤ) ^ j) / 3) + 2048).toNat ∈
              getGroup C (i * 16 + j)))) :
    ∀ (r : ℕ) (PU PV SU SV : List Bool) (a b : ℕ) (m : ℤ),
      PU.count true + r = p → PV.count true + r = p →
      SU.count true = r → SV.count true = r →
      SU.count false = a → SV.count false = b →
      PU ++ SU = U → PV ++ SV = V →
      (2 / 3 : ℚ) ^ r * dState PU PV a b + (wt SU - wt SV) = (d0 : ℚ) →
      dState PU PV a b = (m : ℚ) → memCert C a b m → False := by
  intro r
  induction r with
  | zero =>
    intro PU PV SU SV a b m hPU hPV hSU hSV hcfSU hcfSV hpreU hpreV hfin hm hmem
    have hSUw : SU = List.replicate a false :=
      eq_replicate_false_of_count hSU hcfSU
    have hSVw : SV = List.replicate b false :=
      eq_replicate_false_of_count hSV hcfSV
    have hfU : U.count false = PU.count false + a := by
      conv_lhs => rw [← hpreU]
      rw [List.count_append, hcfSU]
    have hfV : V.count false = PV.count false + b := by
      conv_lhs => rw [← hpreV]
      rw [List.count_append, hcfSV]
    have haB : a ≤ B := by omega
    have hbB : b ≤ B := by omega
    rw [hSUw, hSVw, wt_replicate_false, wt_replicate_false] at hfin
    simp only [pow_zero, one_mul] at hfin
    have hstopQ : ((m + (2 : ℤ) ^ a - (2 : ℤ) ^ b : ℤ) : ℚ) = (d0 : ℚ) := by
      rw [hm] at hfin
      push_cast
      linarith only [hfin]
    have hstop : m + (2 : ℤ) ^ a - (2 : ℤ) ^ b = d0 := by exact_mod_cast hstopQ
    have ha16 : a ∈ List.range 16 := List.mem_range.mpr (by omega)
    have hb16 : b ∈ List.range 16 := List.mem_range.mpr (by omega)
    have hmem' : (m + 2048).toNat ∈ getGroup C (a * 16 + b) := hmem
    obtain ⟨hdc1, -⟩ := hrange a ha16 b hb16 (m + 2048).toNat hmem'
    have hnn : (0 : ℤ) ≤ m + 2048 := by
      by_contra hcon
      push_neg at hcon
      have hz : (m + 2048).toNat = 0 := Int.toNat_of_nonpos hcon.le
      omega
    have hdcZ : ((m + 2048).toNat : ℤ) - 2048 = m := by
      rw [Int.toNat_of_nonneg hnn]; omega
    have hcl := (hclosed a ha16 b hb16 (m + 2048).toNat hmem').1
    rw [hdcZ] at hcl
    rcases hcl with h0 | hne
    · rw [hstop] at h0; exact hd0 h0
    · exact hne (by rw [hstop]; exact Int.emod_eq_zero_of_dvd hdvd)
  | succ s ih =>
    intro PU PV SU SV a b m hPU hPV hSU hSV hcfSU hcfSV hpreU hpreV hfin hm hmem
    obtain ⟨g, SU', hsegU, hcntU', hcfU2⟩ := exists_first_segment hSU
    obtain ⟨h, SV', hsegV, hcntV', hcfV2⟩ := exists_first_segment hSV
    have ha : a = g + SU'.count false := by omega
    have hb : b = h + SV'.count false := by omega
    have hfin' : (2 / 3 : ℚ) ^ s *
        dState (PU ++ List.replicate g false ++ [true])
          (PV ++ List.replicate h false ++ [true]) (SU'.count false) (SV'.count false) +
        (wt SU' - wt SV') = (d0 : ℚ) := by
      rw [← final_step hSU hSV hcntU' hcntV' hcfSU rfl hcfSV rfl hsegU hsegV ha hb]
      exact hfin
    have hPU1 : (PU ++ List.replicate g false ++ [true]).count true =
        PU.count true + 1 := by
      have h1 : ([true] : List Bool).count true = 1 := rfl
      rw [List.count_append, List.count_append, count_true_replicate_false, h1]
    have hPV1 : (PV ++ List.replicate h false ++ [true]).count true =
        PV.count true + 1 := by
      have h1 : ([true] : List Bool).count true = 1 := rfl
      rw [List.count_append, List.count_append, count_true_replicate_false, h1]
    have hPV1' : (PV ++ List.replicate h false ++ [true]).count true =
        PU.count true + 1 := by omega
    have hlU1 : ∃ w', PU ++ List.replicate g false ++ [true] = w' ++ [true] :=
      ⟨PU ++ List.replicate g false,
        by simp only [List.append_assoc]⟩
    have hlV1 : ∃ w', PV ++ List.replicate h false ++ [true] = w' ++ [true] :=
      ⟨PV ++ List.replicate h false,
        by simp only [List.append_assoc]⟩
    obtain ⟨m', hm', -⟩ := dState_int_of_final (n := d0) (r := s)
      (t := PU.count true + 1)
      (PU := PU ++ List.replicate g false ++ [true])
      (PV := PV ++ List.replicate h false ++ [true]) (SU := SU') (SV := SV')
      (a := SU'.count false) (b := SV'.count false)
      hPU1 hPV1' hcntU' hcntV' rfl rfl (fun _ => hlU1) (fun _ => hlV1) hfin'
    have hstep := dState_step PU PV g h (SU'.count false) (SV'.count false) a b ha hb
    rw [hm', hm] at hstep
    have h3eq : 2 * (m + ((2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
        (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false)) = 3 * m' := by
      have hcast : ((2 * (m + ((2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
          (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false)) : ℤ) : ℚ) = ((3 * m' : ℤ) : ℚ) := by
        push_cast
        linarith only [hstep]
      exact_mod_cast hcast
    have hdvd3 : (3 : ℤ) ∣ (m + ((2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
        (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false)) :=
      (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).dvd_of_dvd_mul_left
        ⟨m', h3eq⟩
    obtain ⟨kk, hkk⟩ := hdvd3
    have hm'2k : m' = 2 * kk := by omega
    have hfU : U.count false = PU.count false + a := by
      conv_lhs => rw [← hpreU]
      rw [List.count_append, hcfSU]
    have hfV : V.count false = PV.count false + b := by
      conv_lhs => rw [← hpreV]
      rw [List.count_append, hcfSV]
    have ha16 : a ∈ List.range 16 := List.mem_range.mpr (by omega)
    have hb16 : b ∈ List.range 16 := List.mem_range.mpr (by omega)
    have hmem' : (m + 2048).toNat ∈ getGroup C (a * 16 + b) := hmem
    obtain ⟨hdc1, -⟩ := hrange a ha16 b hb16 (m + 2048).toNat hmem'
    have hnn : (0 : ℤ) ≤ m + 2048 := by
      by_contra hcon
      push_neg at hcon
      have hz : (m + 2048).toNat = 0 := Int.toNat_of_nonpos hcon.le
      omega
    have hdcZ : ((m + 2048).toNat : ℤ) - 2048 = m := by
      rw [Int.toNat_of_nonneg hnn]; omega
    have hcl := (hclosed a ha16 b hb16 (m + 2048).toNat hmem').2
      (SU'.count false) (List.mem_range.mpr (by omega))
      (SV'.count false) (List.mem_range.mpr (by omega))
    rw [hdcZ] at hcl
    have he0 : (m + (2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
        (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false) % 3 = 0 := by
      have e1 : m + (2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
          (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false =
          m + ((2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
            (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false) := by ring
      rw [e1, hkk]; omega
    have hmem2 := hcl he0
    have he3 : (m + (2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
        (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false) / 3 = kk := by
      have e1 : m + (2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
          (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false =
          m + ((2 : ℤ) ^ a - (2 : ℤ) ^ SU'.count false -
            (2 : ℤ) ^ b + (2 : ℤ) ^ SV'.count false) := by ring
      rw [e1, hkk]; omega
    rw [he3] at hmem2
    have hmemnew : memCert C (SU'.count false) (SV'.count false) m' := by
      show (m' + 2048).toNat ∈ getGroup C ((SU'.count false) * 16 + (SV'.count false))
      rw [hm'2k]
      exact hmem2
    refine ih (PU ++ List.replicate g false ++ [true])
      (PV ++ List.replicate h false ++ [true]) SU' SV' _ _ m' ?_ ?_ hcntU' hcntV'
      rfl rfl ?_ ?_ hfin' hm' hmemnew
    · rw [hPU1]; omega
    · rw [hPV1]; omega
    · have e1 : (PU ++ List.replicate g false ++ [true]) ++ SU' = PU ++ SU := by
        rw [hsegU]; simp only [List.append_assoc]
      rw [e1]; exact hpreU
    · have e1 : (PV ++ List.replicate h false ++ [true]) ++ SV' = PV ++ SV := by
        rw [hsegV]; simp only [List.append_assoc]
      rw [e1]; exact hpreV

theorem no_witness_of_cert {C : List (List ℕ)} {B l : ℕ} (hB : B < 16)
    (hinit : memCert C B B 0)
    (hrange : ∀ a ∈ List.range 16, ∀ b ∈ List.range 16,
      ∀ dc ∈ getGroup C (a * 16 + b), 1 ≤ dc ∧ dc ≤ 4095)
    (hclosed : ∀ a ∈ List.range 16, ∀ b ∈ List.range 16,
      ∀ dc ∈ getGroup C (a * 16 + b),
        ((((dc : ℤ) - 2048) + (2 : ℤ) ^ a - (2 : ℤ) ^ b) = 0 ∨
          ((((dc : ℤ) - 2048) + (2 : ℤ) ^ a - (2 : ℤ) ^ b) % (3 : ℤ) ^ l ≠ 0)) ∧
        ∀ i ∈ List.range (a + 1), ∀ j ∈ List.range (b + 1),
          ((((dc : ℤ) - 2048) + (2 : ℤ) ^ a - (2 : ℤ) ^ i - (2 : ℤ) ^ b +
              (2 : ℤ) ^ j) % 3 = 0 →
            ((2 * ((((dc : ℤ) - 2048) + (2 : ℤ) ^ a - (2 : ℤ) ^ i - (2 : ℤ) ^ b +
                (2 : ℤ) ^ j) / 3) + 2048).toNat ∈
              getGroup C (i * 16 + j)))) :
    ¬ HasWitness l B := by
  intro hw
  obtain ⟨U, V, p, d0, hp, hlenU, hlenV, hcntU, hcntV, hd0, hdvd, hoff⟩ := hw
  have hcfU : U.count false = B := count_false_eq hlenU hcntU
  have hcfV : V.count false = B := count_false_eq hlenV hcntV
  have hdiff : wt U - wt V = (d0 : ℚ) := wt_diff_eq_d hlenU hlenV hcntU hcntV hoff
  have h0 : dState ([] : List Bool) [] B B = 0 := by simp [dState, wt_nil]
  refine cert_key (p := p) hB hcfU hcfV hd0 hdvd hrange hclosed p [] [] U V B B 0
    ?_ ?_ hcntU hcntV hcfU hcfV rfl rfl ?_ ?_ hinit
  · simp
  · simp
  · rw [h0, hdiff]; simp
  · simpa using h0

def cert1_l0 : List (List ℕ) := [[2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def cert2_l1 : List (List ℕ) := [[2048], [2048], [2050], [], [], [], [], [], [], [], [], [], [], [], [], [], [2048], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2046], [], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def cert3_l1 : List (List ℕ) := [[2048], [2048, 2050], [2050], [], [], [], [], [], [], [], [], [], [], [], [], [], [2046, 2048], [2048], [2048], [2052], [], [], [], [], [], [], [], [], [], [], [], [], [2046], [2048], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2044], [], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def cert4_l2 : List (List ℕ) := [[2046, 2048, 2050], [2046, 2048, 2050], [2050], [2050], [2058], [], [], [], [], [], [], [], [], [], [], [], [2046, 2048, 2050], [2048], [2048, 2052], [2052], [], [], [], [], [], [], [], [], [], [], [], [], [2046], [2044, 2048], [2048], [2048], [2056], [], [], [], [], [], [], [], [], [], [], [], [2046], [2044], [2048], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [2038], [], [2040], [], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def cert5_l3 : List (List ℕ) := [[2042, 2044, 2046, 2048, 2050, 2052, 2054], [2042, 2044, 2046, 2048, 2050, 2052, 2054], [2044, 2046, 2050, 2052], [2046, 2050, 2058], [2058], [2062], [], [], [], [], [], [], [], [], [], [], [2042, 2044, 2046, 2048, 2050, 2052, 2054], [2044, 2048, 2052], [2044, 2048, 2052], [2052], [2052], [2068], [], [], [], [], [], [], [], [], [], [], [2044, 2046, 2050, 2052], [2044, 2048, 2052], [2048], [2048, 2056], [2056], [], [], [], [], [], [], [], [], [], [], [], [2038, 2046, 2050], [2044], [2040, 2048], [2048], [2048], [2064], [], [], [], [], [], [], [], [], [], [], [2038], [2044], [2040], [2048], [2048], [], [], [], [], [], [], [], [], [], [], [], [2034], [2028], [], [2032], [], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def cert7_l4 : List (List ℕ) := [[2002, 2004, 2010, 2012, 2014, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2082, 2084, 2086, 2092, 2094], [2002, 2004, 2012, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2074, 2078, 2082, 2094], [2004, 2006, 2012, 2014, 2016, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2066, 2074], [2006, 2008, 2016, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2066, 2074], [2012, 2014, 2020, 2022, 2024, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2052, 2054, 2056, 2058, 2060, 2062, 2066], [2022, 2024, 2032, 2036, 2038, 2040, 2042, 2044, 2046, 2058, 2062, 2076, 2090], [2044, 2046, 2062, 2076, 2090], [2086, 2106], [], [], [], [], [], [], [], [], [2002, 2014, 2018, 2022, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2084, 2092, 2094], [2004, 2012, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2084, 2092], [2004, 2016, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2068, 2076], [2008, 2016, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2068], [2012, 2024, 2032, 2036, 2040, 2044, 2052, 2056, 2060, 2068], [2024, 2032, 2040, 2044, 2068, 2076], [2044, 2068, 2076], [2104, 2132], [], [], [], [], [], [], [], [], [2022, 2030, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2080, 2082, 2084, 2090, 2092], [2020, 2028, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2080, 2092], [2024, 2032, 2040, 2048, 2056, 2064, 2072], [2024, 2032, 2040, 2048, 2056, 2064, 2072], [2032, 2040, 2056, 2064], [2040, 2056, 2088], [2088], [2104], [], [], [], [], [], [], [], [], [2022, 2030, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2080, 2088, 2090], [2028, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2080, 2088], [2024, 2032, 2040, 2048, 2056, 2064, 2072], [2032, 2048, 2064], [2032, 2048, 2064], [2064], [2064], [2128], [], [], [], [], [], [], [], [], [2030, 2034, 2036, 2038, 2040, 2042, 2044, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2072, 2074, 2076, 2082, 2084], [2028, 2036, 2040, 2044, 2052, 2056, 2060, 2064, 2072, 2084], [2032, 2040, 2056, 2064], [2032, 2048, 2064], [2048], [2048, 2080], [2080], [], [], [], [], [], [], [], [], [], [2006, 2020, 2034, 2038, 2050, 2052, 2054, 2056, 2058, 2060, 2064, 2072, 2074], [2020, 2028, 2052, 2056, 2064, 2072], [2008, 2040, 2056], [2032], [2016, 2048], [2048], [2048], [2112], [], [], [], [], [], [], [], [], [2006, 2020, 2034, 2050, 2052], [2020, 2028, 2052], [2008], [2032], [2016], [2048], [2048], [], [], [], [], [], [], [], [], [], [1990, 2010], [1964, 1992], [1992], [1968], [], [1984], [], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def cert8_l5 : List (List ℕ) := [[1930, 1954, 1956, 1960, 1962, 1966, 1972, 1976, 1980, 1982, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2114, 2116, 2120, 2124, 2130, 2134, 2136, 2140, 2142, 2166], [1930, 1956, 1958, 1960, 1962, 1968, 1972, 1976, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2102, 2106, 2108, 2110, 2114, 2122, 2138, 2142], [1932, 1956, 1958, 1962, 1964, 1968, 1974, 1978, 1982, 1984, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2082, 2084, 2088, 2090, 2094, 2098, 2106, 2108, 2110, 2122, 2138], [1934, 1960, 1962, 1964, 1966, 1972, 1976, 1980, 1984, 1986, 1988, 1990, 1992, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2066, 2068, 2074, 2076, 2078, 2090, 2106], [1940, 1964, 1966, 1970, 1972, 1976, 1982, 1986, 1990, 1992, 1996, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2066, 2074, 2076, 2090], [1950, 1976, 1978, 1980, 1982, 1992, 1996, 2000, 2002, 2004, 2006, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2052, 2054, 2056, 2058, 2060, 2062, 2066, 2074, 2076, 2090], [1972, 1996, 1998, 2002, 2004, 2014, 2018, 2024, 2028, 2032, 2034, 2038, 2042, 2044, 2046, 2062, 2076, 2086, 2090, 2106], [2014, 2042, 2044, 2046, 2076, 2086, 2090, 2106], [2100, 2124, 2126, 2162, 2218], [], [], [], [], [], [], [], [1954, 1958, 1974, 1982, 1986, 1988, 1990, 1994, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2120, 2124, 2128, 2134, 2136, 2138, 2140, 2166], [1956, 1960, 1972, 1976, 1980, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2116, 2120, 2124, 2136, 2140], [1956, 1960, 1976, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2100, 2108, 2116, 2140], [1960, 1964, 1976, 1980, 1984, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2084, 2100], [1964, 1968, 1984, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2084, 2100], [1976, 1980, 1992, 1996, 2000, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2056, 2060, 2064, 2068, 2072, 2076, 2084], [1996, 2000, 2016, 2024, 2028, 2032, 2036, 2040, 2044, 2068, 2076, 2104, 2132], [2040, 2044, 2076, 2104, 2132], [2124, 2164], [], [], [], [], [], [], [], [1958, 1974, 1986, 1988, 1990, 1998, 2002, 2006, 2008, 2012, 2014, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2112, 2114, 2118, 2122, 2128, 2132, 2134, 2138, 2140, 2164], [1956, 1980, 1988, 1996, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2120, 2136, 2140], [1960, 1976, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2120, 2136], [1960, 1984, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2088, 2104], [1968, 1984, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2088], [1976, 2000, 2016, 2024, 2032, 2040, 2056, 2064, 2072, 2088], [2000, 2016, 2032, 2040, 2088, 2104], [2040, 2088, 2104], [2160, 2216], [], [], [], [], [], [], [], [1990, 2006, 2018, 2020, 2022, 2028, 2030, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2104, 2106, 2108, 2110, 2112, 2116, 2120, 2124, 2130, 2132, 2134, 2136, 2162], [1996, 2012, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2112, 2116, 2120, 2132, 2136], [1992, 2008, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2112, 2136], [2000, 2016, 2032, 2048, 2064, 2080, 2096], [2000, 2016, 2032, 2048, 2064, 2080, 2096], [2016, 2032, 2064, 2080], [2032, 2064, 2128], [2128], [2160], [], [], [], [], [], [], [], [2006, 2020, 2022, 2030, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2100, 2104, 2106, 2110, 2114, 2120, 2124, 2126, 2130, 2132, 2156], [1996, 2012, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2112, 2128, 2132], [2008, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2112, 2128], [2000, 2016, 2032, 2048, 2064, 2080, 2096], [2016, 2048, 2080], [2016, 2048, 2080], [2080], [2080], [2208], [], [], [], [], [], [], [], [2006, 2020, 2022, 2030, 2034, 2036, 2038, 2040, 2042, 2044, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2090, 2092, 2094, 2096, 2100, 2104, 2114, 2116, 2118, 2120, 2146], [2012, 2020, 2024, 2028, 2032, 2036, 2040, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2096, 2100, 2104, 2116, 2120], [2008, 2024, 2032, 2040, 2056, 2064, 2072, 2080, 2096, 2120], [2016, 2032, 2064, 2080], [2016, 2048, 2080], [2048], [2048, 2112], [2112], [], [], [], [], [], [], [], [], [1990, 2006, 2010, 2020, 2034, 2050, 2052, 2054, 2058, 2062, 2064, 2068, 2072, 2078, 2082, 2092, 2094, 2098, 2100, 2124], [1964, 1992, 2020, 2028, 2052, 2056, 2060, 2064, 2068, 2072, 2080, 2096, 2100], [1992, 2008, 2056, 2064, 2080, 2096], [1968, 2032, 2064], [2016], [1984, 2048], [2048], [2048], [2176], [], [], [], [], [], [], [], [1990, 2006, 2010, 2020, 2050, 2052, 2054, 2082], [1964, 1992, 2020, 2052, 2056], [1992, 2008, 2056], [1968], [2016], [1984], [2048], [2048], [], [], [], [], [], [], [], [], [1878, 1934, 1970, 1972, 1996], [1932, 1972], [1880, 1936], [1936], [1888], [], [1920], [], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def cert10_l6 : List (List ℕ) := [[1460, 1502, 1506, 1542, 1570, 1572, 1576, 1618, 1620, 1626, 1628, 1630, 1642, 1654, 1656, 1658, 1670, 1672, 1674, 1676, 1678, 1680, 1684, 1686, 1692, 1696, 1698, 1700, 1702, 1704, 1706, 1708, 1710, 1716, 1720, 1724, 1726, 1730, 1732, 1734, 1740, 1742, 1744, 1746, 1748, 1754, 1756, 1758, 1760, 1762, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1782, 1784, 1786, 1788, 1790, 1794, 1796, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2170, 2172, 2174, 2176, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2198, 2200, 2202, 2204, 2206, 2208, 2210, 2212, 2214, 2216, 2218, 2220, 2222, 2224, 2226, 2228, 2230, 2232, 2234, 2236, 2238, 2240, 2242, 2244, 2246, 2248, 2250, 2252, 2254, 2256, 2258, 2260, 2262, 2264, 2266, 2268, 2270, 2272, 2274, 2276, 2278, 2280, 2282, 2284, 2286, 2288, 2290, 2292, 2294, 2296, 2298, 2300, 2302, 2306, 2308, 2310, 2312, 2314, 2318, 2320, 2322, 2324, 2326, 2328, 2330, 2334, 2336, 2338, 2340, 2342, 2348, 2350, 2352, 2354, 2356, 2362, 2364, 2366, 2370, 2372, 2376, 2380, 2386, 2388, 2390, 2392, 2394, 2396, 2398, 2400, 2404, 2410, 2412, 2416, 2418, 2420, 2422, 2424, 2426, 2438, 2440, 2442, 2454, 2466, 2468, 2470, 2476, 2478, 2520, 2524, 2526, 2554, 2590, 2594, 2636], [1458, 1460, 1504, 1506, 1572, 1574, 1576, 1600, 1618, 1620, 1628, 1648, 1650, 1656, 1668, 1672, 1674, 1678, 1680, 1682, 1684, 1686, 1690, 1692, 1694, 1696, 1698, 1700, 1702, 1704, 1706, 1708, 1712, 1714, 1716, 1720, 1724, 1726, 1728, 1730, 1732, 1734, 1740, 1742, 1744, 1746, 1748, 1754, 1756, 1758, 1760, 1762, 1764, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1792, 1794, 1796, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2170, 2172, 2174, 2176, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2198, 2200, 2202, 2204, 2206, 2208, 2210, 2212, 2214, 2216, 2218, 2220, 2222, 2224, 2226, 2228, 2230, 2234, 2236, 2238, 2240, 2242, 2244, 2246, 2250, 2252, 2254, 2258, 2260, 2262, 2266, 2268, 2270, 2274, 2278, 2280, 2282, 2286, 2290, 2294, 2296, 2298, 2300, 2302, 2306, 2310, 2314, 2318, 2322, 2330, 2334, 2338, 2342, 2350, 2354, 2362, 2364, 2366, 2370, 2378, 2386, 2394, 2398, 2406, 2410, 2412, 2418, 2422, 2426, 2442, 2466, 2478, 2522, 2526, 2554, 2590, 2594], [1462, 1504, 1508, 1544, 1572, 1574, 1578, 1620, 1622, 1628, 1630, 1632, 1644, 1656, 1660, 1672, 1674, 1676, 1678, 1680, 1682, 1686, 1688, 1694, 1698, 1700, 1702, 1704, 1706, 1708, 1710, 1712, 1718, 1722, 1726, 1728, 1732, 1734, 1736, 1742, 1744, 1746, 1748, 1750, 1756, 1758, 1760, 1762, 1764, 1768, 1772, 1774, 1776, 1778, 1780, 1784, 1786, 1788, 1790, 1792, 1796, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2170, 2172, 2174, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2194, 2196, 2198, 2202, 2204, 2206, 2210, 2212, 2214, 2216, 2218, 2222, 2226, 2230, 2234, 2242, 2244, 2250, 2252, 2254, 2258, 2260, 2266, 2268, 2274, 2282, 2284, 2286, 2290, 2294, 2298, 2300, 2314, 2322, 2338, 2354, 2364, 2366, 2378, 2394, 2402, 2418, 2426, 2522], [1462, 1464, 1508, 1510, 1576, 1578, 1580, 1604, 1622, 1624, 1632, 1652, 1654, 1672, 1676, 1678, 1682, 1684, 1686, 1688, 1690, 1694, 1696, 1698, 1700, 1702, 1704, 1706, 1708, 1710, 1712, 1716, 1718, 1720, 1724, 1728, 1730, 1732, 1734, 1736, 1744, 1746, 1748, 1750, 1752, 1758, 1760, 1762, 1764, 1766, 1768, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1792, 1794, 1796, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2130, 2132, 2136, 2138, 2140, 2142, 2146, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2166, 2170, 2172, 2174, 2178, 2186, 2188, 2190, 2194, 2202, 2204, 2206, 2210, 2214, 2216, 2218, 2226, 2234, 2242, 2250, 2254, 2266, 2282, 2284, 2286, 2290, 2298, 2300, 2314, 2346, 2410, 2426], [1470, 1512, 1516, 1552, 1580, 1582, 1586, 1628, 1630, 1636, 1638, 1640, 1652, 1664, 1668, 1680, 1682, 1684, 1686, 1688, 1690, 1694, 1702, 1706, 1708, 1710, 1712, 1714, 1716, 1718, 1726, 1730, 1734, 1736, 1740, 1744, 1750, 1752, 1754, 1756, 1758, 1764, 1766, 1768, 1770, 1772, 1776, 1780, 1782, 1784, 1786, 1788, 1792, 1794, 1796, 1798, 1800, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2114, 2118, 2120, 2122, 2124, 2126, 2130, 2132, 2138, 2140, 2142, 2146, 2152, 2154, 2156, 2158, 2162, 2170, 2172, 2186, 2190, 2194, 2204, 2210, 2214, 2218, 2234, 2250, 2282, 2290, 2298, 2346, 2410], [1478, 1480, 1524, 1526, 1592, 1594, 1596, 1620, 1638, 1640, 1648, 1668, 1670, 1688, 1692, 1694, 1698, 1700, 1704, 1706, 1710, 1712, 1714, 1716, 1718, 1720, 1722, 1724, 1726, 1732, 1734, 1736, 1740, 1744, 1746, 1750, 1760, 1762, 1764, 1766, 1768, 1774, 1776, 1778, 1780, 1782, 1784, 1790, 1792, 1794, 1796, 1798, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828, 1830, 1832, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2072, 2074, 2076, 2078, 2082, 2084, 2086, 2090, 2094, 2098, 2100, 2102, 2106, 2110, 2118, 2122, 2124, 2126, 2130, 2140, 2152, 2154, 2162, 2170, 2190, 2204, 2218, 2282], [1502, 1544, 1548, 1584, 1612, 1614, 1618, 1660, 1662, 1668, 1670, 1672, 1684, 1696, 1700, 1712, 1714, 1716, 1718, 1722, 1726, 1734, 1738, 1740, 1742, 1744, 1746, 1748, 1758, 1762, 1776, 1782, 1784, 1786, 1788, 1790, 1796, 1798, 1800, 1802, 1804, 1808, 1812, 1814, 1816, 1818, 1820, 1824, 1826, 1828, 1830, 1832, 1838, 1840, 1842, 1844, 1846, 1848, 1852, 1854, 1856, 1858, 1860, 1862, 1866, 1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2052, 2054, 2056, 2058, 2060, 2062, 2066, 2074, 2076, 2082, 2086, 2090, 2094, 2098, 2100, 2106, 2122, 2124, 2126, 2154, 2162, 2190, 2218], [1542, 1544, 1588, 1590, 1656, 1658, 1660, 1684, 1702, 1704, 1712, 1732, 1734, 1752, 1756, 1758, 1762, 1768, 1770, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1796, 1798, 1814, 1824, 1826, 1828, 1830, 1838, 1842, 1844, 1846, 1848, 1854, 1858, 1860, 1862, 1866, 1868, 1870, 1872, 1874, 1876, 1880, 1882, 1884, 1886, 1892, 1894, 1896, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1918, 1922, 1924, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2052, 2054, 2056, 2060, 2066, 2074, 2076, 2082, 2086, 2090, 2094, 2098, 2100, 2106, 2122, 2124, 2126, 2154, 2162, 2190, 2218], [1630, 1672, 1676, 1712, 1740, 1742, 1746, 1788, 1790, 1798, 1800, 1824, 1842, 1844, 1846, 1850, 1854, 1862, 1866, 1868, 1870, 1872, 1874, 1876, 1912, 1914, 1916, 1924, 1928, 1930, 1932, 1954, 1958, 1960, 1966, 1968, 1970, 1980, 1982, 1986, 1988, 1990, 1994, 1996, 1998, 2004, 2008, 2010, 2012, 2014, 2022, 2024, 2026, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2086, 2100, 2106, 2116, 2118, 2124, 2126, 2150, 2152, 2162, 2202, 2204, 2218, 2282], [1798, 1800, 1844, 1846, 1912, 1914, 1916, 1958, 1960, 1988, 1990, 2008, 2012, 2024, 2026, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2100, 2116, 2118, 2124, 2126, 2150, 2152, 2162, 2202, 2204, 2218, 2282], [2142, 2184, 2188, 2252, 2254, 2258, 2354, 2362, 2506, 2730], [], [], [], [], [], [1502, 1506, 1542, 1570, 1574, 1618, 1630, 1654, 1670, 1674, 1678, 1684, 1686, 1690, 1698, 1702, 1710, 1718, 1726, 1730, 1732, 1734, 1742, 1746, 1754, 1758, 1762, 1766, 1774, 1778, 1782, 1786, 1790, 1794, 1796, 1798, 1800, 1802, 1806, 1810, 1814, 1816, 1818, 1822, 1826, 1828, 1830, 1834, 1836, 1838, 1842, 1844, 1846, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1866, 1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900, 1902, 1904, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1920, 1922, 1924, 1926, 1928, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2170, 2172, 2174, 2176, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2198, 2200, 2202, 2204, 2206, 2208, 2210, 2212, 2214, 2216, 2218, 2220, 2222, 2224, 2226, 2228, 2230, 2232, 2234, 2236, 2238, 2240, 2242, 2244, 2246, 2248, 2250, 2252, 2254, 2256, 2258, 2260, 2262, 2264, 2266, 2268, 2270, 2272, 2274, 2276, 2278, 2280, 2282, 2284, 2286, 2288, 2290, 2292, 2294, 2296, 2298, 2300, 2302, 2304, 2306, 2308, 2310, 2312, 2314, 2316, 2318, 2320, 2322, 2324, 2326, 2328, 2332, 2334, 2336, 2338, 2340, 2342, 2348, 2350, 2352, 2354, 2356, 2362, 2364, 2366, 2368, 2370, 2372, 2376, 2380, 2382, 2384, 2388, 2390, 2392, 2394, 2396, 2398, 2400, 2402, 2404, 2406, 2410, 2412, 2414, 2416, 2418, 2422, 2424, 2428, 2440, 2446, 2448, 2468, 2476, 2478, 2496, 2520, 2522, 2524, 2590, 2592, 2636, 2638], [1460, 1572, 1576, 1620, 1628, 1656, 1672, 1676, 1680, 1684, 1692, 1696, 1700, 1704, 1708, 1716, 1720, 1724, 1732, 1740, 1744, 1748, 1756, 1760, 1768, 1772, 1776, 1784, 1788, 1796, 1800, 1804, 1808, 1812, 1816, 1820, 1824, 1828, 1832, 1836, 1840, 1844, 1848, 1852, 1856, 1860, 1864, 1868, 1872, 1876, 1880, 1884, 1888, 1892, 1896, 1900, 1904, 1908, 1912, 1916, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2144, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2176, 2180, 2184, 2188, 2192, 2196, 2200, 2204, 2208, 2212, 2216, 2220, 2224, 2228, 2232, 2236, 2240, 2244, 2248, 2252, 2256, 2260, 2264, 2268, 2272, 2276, 2280, 2284, 2288, 2292, 2296, 2300, 2308, 2312, 2320, 2324, 2328, 2336, 2340, 2348, 2352, 2356, 2364, 2372, 2376, 2380, 2388, 2392, 2396, 2400, 2404, 2412, 2416, 2420, 2424, 2440, 2468, 2476, 2520, 2524, 2636], [1504, 1508, 1544, 1572, 1576, 1620, 1632, 1656, 1672, 1676, 1680, 1688, 1692, 1700, 1704, 1712, 1720, 1728, 1732, 1736, 1744, 1748, 1756, 1760, 1764, 1768, 1776, 1780, 1784, 1788, 1792, 1796, 1800, 1804, 1808, 1812, 1816, 1820, 1824, 1828, 1832, 1836, 1840, 1844, 1848, 1852, 1856, 1860, 1864, 1868, 1872, 1876, 1880, 1884, 1888, 1892, 1896, 1900, 1904, 1908, 1912, 1916, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2144, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2176, 2180, 2184, 2188, 2192, 2196, 2200, 2204, 2208, 2212, 2216, 2220, 2224, 2228, 2232, 2236, 2240, 2244, 2252, 2260, 2264, 2268, 2276, 2280, 2284, 2288, 2292, 2296, 2300, 2308, 2316, 2324, 2340, 2356, 2364, 2372, 2396, 2404, 2412, 2420, 2524], [1464, 1576, 1580, 1624, 1632, 1676, 1680, 1684, 1688, 1696, 1700, 1704, 1708, 1712, 1720, 1724, 1728, 1736, 1744, 1748, 1752, 1760, 1764, 1776, 1780, 1788, 1792, 1800, 1804, 1808, 1812, 1816, 1820, 1824, 1828, 1832, 1836, 1840, 1844, 1848, 1852, 1856, 1860, 1864, 1868, 1872, 1876, 1880, 1884, 1888, 1892, 1896, 1900, 1904, 1908, 1912, 1916, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2180, 2184, 2188, 2196, 2200, 2204, 2208, 2212, 2216, 2228, 2232, 2244, 2260, 2276, 2284, 2292, 2296, 2300, 2324, 2340, 2356, 2404, 2420], [1512, 1516, 1552, 1580, 1584, 1628, 1640, 1664, 1680, 1684, 1688, 1700, 1708, 1712, 1728, 1736, 1740, 1744, 1752, 1756, 1764, 1768, 1772, 1776, 1784, 1788, 1792, 1796, 1800, 1804, 1808, 1812, 1816, 1820, 1824, 1828, 1832, 1836, 1840, 1844, 1848, 1852, 1856, 1860, 1864, 1868, 1872, 1876, 1880, 1884, 1888, 1892, 1896, 1900, 1904, 1908, 1912, 1916, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2148, 2152, 2156, 2164, 2168, 2172, 2180, 2196, 2204, 2212, 2228, 2232, 2260, 2292, 2296, 2324, 2420], [1480, 1592, 1596, 1640, 1648, 1692, 1696, 1700, 1704, 1712, 1716, 1720, 1724, 1736, 1740, 1744, 1760, 1764, 1768, 1776, 1780, 1792, 1796, 1804, 1808, 1816, 1820, 1824, 1828, 1832, 1836, 1840, 1844, 1848, 1852, 1856, 1860, 1864, 1868, 1872, 1876, 1880, 1884, 1888, 1892, 1896, 1900, 1904, 1908, 1912, 1916, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2084, 2100, 2104, 2116, 2124, 2128, 2132, 2140, 2148, 2152, 2164, 2168, 2196, 2204, 2260], [1544, 1548, 1584, 1612, 1616, 1660, 1672, 1696, 1712, 1716, 1720, 1732, 1740, 1744, 1760, 1776, 1784, 1788, 1796, 1800, 1804, 1816, 1820, 1824, 1828, 1832, 1840, 1844, 1852, 1856, 1860, 1868, 1872, 1876, 1880, 1884, 1888, 1892, 1896, 1900, 1904, 1908, 1912, 1916, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2084, 2100, 2104, 2116, 2124, 2132, 2148, 2164, 2196, 2260], [1544, 1656, 1660, 1704, 1712, 1756, 1760, 1764, 1768, 1776, 1780, 1784, 1788, 1824, 1828, 1844, 1856, 1860, 1868, 1872, 1880, 1884, 1896, 1900, 1904, 1908, 1912, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2056, 2060, 2064, 2072, 2076, 2084, 2100, 2104, 2116, 2124, 2132, 2148, 2164, 2196], [1672, 1676, 1712, 1740, 1744, 1788, 1800, 1824, 1844, 1848, 1860, 1868, 1872, 1912, 1916, 1924, 1928, 1932, 1956, 1960, 1968, 1972, 1980, 1988, 1996, 2004, 2008, 2012, 2020, 2024, 2032, 2036, 2040, 2044, 2104, 2124, 2132, 2152, 2164, 2200, 2204, 2276, 2388], [1800, 1912, 1916, 1960, 2012, 2020, 2024, 2032, 2036, 2040, 2044, 2124, 2152, 2164, 2200, 2204, 2276, 2388], [2184, 2188, 2252, 2256, 2356, 2360, 2516], [], [], [], [], [], [1574, 1670, 1678, 1694, 1702, 1718, 1730, 1732, 1742, 1758, 1774, 1782, 1796, 1798, 1802, 1806, 1810, 1812, 1814, 1822, 1828, 1830, 1836, 1838, 1842, 1844, 1846, 1852, 1854, 1862, 1866, 1870, 1874, 1878, 1880, 1882, 1884, 1886, 1890, 1892, 1894, 1898, 1900, 1902, 1906, 1908, 1910, 1912, 1914, 1916, 1918, 1922, 1924, 1926, 1930, 1932, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1948, 1950, 1952, 1954, 1956, 1958, 1960, 1962, 1964, 1966, 1968, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2170, 2172, 2174, 2176, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2198, 2200, 2202, 2204, 2206, 2208, 2210, 2212, 2214, 2216, 2218, 2220, 2222, 2224, 2226, 2228, 2230, 2232, 2234, 2236, 2238, 2240, 2242, 2244, 2246, 2248, 2250, 2252, 2254, 2256, 2258, 2260, 2262, 2264, 2266, 2268, 2270, 2272, 2274, 2276, 2278, 2280, 2282, 2284, 2286, 2288, 2290, 2292, 2294, 2296, 2298, 2300, 2304, 2306, 2308, 2310, 2312, 2316, 2318, 2320, 2322, 2324, 2328, 2332, 2334, 2336, 2338, 2340, 2346, 2348, 2350, 2352, 2354, 2360, 2362, 2364, 2368, 2370, 2374, 2378, 2384, 2386, 2388, 2390, 2392, 2394, 2396, 2398, 2402, 2408, 2410, 2414, 2416, 2418, 2420, 2422, 2424, 2436, 2440, 2452, 2464, 2466, 2468, 2474, 2476, 2518, 2522, 2524, 2552, 2588, 2592, 2634], [1572, 1676, 1684, 1692, 1700, 1724, 1732, 1740, 1756, 1772, 1780, 1788, 1796, 1800, 1804, 1808, 1812, 1816, 1820, 1828, 1832, 1836, 1844, 1852, 1856, 1860, 1864, 1868, 1872, 1876, 1880, 1884, 1888, 1892, 1896, 1900, 1904, 1908, 1912, 1916, 1920, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1952, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2144, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2176, 2180, 2184, 2188, 2192, 2196, 2200, 2204, 2208, 2212, 2216, 2220, 2224, 2228, 2232, 2236, 2240, 2244, 2248, 2252, 2256, 2260, 2264, 2268, 2272, 2276, 2280, 2284, 2288, 2292, 2296, 2300, 2304, 2308, 2312, 2316, 2320, 2328, 2332, 2336, 2340, 2348, 2352, 2360, 2364, 2368, 2376, 2384, 2392, 2396, 2404, 2408, 2416, 2420, 2424, 2440, 2464, 2476, 2520, 2524, 2552, 2588, 2592], [1576, 1672, 1680, 1696, 1704, 1720, 1744, 1760, 1776, 1784, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2248, 2256, 2264, 2272, 2280, 2288, 2296, 2312, 2320, 2336, 2352, 2376, 2392, 2400, 2416, 2424, 2520], [1576, 1680, 1688, 1696, 1704, 1728, 1744, 1760, 1776, 1784, 1792, 1800, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2248, 2264, 2280, 2288, 2296, 2312, 2344, 2408, 2424], [1584, 1680, 1688, 1704, 1712, 1728, 1752, 1768, 1784, 1792, 1808, 1816, 1824, 1832, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2184, 2192, 2208, 2216, 2232, 2248, 2280, 2288, 2296, 2344, 2408], [1592, 1696, 1704, 1712, 1720, 1744, 1760, 1776, 1792, 1800, 1808, 1816, 1824, 1840, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2120, 2128, 2152, 2160, 2168, 2216, 2280], [1616, 1712, 1720, 1736, 1744, 1760, 1784, 1800, 1816, 1824, 1840, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2120, 2152, 2160, 2216], [1656, 1760, 1768, 1776, 1784, 1824, 1840, 1856, 1864, 1872, 1880, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2064, 2072, 2080, 2088, 2096, 2104, 2120, 2152, 2160, 2216], [1744, 1840, 1848, 1864, 1872, 1912, 1928, 1952, 1968, 1984, 1992, 2008, 2024, 2032, 2040, 2104, 2160, 2200, 2216, 2280], [1912, 2024, 2032, 2040, 2160, 2200, 2216, 2280], [2256, 2352, 2360, 2504, 2728], [], [], [], [], [], [1670, 1686, 1750, 1782, 1796, 1798, 1806, 1810, 1812, 1814, 1830, 1842, 1846, 1854, 1862, 1870, 1878, 1880, 1882, 1886, 1890, 1892, 1894, 1902, 1906, 1908, 1910, 1918, 1922, 1924, 1926, 1930, 1934, 1936, 1938, 1940, 1942, 1944, 1946, 1950, 1954, 1956, 1958, 1960, 1964, 1966, 1970, 1972, 1974, 1976, 1978, 1980, 1982, 1984, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2170, 2172, 2174, 2176, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2198, 2200, 2202, 2204, 2206, 2208, 2210, 2212, 2214, 2216, 2218, 2220, 2222, 2224, 2226, 2228, 2230, 2232, 2234, 2236, 2238, 2240, 2242, 2244, 2246, 2248, 2250, 2252, 2254, 2256, 2258, 2260, 2262, 2264, 2266, 2268, 2270, 2272, 2274, 2276, 2278, 2280, 2282, 2284, 2286, 2288, 2290, 2292, 2294, 2296, 2298, 2300, 2302, 2304, 2306, 2308, 2310, 2312, 2314, 2316, 2318, 2320, 2322, 2328, 2330, 2332, 2334, 2336, 2338, 2344, 2346, 2348, 2350, 2352, 2360, 2362, 2364, 2366, 2368, 2372, 2376, 2378, 2380, 2384, 2386, 2388, 2390, 2392, 2394, 2396, 2398, 2400, 2402, 2406, 2408, 2410, 2412, 2414, 2418, 2420, 2424, 2442, 2444, 2464, 2472, 2474, 2492, 2516, 2518, 2520, 2586, 2588, 2632, 2634], [1676, 1692, 1740, 1756, 1772, 1796, 1800, 1804, 1812, 1820, 1836, 1852, 1864, 1868, 1880, 1884, 1888, 1892, 1896, 1900, 1908, 1912, 1916, 1924, 1928, 1932, 1936, 1940, 1944, 1948, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1984, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2144, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2176, 2180, 2184, 2188, 2192, 2196, 2200, 2204, 2208, 2212, 2216, 2220, 2224, 2228, 2232, 2236, 2240, 2244, 2248, 2252, 2256, 2260, 2264, 2268, 2272, 2276, 2280, 2284, 2288, 2292, 2296, 2304, 2308, 2316, 2320, 2332, 2336, 2344, 2348, 2352, 2360, 2368, 2372, 2376, 2384, 2388, 2392, 2396, 2400, 2408, 2412, 2416, 2420, 2464, 2472, 2516, 2520, 2632], [1672, 1688, 1752, 1784, 1800, 1808, 1816, 1832, 1848, 1856, 1864, 1872, 1880, 1888, 1896, 1904, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2248, 2256, 2264, 2272, 2280, 2288, 2296, 2304, 2312, 2320, 2336, 2352, 2368, 2392, 2400, 2408, 2416, 2520], [1680, 1696, 1744, 1760, 1776, 1808, 1824, 1840, 1856, 1872, 1888, 1904, 1920, 1936, 1952, 1968, 1984, 2000, 2016, 2032, 2048, 2064, 2080, 2096, 2112, 2128, 2144, 2160, 2176, 2192, 2208, 2224, 2240, 2256, 2272, 2288, 2320, 2336, 2352, 2400, 2416], [1680, 1696, 1760, 1792, 1808, 1824, 1840, 1856, 1872, 1888, 1904, 1920, 1936, 1952, 1968, 1984, 2000, 2016, 2032, 2048, 2064, 2080, 2096, 2112, 2128, 2144, 2160, 2176, 2192, 2208, 2224, 2256, 2288, 2320, 2416], [1696, 1712, 1760, 1776, 1792, 1824, 1840, 1856, 1872, 1888, 1904, 1920, 1936, 1952, 1968, 1984, 2000, 2016, 2032, 2048, 2064, 2080, 2096, 2112, 2128, 2144, 2160, 2192, 2256], [1712, 1728, 1792, 1824, 1840, 1856, 1872, 1888, 1904, 1920, 1936, 1952, 1968, 1984, 2000, 2016, 2032, 2048, 2064, 2080, 2096, 2112, 2128, 2144, 2160, 2192, 2256], [1760, 1776, 1824, 1840, 1856, 1904, 1920, 1936, 1952, 1968, 1984, 2000, 2016, 2032, 2080, 2096, 2112, 2128, 2144, 2160, 2192], [1840, 1856, 1920, 1952, 1968, 1984, 2000, 2016, 2032, 2128, 2160, 2272, 2384], [2016, 2032, 2160, 2272, 2384], [2352, 2512], [], [], [], [], [], [1686, 1750, 1798, 1806, 1814, 1846, 1862, 1878, 1882, 1886, 1892, 1902, 1906, 1910, 1924, 1926, 1934, 1938, 1940, 1942, 1944, 1950, 1954, 1956, 1958, 1964, 1966, 1970, 1972, 1974, 1976, 1978, 1982, 1986, 1988, 1990, 1992, 1994, 1996, 1998, 2000, 2002, 2004, 2006, 2008, 2010, 2012, 2014, 2016, 2018, 2020, 2022, 2024, 2026, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2048, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2170, 2172, 2174, 2176, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2198, 2200, 2202, 2204, 2206, 2208, 2210, 2212, 2214, 2216, 2218, 2220, 2222, 2224, 2226, 2228, 2230, 2232, 2234, 2236, 2238, 2240, 2242, 2244, 2246, 2248, 2250, 2252, 2254, 2256, 2258, 2260, 2262, 2264, 2266, 2268, 2270, 2272, 2274, 2276, 2278, 2280, 2282, 2284, 2286, 2288, 2290, 2292, 2296, 2298, 2300, 2302, 2304, 2308, 2310, 2312, 2314, 2316, 2320, 2324, 2326, 2328, 2330, 2332, 2338, 2340, 2342, 2344, 2346, 2352, 2356, 2360, 2362, 2366, 2370, 2378, 2380, 2382, 2384, 2386, 2388, 2390, 2394, 2402, 2406, 2408, 2410, 2412, 2414, 2416, 2428, 2432, 2444, 2456, 2458, 2460, 2466, 2468, 2510, 2514, 2516, 2544, 2580, 2584, 2626], [1676, 1772, 1800, 1804, 1836, 1864, 1868, 1884, 1892, 1900, 1916, 1924, 1928, 1932, 1940, 1944, 1948, 1956, 1960, 1964, 1968, 1972, 1976, 1980, 1988, 1992, 1996, 2000, 2004, 2008, 2012, 2016, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2048, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2144, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2176, 2180, 2184, 2188, 2192, 2196, 2200, 2204, 2208, 2212, 2216, 2220, 2224, 2228, 2232, 2236, 2240, 2244, 2248, 2252, 2256, 2260, 2264, 2268, 2272, 2276, 2280, 2284, 2288, 2292, 2296, 2300, 2304, 2308, 2312, 2320, 2324, 2328, 2332, 2340, 2344, 2352, 2356, 2360, 2368, 2384, 2388, 2396, 2408, 2412, 2416, 2432, 2456, 2468, 2512, 2516, 2544, 2580, 2584], [1688, 1752, 1800, 1808, 1816, 1848, 1864, 1880, 1888, 1904, 1912, 1928, 1936, 1944, 1952, 1960, 1968, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2248, 2256, 2264, 2272, 2280, 2288, 2304, 2312, 2328, 2344, 2368, 2384, 2392, 2408, 2416, 2512], [1680, 1776, 1808, 1840, 1872, 1888, 1904, 1920, 1936, 1952, 1968, 1984, 2000, 2016, 2032, 2048, 2064, 2080, 2096, 2112, 2128, 2144, 2160, 2176, 2192, 2208, 2224, 2240, 2256, 2272, 2288, 2304, 2336, 2400, 2416], [1696, 1760, 1824, 1856, 1888, 1920, 1952, 1984, 2016, 2048, 2080, 2112, 2144, 2176, 2208, 2240, 2272, 2336, 2400], [1696, 1792, 1856, 1888, 1920, 1952, 1984, 2016, 2048, 2080, 2112, 2144, 2208, 2272], [1728, 1792, 1856, 1888, 1920, 1952, 1984, 2016, 2048, 2080, 2112, 2144, 2208], [1760, 1856, 1920, 1952, 1984, 2016, 2080, 2112, 2144, 2208], [1856, 1920, 1984, 2016, 2208, 2272], [2016, 2208, 2272], [2496, 2720], [], [], [], [], [], [1814, 1878, 1892, 1906, 1926, 1934, 1942, 1944, 1956, 1966, 1970, 1972, 1974, 1978, 1986, 1990, 1994, 1996, 1998, 2002, 2006, 2010, 2012, 2014, 2018, 2020, 2022, 2024, 2028, 2030, 2032, 2034, 2036, 2038, 2040, 2042, 2044, 2046, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2170, 2172, 2174, 2176, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2198, 2200, 2202, 2204, 2206, 2208, 2210, 2212, 2214, 2216, 2218, 2220, 2222, 2224, 2226, 2228, 2230, 2232, 2234, 2236, 2238, 2240, 2242, 2244, 2246, 2248, 2250, 2252, 2254, 2256, 2258, 2260, 2264, 2266, 2268, 2270, 2272, 2274, 2276, 2278, 2280, 2282, 2284, 2286, 2288, 2290, 2292, 2294, 2298, 2300, 2302, 2304, 2306, 2312, 2314, 2316, 2318, 2320, 2322, 2328, 2330, 2332, 2334, 2336, 2346, 2350, 2352, 2356, 2360, 2362, 2364, 2370, 2372, 2374, 2376, 2378, 2380, 2382, 2384, 2386, 2390, 2392, 2396, 2398, 2402, 2404, 2408, 2426, 2428, 2448, 2456, 2458, 2476, 2500, 2502, 2504, 2570, 2572, 2616, 2618], [1836, 1892, 1900, 1928, 1932, 1944, 1948, 1956, 1964, 1968, 1972, 1980, 1992, 1996, 2012, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2144, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2176, 2180, 2184, 2188, 2192, 2196, 2200, 2204, 2208, 2212, 2216, 2220, 2224, 2228, 2232, 2236, 2240, 2244, 2248, 2252, 2256, 2260, 2264, 2268, 2272, 2276, 2280, 2288, 2292, 2300, 2304, 2316, 2320, 2328, 2332, 2336, 2352, 2356, 2360, 2372, 2376, 2380, 2384, 2392, 2396, 2400, 2404, 2448, 2456, 2500, 2504, 2616], [1816, 1880, 1928, 1936, 1944, 1968, 1976, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2048, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2248, 2256, 2272, 2280, 2288, 2296, 2304, 2320, 2336, 2352, 2376, 2384, 2392, 2400, 2504], [1840, 1904, 1936, 1952, 1968, 1984, 2000, 2016, 2032, 2048, 2064, 2080, 2096, 2112, 2128, 2144, 2160, 2176, 2192, 2208, 2224, 2240, 2256, 2272, 2304, 2320, 2336, 2384, 2400], [1824, 1888, 1952, 1984, 2016, 2048, 2080, 2112, 2144, 2176, 2208, 2240, 2304, 2400], [1856, 1920, 1984, 2048, 2112, 2176, 2240], [1856, 1920, 1984, 2048, 2112, 2176, 2240], [1920, 1984, 2112, 2176], [1984, 2112, 2368], [2368], [2496], [], [], [], [], [], [1878, 1906, 1934, 1942, 1970, 1972, 1974, 1990, 1996, 1998, 2002, 2006, 2010, 2014, 2020, 2022, 2030, 2034, 2036, 2038, 2040, 2042, 2044, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2154, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2170, 2172, 2174, 2176, 2178, 2180, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2198, 2200, 2202, 2204, 2206, 2208, 2210, 2212, 2214, 2216, 2218, 2220, 2222, 2224, 2226, 2228, 2230, 2234, 2236, 2238, 2240, 2242, 2244, 2248, 2250, 2252, 2254, 2256, 2258, 2264, 2266, 2268, 2270, 2272, 2276, 2278, 2280, 2282, 2284, 2288, 2292, 2294, 2296, 2298, 2300, 2306, 2308, 2310, 2312, 2314, 2320, 2334, 2338, 2348, 2350, 2352, 2354, 2356, 2358, 2362, 2370, 2374, 2378, 2380, 2382, 2384, 2396, 2400, 2412, 2424, 2426, 2428, 2434, 2436, 2478, 2482, 2484, 2512, 2548, 2552, 2594], [1836, 1900, 1932, 1948, 1964, 1972, 1980, 1992, 1996, 2012, 2020, 2024, 2028, 2032, 2036, 2040, 2044, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2144, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2176, 2180, 2184, 2188, 2192, 2196, 2200, 2204, 2208, 2212, 2216, 2220, 2224, 2228, 2236, 2240, 2244, 2252, 2256, 2264, 2268, 2272, 2276, 2280, 2292, 2296, 2300, 2308, 2312, 2320, 2336, 2352, 2356, 2364, 2376, 2380, 2384, 2400, 2424, 2436, 2480, 2484, 2512, 2548, 2552], [1880, 1936, 1944, 1976, 1992, 2000, 2008, 2016, 2024, 2032, 2040, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2256, 2272, 2280, 2296, 2312, 2336, 2352, 2360, 2376, 2384, 2480], [1840, 1904, 1936, 1952, 1968, 1984, 2000, 2016, 2032, 2048, 2064, 2080, 2096, 2112, 2128, 2144, 2160, 2176, 2192, 2208, 2224, 2240, 2256, 2272, 2304, 2368, 2384], [1888, 1952, 1984, 2016, 2048, 2080, 2112, 2144, 2176, 2208, 2240, 2304, 2368], [1856, 1920, 1984, 2048, 2112, 2176, 2240], [1920, 2048, 2176], [1920, 2048, 2176], [2176], [2176], [2688], [], [], [], [], [], [1878, 1906, 1934, 1942, 1970, 1972, 1974, 1990, 1996, 1998, 2002, 2006, 2010, 2014, 2020, 2022, 2030, 2036, 2040, 2042, 2044, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084, 2086, 2088, 2090, 2092, 2094, 2096, 2098, 2100, 2102, 2104, 2106, 2108, 2110, 2112, 2114, 2116, 2118, 2120, 2122, 2124, 2126, 2128, 2130, 2132, 2134, 2136, 2138, 2140, 2142, 2144, 2146, 2148, 2150, 2152, 2156, 2158, 2160, 2162, 2164, 2166, 2168, 2172, 2174, 2178, 2182, 2184, 2186, 2188, 2190, 2192, 2194, 2196, 2200, 2202, 2204, 2210, 2212, 2214, 2216, 2220, 2222, 2224, 2226, 2228, 2230, 2234, 2236, 2238, 2242, 2248, 2250, 2252, 2254, 2258, 2266, 2268, 2270, 2272, 2282, 2298, 2300, 2306, 2308, 2310, 2312, 2314, 2316, 2318, 2320, 2322, 2326, 2328, 2334, 2338, 2340, 2344, 2362, 2364, 2384, 2392, 2394, 2412, 2436, 2438, 2440, 2506, 2508, 2552, 2554], [1900, 1932, 1948, 1964, 1972, 1980, 1992, 1996, 2012, 2020, 2024, 2032, 2036, 2040, 2052, 2056, 2060, 2064, 2068, 2072, 2076, 2080, 2084, 2088, 2092, 2096, 2100, 2104, 2108, 2112, 2116, 2120, 2124, 2128, 2132, 2136, 2140, 2144, 2148, 2152, 2156, 2160, 2164, 2168, 2172, 2176, 2184, 2188, 2192, 2196, 2200, 2212, 2216, 2224, 2228, 2236, 2240, 2252, 2268, 2272, 2308, 2312, 2316, 2320, 2328, 2332, 2336, 2340, 2384, 2392, 2436, 2440, 2552], [1880, 1936, 1944, 1976, 1992, 2000, 2008, 2016, 2024, 2032, 2056, 2064, 2072, 2080, 2088, 2096, 2104, 2112, 2120, 2128, 2136, 2144, 2152, 2160, 2168, 2176, 2184, 2192, 2216, 2224, 2232, 2240, 2256, 2272, 2312, 2320, 2328, 2336, 2440], [1904, 1936, 1952, 1968, 1984, 2000, 2016, 2064, 2080, 2096, 2112, 2128, 2144, 2160, 2176, 2192, 2240, 2256, 2272, 2320, 2336], [1888, 1952, 1984, 2016, 2080, 2112, 2144, 2176, 2240, 2336], [1920, 1984, 2112, 2176], [1920, 2048, 2176], [2048], [2048, 2304], [2304], [], [], [], [], [], [], [1814, 1878, 1892, 1894, 1934, 1944, 1946, 1970, 1972, 1978, 1980, 1990, 1996, 2010, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2070, 2072, 2074, 2082, 2084, 2086, 2088, 2092, 2098, 2100, 2102, 2106, 2108, 2110, 2114, 2116, 2126, 2128, 2130, 2136, 2138, 2142, 2164, 2166, 2168, 2172, 2180, 2182, 2184, 2220, 2222, 2224, 2226, 2228, 2230, 2234, 2242, 2246, 2250, 2252, 2254, 2272, 2296, 2298, 2306, 2308, 2350, 2354, 2356, 2384, 2420, 2424, 2466], [1708, 1820, 1892, 1896, 1932, 1944, 1964, 1972, 1992, 2052, 2056, 2060, 2064, 2072, 2076, 2084, 2088, 2092, 2100, 2108, 2116, 2124, 2128, 2136, 2140, 2164, 2168, 2172, 2180, 2184, 2224, 2228, 2236, 2248, 2252, 2272, 2296, 2308, 2352, 2356, 2384, 2420, 2424], [1816, 1880, 1896, 1936, 1992, 2056, 2064, 2072, 2088, 2104, 2112, 2128, 2144, 2168, 2184, 2224, 2232, 2248, 2256, 2352], [1712, 1824, 1936, 1968, 2064, 2080, 2096, 2112, 2128, 2144, 2176, 2240, 2256], [1824, 1888, 2080, 2112, 2176, 2240], [1728, 1984, 2112], [1920], [1792, 2048], [2048], [2048], [2560], [], [], [], [], [], [1814, 1878, 1892, 1894, 1934, 1944, 1946, 1970, 1972, 1978, 1980, 1996, 2050, 2052, 2054, 2056, 2058, 2060, 2062, 2064, 2066, 2070, 2072, 2084, 2088, 2106, 2108, 2136, 2138, 2180, 2182, 2184, 2250, 2252, 2296, 2298], [1708, 1820, 1892, 1896, 1932, 1944, 1972, 2052, 2056, 2060, 2064, 2072, 2076, 2084, 2136, 2180, 2184, 2296], [1816, 1880, 1896, 1936, 2056, 2064, 2072, 2184], [1712, 1824, 1936, 2064, 2080], [1824, 1888, 2080], [1728], [1920], [1792], [2048], [2048], [], [], [], [], [], [], [1366, 1590, 1734, 1742, 1838, 1842, 1844, 1908, 1912, 1954], [1580, 1736, 1740, 1840, 1844, 1908, 1912], [1368, 1592, 1736, 1744, 1840], [1584, 1744], [1376, 1600], [1600], [1408], [], [1536], [], [2048], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

theorem exc_0_1 : ¬HasWitness 0 1 := by
  apply no_witness_of_cert (C := cert1_l0) (B := 1) (l := 0)
  · decide
  · unfold memCert getGroup; decide
  · decide
  · apply closed_of_halves
    · decide
    · decide

theorem exc_1_2 : ¬HasWitness 1 2 := by
  apply no_witness_of_cert (C := cert2_l1) (B := 2) (l := 1)
  · decide
  · unfold memCert getGroup; decide
  · decide
  · apply closed_of_halves
    · decide
    · decide

theorem exc_1_3 : ¬HasWitness 1 3 := by
  apply no_witness_of_cert (C := cert3_l1) (B := 3) (l := 1)
  · decide
  · unfold memCert getGroup; decide
  · decide
  · apply closed_of_halves
    · decide
    · decide

theorem exc_2_4 : ¬HasWitness 2 4 := by
  apply no_witness_of_cert (C := cert4_l2) (B := 4) (l := 2)
  · decide
  · unfold memCert getGroup; decide
  · decide
  · apply closed_of_halves
    · decide
    · decide

theorem exc_3_5 : ¬HasWitness 3 5 := by
  apply no_witness_of_cert (C := cert5_l3) (B := 5) (l := 3)
  · decide
  · unfold memCert getGroup; decide
  · decide
  · apply closed_of_halves
    · decide
    · decide

theorem exc_4_7 : ¬HasWitness 4 7 := by
  apply no_witness_of_cert (C := cert7_l4) (B := 7) (l := 4)
  · decide
  · unfold memCert getGroup; decide
  · decide
  · apply closed_of_halves
    · decide
    · decide

theorem exc_5_8 : ¬HasWitness 5 8 := by
  apply no_witness_of_cert (C := cert8_l5) (B := 8) (l := 5)
  · decide
  · unfold memCert getGroup; decide
  · decide
  · apply closed_of_halves
    · decide
    · decide

theorem exc_6_10 : ¬HasWitness 6 10 := by
  apply no_witness_of_cert (C := cert10_l6) (B := 10) (l := 6)
  · decide
  · unfold memCert getGroup; decide
  · decide
  · apply closed_of_halves
    · decide
    · decide

theorem lower_bound {l B : ℕ} (hl : l ≤ 7) (hB : B < cTable l) :
    ¬HasWitness l B := by
  by_cases hsize : (2 : ℕ) ^ B ≤ 3 ^ l
  · exact no_witness_of_size hsize
  · interval_cases l
    · change B < 2 at hB
      have hBlo : 1 ≤ B := by
        by_contra hc
        push_neg at hc
        interval_cases B <;> norm_num at hsize
      interval_cases B
      exact exc_0_1
    · change B < 4 at hB
      have hBlo : 2 ≤ B := by
        by_contra hc
        push_neg at hc
        interval_cases B <;> norm_num at hsize
      interval_cases B
      · exact exc_1_2
      · exact exc_1_3
    · change B < 5 at hB
      have hBlo : 4 ≤ B := by
        by_contra hc
        push_neg at hc
        interval_cases B <;> norm_num at hsize
      interval_cases B
      exact exc_2_4
    · change B < 6 at hB
      have hBlo : 5 ≤ B := by
        by_contra hc
        push_neg at hc
        interval_cases B <;> norm_num at hsize
      interval_cases B
      exact exc_3_5
    · change B < 8 at hB
      have hBlo : 7 ≤ B := by
        by_contra hc
        push_neg at hc
        interval_cases B <;> norm_num at hsize
      interval_cases B
      exact exc_4_7
    · change B < 9 at hB
      have hBlo : 8 ≤ B := by
        by_contra hc
        push_neg at hc
        interval_cases B <;> norm_num at hsize
      interval_cases B
      exact exc_5_8
    · change B < 11 at hB
      have hBlo : 10 ≤ B := by
        by_contra hc
        push_neg at hc
        interval_cases B <;> norm_num at hsize
      interval_cases B
      exact exc_6_10
    · change B < 12 at hB
      have hle : B ≤ 11 := by omega
      have h2le : (2 : ℕ) ^ B ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hle
      norm_num at h2le hsize
      omega

theorem table_facts :
    (∀ l < 8, ∀ u < u0Table l, cTable l + u ≤ cTable (l + u)) ∧
    (∀ l < 8, l + u0Table l ≤ 7) ∧
    (∀ l < 8, (2 : ℕ) ^ (cTable l - 1 + u0Table l) ≤ 3 ^ (l + u0Table l)) := by
  decide

theorem no_witness_lt {l u B : ℕ} (hl : l ≤ 7) (hB : B < cTable l + u) :
    ¬HasWitness (l + u) B := by
  obtain ⟨hA, hB7, hsize0⟩ := table_facts
  have hl8 : l < 8 := by omega
  by_cases hu0 : u < u0Table l
  · have h7 := hB7 l hl8
    have ht := hA l hl8 u hu0
    exact lower_bound (by omega) (by omega)
  · have hu0le : u0Table l ≤ u := by omega
    have hsize : ∀ d : ℕ, (2 : ℕ) ^ (cTable l - 1 + (u0Table l + d)) ≤
        3 ^ (l + (u0Table l + d)) := by
      intro d
      induction d with
      | zero => simpa using hsize0 l hl8
      | succ d ih =>
        have e1 : cTable l - 1 + (u0Table l + (d + 1)) =
            (cTable l - 1 + (u0Table l + d)) + 1 := by omega
        have e2 : l + (u0Table l + (d + 1)) = (l + (u0Table l + d)) + 1 := by omega
        rw [e1, e2, pow_succ, pow_succ]
        exact mul_le_mul ih (by norm_num) (Nat.zero_le _) (Nat.zero_le _)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, u = u0Table l + d := ⟨u - u0Table l, by omega⟩
    have hszu : (2 : ℕ) ^ (cTable l - 1 + u) ≤ 3 ^ (l + u) := by
      rw [hd]; exact hsize d
    apply no_witness_of_size
    have hc1 : 1 ≤ cTable l := cTable_pos hl
    have hle : B ≤ cTable l - 1 + u := by omega
    exact le_trans (Nat.pow_le_pow_right (by decide) hle) hszu

theorem c_mono_step {l B : ℕ} (hl : l < 7) (hB : B < cTable l + 1) :
    ¬HasWitness (l + 1) B :=
  no_witness_lt (by omega) hB

theorem hasWitness_c {l : ℕ} (hl : l ≤ 7) : HasWitness l (cTable l) := by
  interval_cases l
  · exact ⟨[true, false, false], [false, false, true], 1, 1,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨[true, false, false, false, true, false],
      [false, false, true, false, false, true], 2, 3,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨[true, false, false, true, false, false, false],
      [false, false, false, false, true, false, true], 2, 9,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨[true, true, false, true, false, true, false, false, false, false],
      [false, false, false, false, true, false, true, false, true, true], 4, 27,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨[true, true, false, false, true, false, false, true, false, false,
        false, false],
      [false, false, false, false, false, false, true, true, false, true, false,
        true], 4, 81,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨[true, true, true, false, false, false, false, false, true, false,
        false, false, false],
      [false, false, false, false, false, false, true, true, false, false, false,
        true, true], 4, 243,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨[true, true, false, true, false, false, false, false, false, false,
        false, false, false, false, true],
      [false, false, false, false, false, false, true, false, false, false, false,
        true, true, true, false], 4, 729,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  · exact ⟨[true, true, true, true, false, false, false, false, false, false,
        false, false, false, true, false, false, false],
      [false, false, false, false, false, false, true, false, false, true, false,
        false, true, false, false, true, true], 5, 2187,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩

theorem collision_imp {l b p k M ζ : ℕ} {A B U V : List Bool} {w : ℕ}
    (hl : l ≤ 7) (ok : LiftLegal.Compatible A) (hB : B.count true = l)
    (hr : A.count true + p + B.count true ≤ M) (hk : k ≤ p + b)
    (hlenU : U.length = p + b) (hlenV : V.length = p + b)
    (hcntU : U.count true = p) (hcntV : V.count true = p)
    (hU : (⟨U, w⟩ : LiftCount.Pair) ∈ LiftCount.pairs M (p + b) p k ζ A B)
    (hV : (⟨V, w⟩ : LiftCount.Pair) ∈ LiftCount.pairs M (p + b) p k ζ A B)
    (hUV : U ≠ V) : k + cTable l ≤ b := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨_, _, _, _, _, x, z, y, runA, runU, runB, hz⟩ :=
    (LiftCount.mem_pairs ok hr hk).mp hU
  obtain ⟨_, _, _, _, _, x', z', y', runA', runV, runB', hz'⟩ :=
    (LiftCount.mem_pairs ok hr hk).mp hV
  have hxeq : x = x' := by
    have f := zero_iff_run.mpr runA
    have g := zero_iff_run.mpr runA'
    unfold defect at f g
    have j : (3 : ℤ) ^ (A.count true) * x = (3 : ℤ) ^ (A.count true) * x' := by
      linarith only [f, g]
    exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (A.count true) ≠ 0) j
  subst hxeq
  have hmod2 : z ≡ z' [MOD 2 ^ k] := hz.trans hz'.symm
  have hmod3 : z ≡ z' [MOD 3 ^ l] := LiftUnique.terminal hB runB runB'
  have eU := zero_iff_run.mpr runU
  have eV := zero_iff_run.mpr runV
  unfold defect at eU eV
  rw [hlenU, hcntU] at eU
  rw [hlenV, hcntV] at eV
  have hoff : offset U - offset V = (3 : ℤ) ^ p * ((z' : ℤ) - (z : ℤ)) := by
    linarith only [eU, eV]
  have hzz : z ≠ z' := by
    intro hzz'
    subst hzz'
    apply hUV
    have hoff2 : offset U = offset V := by linarith only [hoff]
    exact JoinMiddle.unique (hlenU.trans hlenV.symm) (hcntU.trans hcntV.symm) hoff2
  have hdvd2 : (2 : ℤ) ^ k ∣ (z : ℤ) - (z' : ℤ) := by
    have h2 : (z' : ℤ) ≡ (z : ℤ) [ZMOD (2 : ℤ) ^ k] := by
      have hmod2' : z' ≡ z [MOD 2 ^ k] := hmod2.symm
      exact_mod_cast Int.natCast_modEq_iff.mpr hmod2'
    exact Int.modEq_iff_dvd.mp h2
  have hdvd3 : (3 : ℤ) ^ l ∣ (z : ℤ) - (z' : ℤ) := by
    have h3 : (z' : ℤ) ≡ (z : ℤ) [ZMOD (3 : ℤ) ^ l] := by
      have hmod3' : z' ≡ z [MOD 3 ^ l] := hmod3.symm
      exact_mod_cast Int.natCast_modEq_iff.mpr hmod3'
    exact Int.modEq_iff_dvd.mp h3
  have hdvd : (2 : ℤ) ^ k * (3 : ℤ) ^ l ∣ (z : ℤ) - (z' : ℤ) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow.mul_dvd hdvd2 hdvd3
  obtain ⟨e, he⟩ := hdvd
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0] at he
    simp at he
    apply hzz
    have hz2 : (z : ℤ) = (z' : ℤ) := by linarith only [he]
    exact_mod_cast hz2
  have he' : (z' : ℤ) - (z : ℤ) = -((2 : ℤ) ^ k * (3 : ℤ) ^ l * e) := by
    rw [← he]; ring
  have hoff2 : offset U - offset V = (3 : ℤ) ^ p * ((2 : ℤ) ^ k * (3 : ℤ) ^ l * (-e)) := by
    rw [hoff, he']; ring
  have hmodeq : offset U ≡ offset V [ZMOD (2 : ℤ) ^ k] := by
    rw [Int.modEq_iff_dvd]
    have hdvdUV : (2 : ℤ) ^ k ∣ offset U - offset V := by
      rw [hoff2]
      exact ⟨(3 : ℤ) ^ p * ((3 : ℤ) ^ l * (-e)), by ring⟩
    rw [show offset V - offset U = -(offset U - offset V) by ring]
    exact dvd_neg.mpr hdvdUV
  have hsuff := (JoinCount.suffix_iff (hcntU.trans hcntV.symm)
    (by omega) (by omega)).mp hmodeq
  set S := U.drop (U.length - k) with hSdef
  have hsuffS : S = V.drop (V.length - k) := hsuff
  set U0 := U.take (U.length - k) with hU0def
  set V0 := V.take (V.length - k) with hV0def
  have hSlen : S.length = k := by
    rw [hSdef, List.length_drop, hlenU]
    omega
  have hU0len : U0.length = p + b - k := by
    rw [hU0def, List.length_take, hlenU]
    omega
  have hV0len : V0.length = p + b - k := by
    rw [hV0def, List.length_take, hlenV]
    omega
  have hsplitU : U0.count true + S.count true = p := by
    rw [hU0def, hSdef, ← List.count_append, List.take_append_drop, hcntU]
  have hsplitV : V0.count true + S.count true = p := by
    have h1 : V0.count true + (V.drop (V.length - k)).count true = p := by
      rw [hV0def, ← List.count_append, List.take_append_drop, hcntV]
    rwa [← hsuffS] at h1
  have hu_le_k : S.count true ≤ k := by
    have hle := List.count_le_length (l := S) (a := true)
    omega
  have hu_le_p : S.count true ≤ p := by omega
  have hU0cnt : U0.count true = p - S.count true := by omega
  have hV0cnt : V0.count true = p - S.count true := by omega
  have hcfUeq : U.count false = b := count_false_eq hlenU hcntU
  have hcfVeq : V.count false = b := count_false_eq hlenV hcntV
  have hScntF : S.count false = k - S.count true := by
    have h1 := count_add_len S
    omega
  have hU0cf : U0.count false = b - (k - S.count true) := by
    have h1 : U0.count false + S.count false = b := by
      rw [hU0def, hSdef, ← List.count_append, List.take_append_drop, hcfUeq]
    omega
  have hV0cf : V0.count false = b - (k - S.count true) := by
    have h1 : V0.count false + (V.drop (V.length - k)).count false = b := by
      rw [hV0def, ← List.count_append, List.take_append_drop, hcfVeq]
    rw [← hsuffS] at h1
    omega
  have hU0split : U0 ++ S = U := by
    rw [hU0def, hSdef, List.take_append_drop]
  have hV0split : V0 ++ S = V := by
    have h2 : V0 ++ V.drop (V.length - k) = V := by
      rw [hV0def]; exact List.take_append_drop _ _
    rwa [← hsuffS] at h2
  have hoff0 : offset U - offset V = (2 : ℤ) ^ k * (offset U0 - offset V0) := by
    have e1 : offset U = (2 : ℤ) ^ k * offset U0 +
        (3 : ℤ) ^ (p - S.count true) * offset S := by
      rw [← hU0split, offset_append, hSlen, hU0cnt]
    have e2 : offset V = (2 : ℤ) ^ k * offset V0 +
        (3 : ℤ) ^ (p - S.count true) * offset S := by
      rw [← hV0split, offset_append, hSlen, hV0cnt]
    rw [e1, e2]; ring
  have hpos : 1 ≤ p - S.count true := by
    by_contra hcon
    push_neg at hcon
    have hp0 : p - S.count true = 0 := by omega
    have hU0eq : U0 = List.replicate (p + b - k) false := by
      have h1 := eq_replicate_false (w := U0) (by omega : U0.count true = 0)
      rwa [hU0len] at h1
    have hV0eq : V0 = List.replicate (p + b - k) false := by
      have h1 := eq_replicate_false (w := V0) (by omega : V0.count true = 0)
      rwa [hV0len] at h1
    rw [hU0eq, hV0eq] at hoff0
    simp only [sub_self, mul_zero] at hoff0
    have he00 : (3 : ℤ) ^ p * ((2 : ℤ) ^ k * (3 : ℤ) ^ l * (-e)) = 0 := by
      linarith only [hoff2, hoff0]
    rcases mul_eq_zero.mp he00 with h | h
    · exact absurd h (pow_ne_zero _ (show (3 : ℤ) ≠ 0 by norm_num))
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ (show (2 : ℤ) ≠ 0 by norm_num))
      · exact absurd h (pow_ne_zero _ (show (3 : ℤ) ≠ 0 by norm_num))
    · exact he0 (neg_eq_zero.mp h)
  have hlenU0full := count_add_len U0
  have hlenV0full := count_add_len V0
  have hU0cfS : U0.count false + S.count false = b := by
    rw [hU0def, hSdef, ← List.count_append, List.take_append_drop, hcfUeq]
  have hkSb : k - S.count true ≤ b := by omega
  have hwitness : HasWitness (l + S.count true) (b - (k - S.count true)) := by
    refine ⟨U0, V0, p - S.count true, (3 : ℤ) ^ (l + S.count true) * (-e), hpos, ?_, ?_,
      hU0cnt, hV0cnt, ?_, dvd_mul_right _ _, ?_⟩
    · rw [hU0len]; omega
    · rw [hV0len]; omega
    · exact mul_ne_zero (pow_ne_zero _ (show (3 : ℤ) ≠ 0 by norm_num)) (neg_ne_zero.mpr he0)
    · have hcancel : (2 : ℤ) ^ k * (offset U0 - offset V0) =
          (2 : ℤ) ^ k * ((3 : ℤ) ^ (p - S.count true) *
            ((3 : ℤ) ^ (l + S.count true) * (-e))) := by
        rw [← hoff0, hoff2]
        have h3 : (3 : ℤ) ^ (p - S.count true) * (3 : ℤ) ^ (l + S.count true) =
            (3 : ℤ) ^ p * (3 : ℤ) ^ l := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        calc (3 : ℤ) ^ p * ((2 : ℤ) ^ k * (3 : ℤ) ^ l * (-e))
            = (2 : ℤ) ^ k * ((3 : ℤ) ^ p * (3 : ℤ) ^ l * (-e)) := by ring
          _ = (2 : ℤ) ^ k * ((3 : ℤ) ^ (p - S.count true) *
              ((3 : ℤ) ^ (l + S.count true) * (-e))) := by rw [← h3]; ring
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) hcancel
  have hcpos : 1 ≤ cTable l := cTable_pos hl
  exact absurd hwitness (no_witness_lt hl (by omega))

theorem distinct_at {l b p k M ζ : ℕ} {A B U V : List Bool} {w : ℕ}
    (hl : l ≤ 7) (ok : LiftLegal.Compatible A) (hB : B.count true = l)
    (hr : A.count true + p + B.count true ≤ M) (hk : k ≤ p + b)
    (hlt : b < k + cTable l)
    (hU : (⟨U, w⟩ : LiftCount.Pair) ∈ LiftCount.pairs M (p + b) p k ζ A B)
    (hV : (⟨V, w⟩ : LiftCount.Pair) ∈ LiftCount.pairs M (p + b) p k ζ A B) :
    U = V := by
  have hlenU : U.length = p + b := ((LiftCount.mem_pairs ok hr hk).mp hU).1
  have hcntU : U.count true = p := ((LiftCount.mem_pairs ok hr hk).mp hU).2.1
  have hlenV : V.length = p + b := ((LiftCount.mem_pairs ok hr hk).mp hV).1
  have hcntV : V.count true = p := ((LiftCount.mem_pairs ok hr hk).mp hV).2.1
  by_contra hUV
  have hle := collision_imp hl ok hB hr hk hlenU hlenV hcntU hcntV hU hV hUV
  omega

theorem count_false_replicate_true (g : ℕ) :
    (List.replicate g true).count false = 0 := by
  induction g with
  | zero => rfl
  | succ g ih => rw [List.replicate_succ]; simp [List.count_cons, ih]

theorem sharp_collision {l b : ℕ} (hl : l ≤ 7) (hbc : cTable l ≤ b) :
    ∃ p0 : ℕ, ∀ (A B : List Bool) (M t : ℕ),
      LiftLegal.Compatible A → B.count true = l →
      A.count true + (t + p0) + B.count true ≤ M →
      ∃ U V w ζ, U ≠ V ∧ U.count true = t + p0 ∧ V.count true = t + p0 ∧
        U.count false = b ∧ V.count false = b ∧
        (⟨U, w⟩ : LiftCount.Pair) ∈
          LiftCount.pairs M ((t + p0) + b) (t + p0) (b - cTable l) ζ A B ∧
        (⟨V, w⟩ : LiftCount.Pair) ∈
          LiftCount.pairs M ((t + p0) + b) (t + p0) (b - cTable l) ζ A B := by
  obtain ⟨U0, V0, p0, d0, hp0, hlenU0, hlenV0, hcntU0, hcntV0, hd0, hdvdd0,
    hoff0⟩ := hasWitness_c hl
  refine ⟨p0, ?_⟩
  intro A B M t ok hBlt hrM
  have hcfU0 : U0.count false = cTable l := count_false_eq hlenU0 hcntU0
  have hcfV0 : V0.count false = cTable l := count_false_eq hlenV0 hcntV0
  set U := List.replicate t true ++ U0 ++ List.replicate (b - cTable l) false with hUdef
  set V := List.replicate t true ++ V0 ++ List.replicate (b - cTable l) false with hVdef
  have hcntU : U.count true = t + p0 := by
    simp only [hUdef, List.count_append, count_true_replicate_true,
      count_true_replicate_false, hcntU0, Nat.add_zero]
  have hcntV : V.count true = t + p0 := by
    simp only [hVdef, List.count_append, count_true_replicate_true,
      count_true_replicate_false, hcntV0, Nat.add_zero]
  have hcfU : U.count false = b := by
    simp only [hUdef, List.count_append, count_false_replicate_true,
      count_false_replicate_false, hcfU0, Nat.zero_add]
    omega
  have hcfV : V.count false = b := by
    simp only [hVdef, List.count_append, count_false_replicate_true,
      count_false_replicate_false, hcfV0, Nat.zero_add]
    omega
  have hlenU : U.length = (t + p0) + b := by
    have h1 := count_add_len U
    omega
  have hlenV : V.length = (t + p0) + b := by
    have h1 := count_add_len V
    omega
  have hdiff0 : offset (U0 ++ List.replicate (b - cTable l) false) -
      offset (V0 ++ List.replicate (b - cTable l) false) =
      (2 : ℤ) ^ (b - cTable l) * (offset U0 - offset V0) := by
    simp only [offset_append, List.length_replicate, hcntU0, hcntV0]
    ring
  have hlenX : (U0 ++ List.replicate (b - cTable l) false).length =
      p0 + cTable l + (b - cTable l) := by
    simp [List.length_append, hlenU0]
  have hlenY : (V0 ++ List.replicate (b - cTable l) false).length =
      p0 + cTable l + (b - cTable l) := by
    simp [List.length_append, hlenV0]
  have hdiff : offset U - offset V =
      (3 : ℤ) ^ t * (2 : ℤ) ^ (b - cTable l) * (offset U0 - offset V0) := by
    rw [hUdef, hVdef]
    simp only [List.append_assoc]
    rw [offset_append (List.replicate t true)
        (U0 ++ List.replicate (b - cTable l) false),
      offset_append (List.replicate t true)
        (V0 ++ List.replicate (b - cTable l) false),
      hlenX, hlenY, count_true_replicate_true]
    linear_combination (3 : ℤ) ^ t * hdiff0
  have hoffU : offset U - offset V =
      (3 : ℤ) ^ (t + p0) * ((2 : ℤ) ^ (b - cTable l) * d0) := by
    rw [hdiff, hoff0, pow_add]; ring
  have hcntFull : (A ++ U ++ B).count true = A.count true + (t + p0) + l := by
    simp only [List.count_append, hcntU, hBlt]
  have hcntFullV : (A ++ V ++ B).count true = A.count true + (t + p0) + l := by
    simp only [List.count_append, hcntV, hBlt]
  have hrM' : (A ++ U ++ B).count true ≤ M := by rw [hcntFull]; omega
  have hrVcount : (A ++ V ++ B).count true ≤ M := by rw [hcntFullV]; omega
  have hcard : (LiftCount.lifts M (A ++ U ++ B)).card =
      3 ^ (M - (A.count true + (t + p0) + l)) := by
    unfold LiftCount.lifts
    have h1 := LiftResidues.count M ((A ++ U ++ B).count true)
      ((A ++ U ++ B).length + (4 * M + 82)) (LiftLegal.residue (A ++ U ++ B)) hrM'
    rw [h1, hcntFull]
  have hposcard : (LiftCount.lifts M (A ++ U ++ B)).Nonempty := by
    rw [← Finset.card_pos, hcard]; positivity
  obtain ⟨w, hw⟩ := hposcard
  obtain ⟨hwtop, htritsU⟩ := (LiftCount.mem_lifts).mp hw
  have htritsU2 : LiftLegal.trits (LiftLegal.height M w) (A ++ (U ++ B)) := by
    simpa only [List.append_assoc] using htritsU
  have hwpos : 0 < w := by
    by_contra hbad
    push_neg at hbad
    have hw0 : w = 0 := by omega
    have cyl := LiftLegal.cylinder ok (LiftLegal.initial htritsU2)
    rw [hw0] at cyl
    unfold LiftLegal.height at cyl
    rw [mul_zero] at cyl
    exact (by decide : ¬((0 : ℕ) ≡ 1040 [MOD 3 ^ 16])) cyl
  have hposH : 0 < LiftLegal.height M w :=
    lt_of_le_of_lt (Nat.zero_le _) (LiftLegal.height_bound hwpos hrM')
  have hsizeH : LiftLegal.height M w - 1 + 1 = LiftLegal.height M w :=
    Nat.sub_add_cancel hposH
  obtain ⟨y, runFull⟩ :=
    (LiftLegal.large_run (LiftLegal.height_bound hwpos hrM')).mp htritsU
  obtain ⟨z, runAU, runB⟩ := LiftLegal.split_run runFull (by
    rw [hsizeH]
    exact LiftLegal.height_bound hwpos (by
      have hle : (A ++ U).count true ≤ (A ++ U ++ B).count true := by
        simp only [List.count_append]
        omega
      omega))
  obtain ⟨x, runA, runU⟩ := LiftLegal.split_run runAU (by
    rw [hsizeH]
    exact LiftLegal.height_bound hwpos (by
      have hle : A.count true ≤ (A ++ U).count true := by
        simp only [List.count_append]
        omega
      have hle2 : (A ++ U).count true ≤ (A ++ U ++ B).count true := by
        simp only [List.count_append]
        omega
      omega))
  have hk_le : b - cTable l ≤ (t + p0) + b := by omega
  have hklenU : b - cTable l ≤ U.length := by omega
  have hklenV : b - cTable l ≤ V.length := by omega
  have congU : offset U ≡ -(3 : ℤ) ^ (t + p0) * (z : ℤ)
      [ZMOD (2 : ℤ) ^ (b - cTable l)] := by
    rw [← hcntU]
    exact (LiftLegal.bits runU hklenU).mp rfl
  have hdiffFull : offset (A ++ U ++ B) - offset (A ++ V ++ B) =
      (2 : ℤ) ^ B.length * (3 : ℤ) ^ A.count true * (offset U - offset V) := by
    have hlenUB : (U ++ B).length = (V ++ B).length := by
      simp only [List.length_append, hlenU, hlenV]
    simp only [offset_append, List.count_append, hcntU, hcntV, hlenU, hlenV]
    ring
  have hdvdFull : (3 : ℤ) ^ (A.count true + (t + p0) + l) ∣
      offset (A ++ U ++ B) - offset (A ++ V ++ B) := by
    obtain ⟨e0, he0⟩ := hdvdd0
    rw [hdiffFull, hoffU, he0]
    exact ⟨(2 : ℤ) ^ B.length * (2 : ℤ) ^ (b - cTable l) * e0, by
      rw [pow_add (3 : ℤ) ((A.count true) + (t + p0)) l,
        pow_add (3 : ℤ) (A.count true) (t + p0)]; ring⟩
  have htritsV : LiftLegal.trits (LiftLegal.height M w) (A ++ V ++ B) := by
    rw [LiftLegal.trits_iff] at htritsU ⊢
    have hcntEq : (A ++ V ++ B).count true = (A ++ U ++ B).count true := by
      simp only [List.count_append, hcntU, hcntV]
    have hlenEq2 : (A ++ V ++ B).length = (A ++ U ++ B).length := by
      simp only [List.length_append, hlenU, hlenV]
    rw [hcntEq, hlenEq2]
    have hdvdFull2 : (3 : ℤ) ^ (A ++ U ++ B).count true ∣
        offset (A ++ U ++ B) - offset (A ++ V ++ B) := by
      rw [hcntFull]; exact hdvdFull
    have hsum : (2 : ℤ) ^ (A ++ U ++ B).length * ((LiftLegal.height M w : ℤ) - 1) -
        offset (A ++ V ++ B) =
        ((2 : ℤ) ^ (A ++ U ++ B).length * ((LiftLegal.height M w : ℤ) - 1) -
          offset (A ++ U ++ B)) +
        (offset (A ++ U ++ B) - offset (A ++ V ++ B)) := by ring
    rw [hsum]
    exact dvd_add htritsU hdvdFull2
  have hdvdUV : (2 : ℤ) ^ (b - cTable l) ∣ offset U - offset V := by
    rw [hoffU]
    exact ⟨(3 : ℤ) ^ (t + p0) * d0, by ring⟩
  have congV : offset V ≡ -(3 : ℤ) ^ (t + p0) * (z : ℤ)
      [ZMOD (2 : ℤ) ^ (b - cTable l)] := by
    have hcongUV : offset V ≡ offset U [ZMOD (2 : ℤ) ^ (b - cTable l)] :=
      Int.modEq_iff_dvd.mpr hdvdUV
    exact hcongUV.trans congU
  refine ⟨U, V, w, z, ?_, hcntU, hcntV, hcfU, hcfV, ?_, ?_⟩
  · intro hEq
    have hne : offset U - offset V ≠ 0 := by
      rw [hoffU]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd0)
    exact hne (by rw [hEq]; simp)
  · exact (LiftCount.mem_pairs ok hrM hk_le).mpr ⟨hlenU, hcntU,
      (LiftLegal.realize_iff ok hrM' hklenU).mpr ⟨hwtop, htritsU, by
        rw [hcntU]; exact congU⟩⟩
  · exact (LiftCount.mem_pairs ok hrM hk_le).mpr ⟨hlenV, hcntV,
      (LiftLegal.realize_iff ok hrVcount hklenV).mpr ⟨hwtop, htritsV, by
        rw [hcntV]; exact congV⟩⟩

theorem distinct_lift_cutoff {l b : ℕ} (hl : l ≤ 7) (hb : 1 ≤ b) :
    (∀ (A B : List Bool) (M p k ζ : ℕ),
      LiftLegal.Compatible A → B.count true = l →
      A.count true + p + B.count true ≤ M → k ≤ p + b → b < k + cTable l →
      ∀ U V w, (⟨U, w⟩ : LiftCount.Pair) ∈ LiftCount.pairs M (p + b) p k ζ A B →
        (⟨V, w⟩ : LiftCount.Pair) ∈ LiftCount.pairs M (p + b) p k ζ A B → U = V) ∧
    (cTable l ≤ b → ∃ p0 : ℕ, ∀ (A B : List Bool) (M t : ℕ),
      LiftLegal.Compatible A → B.count true = l →
      A.count true + (t + p0) + B.count true ≤ M →
      ∃ U V w ζ, U ≠ V ∧ U.count true = t + p0 ∧ V.count true = t + p0 ∧
        U.count false = b ∧ V.count false = b ∧
        (⟨U, w⟩ : LiftCount.Pair) ∈
          LiftCount.pairs M ((t + p0) + b) (t + p0) (b - cTable l) ζ A B ∧
        (⟨V, w⟩ : LiftCount.Pair) ∈
          LiftCount.pairs M ((t + p0) + b) (t + p0) (b - cTable l) ζ A B) := by
  exact ⟨fun A B M p k ζ ok hB hr hk hlt U V w hU hV =>
    distinct_at hl ok hB hr hk hlt hU hV, fun hbc => sharp_collision hl hbc⟩

end CollatzConjecture.DistinctLiftCutoff
