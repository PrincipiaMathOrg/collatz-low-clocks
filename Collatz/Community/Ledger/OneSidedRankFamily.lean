import Collatz.Community.Ledger.OneSidedRankGap
import Collatz.Community.Ledger.PrimitiveCycleReduction

/-!
# An unconditional infinite family excluded from positive integral Collatz cycles

The rank graph, finite count, actual positive words, prime-period primitivity,
shape construction, all-phase rational growth and nonintegrality are proved here.
The main consumer is `RankDistanceProfiles.infinite_nonintegral_family`.
This does not prove the global no-cycle or no-divergent-orbit obligations.
-/

-- RankDistanceProfiles

namespace CollatzConjecture.RankDistanceProfiles

open RankLift Fin.CommRing

inductive Move where
  | chronological
  | forward
  | backward
  deriving DecidableEq

def step (k s : ℕ) (r : Fin (k + 1)) : Move → Fin (k + 1)
  | .chronological => predecessor k s r
  | .forward => r + 1
  | .backward => r - 1

def cost (k s : ℕ) (r : Fin (k + 1)) : Move → ℕ
  | .chronological => wrap k s r - 1
  | .forward => 1
  | .backward => 1

def endpoint (k s : ℕ) (r : Fin (k + 1)) : List Move → Fin (k + 1)
  | [] => r
  | a :: p => endpoint k s (step k s r a) p

def pathCost (k s : ℕ) (r : Fin (k + 1)) : List Move → ℕ
  | [] => 0
  | a :: p => cost k s r a + pathCost k s (step k s r a) p

def chronologicalCount : List Move → ℕ
  | [] => 0
  | .chronological :: p => 1 + chronologicalCount p
  | _ :: p => chronologicalCount p

def balance : List Move → ℤ
  | [] => 0
  | .chronological :: p => balance p
  | .forward :: p => 1 + balance p
  | .backward :: p => -1 + balance p

theorem endpoint_formula (k s : ℕ) (r : Fin (k + 1)) (p : List Move) :
    endpoint k s r p = r - (chronologicalCount p * s : ℕ) + (balance p : Fin (k + 1)) := by
  induction p generalizing r with
  | nil => simp [endpoint, chronologicalCount, balance]
  | cons a p ih =>
    cases a <;> simp only [endpoint, step, chronologicalCount, balance, ih,
      predecessor_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Int.cast_add, Int.cast_one, Int.cast_neg] <;> ring

theorem chronologicalCount_le_length (p : List Move) : chronologicalCount p ≤ p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp only [chronologicalCount, List.length_cons] <;> omega

theorem balance_bounds (k s : ℕ) (r : Fin (k + 1)) (p : List Move) :
    -(pathCost k s r p : ℤ) ≤ balance p ∧ balance p ≤ (pathCost k s r p : ℤ) := by
  induction p generalizing r with
  | nil => simp [pathCost, balance]
  | cons a p ih =>
    have h := ih (step k s r a)
    cases a <;> simp only [pathCost, balance, cost, Nat.cast_add] at * <;> omega

theorem wrap_bounds (k s : ℕ) (hs : k + 1 < s) (hs2 : s < 2 * (k + 1))
    (r : Fin (k + 1)) : 1 ≤ wrap k s r ∧ wrap k s r ≤ 2 := by
  have h := wrap_identity k s r
  have hr := r.isLt
  have hp := (predecessor k s r).isLt
  constructor
  · by_contra! hz
    have he : wrap k s r = 0 := by omega
    rw [he] at h
    omega
  · by_contra! hz
    have hh : 3 * (k + 1) ≤ (k + 1) * wrap k s r :=
      by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (k + 1) hz
    omega

theorem adjacent_cost_positive (k s : ℕ) (hs : k + 1 < s)
    (hs2 : s < 2 * (k + 1)) (hhalf : 3 * (k + 1) < 2 * s)
    (r : Fin (k + 1)) (a b : Move) :
    1 ≤ cost k s r a + cost k s (step k s r a) b := by
  cases a <;> cases b <;> simp only [cost, step] <;> try omega
  have ha := wrap_bounds k s hs hs2 r
  have hb := wrap_bounds k s hs hs2 (predecessor k s r)
  have he := wrap_identity k s r
  have hf := wrap_identity k s (predecessor k s r)
  have hr := r.isLt
  have hq := (predecessor k s (predecessor k s r)).isLt
  by_contra! h
  have hwa : wrap k s r = 1 := by omega
  have hwb : wrap k s (predecessor k s r) = 1 := by omega
  rw [hwa] at he
  rw [hwb] at hf
  omega

theorem path_length_bound (k s : ℕ) (hs : k + 1 < s)
    (hs2 : s < 2 * (k + 1)) (hhalf : 3 * (k + 1) < 2 * s)
    (r : Fin (k + 1)) (p : List Move) :
    p.length ≤ 2 * pathCost k s r p + 1 := by
  match p with
  | [] => simp [pathCost]
  | [_] => simp only [pathCost, List.length_singleton]; omega
  | a :: b :: p =>
    have ih := path_length_bound k s hs hs2 hhalf
      (step k s (step k s r a) b) p
    have hc := adjacent_cost_positive k s hs hs2 hhalf r a b
    simp only [List.length_cons, pathCost] at *
    omega
termination_by p.length

theorem endpoint_backward (k s a : ℕ) (r : Fin (k + 1)) :
    endpoint k s r (List.replicate a .backward) = r - (a : Fin (k + 1)) := by
  induction a generalizing r with
  | zero => simp [endpoint]
  | succ a ih => simp only [List.replicate_succ, endpoint, step, ih, Nat.cast_add,
      Nat.cast_one]; ring

theorem exists_path_cost (k s : ℕ) (r : Fin (k + 1)) :
    ∃ d : ℕ, ∃ p : List Move, endpoint k s r p = 0 ∧ pathCost k s r p = d := by
  refine ⟨_, List.replicate r.val .backward, ?_, rfl⟩
  simp [endpoint_backward]

noncomputable def distance (k s : ℕ) (r : Fin (k + 1)) : ℕ := by
  classical
  exact Nat.find (exists_path_cost k s r)

theorem distance_witness (k s : ℕ) (r : Fin (k + 1)) :
    ∃ p : List Move, endpoint k s r p = 0 ∧ pathCost k s r p = distance k s r := by
  classical
  exact Nat.find_spec (exists_path_cost k s r)

theorem distance_le_cost (k s : ℕ) (r : Fin (k + 1)) (p : List Move)
    (hp : endpoint k s r p = 0) : distance k s r ≤ pathCost k s r p := by
  classical
  exact Nat.find_min' (exists_path_cost k s r) ⟨p, hp, rfl⟩

theorem distance_zero (k s : ℕ) : distance k s 0 = 0 := by
  have h := distance_le_cost k s 0 [] rfl
  simpa [pathCost] using h

theorem distance_step (k s : ℕ) (r : Fin (k + 1)) (a : Move) :
    distance k s r ≤ cost k s r a + distance k s (step k s r a) := by
  obtain ⟨p, hp, hc⟩ := distance_witness k s (step k s r a)
  simpa only [pathCost, hc] using distance_le_cost k s r (a :: p) hp

noncomputable def height (k s H : ℕ) (r : Fin (k + 1)) : ℕ := min H (distance k s r)

theorem height_zero (k s H : ℕ) : height k s H 0 = 0 := by
  simp [height, distance_zero]

theorem height_le (k s H : ℕ) (r : Fin (k + 1)) : height k s H r ≤ H :=
  Nat.min_le_left _ _

theorem height_step (k s H : ℕ) (r : Fin (k + 1)) (a : Move) :
    height k s H r ≤ cost k s r a + height k s H (step k s r a) := by
  have h := distance_step k s r a
  simp only [height]
  omega

theorem height_neighbor (k s H : ℕ) (r : Fin (k + 1)) :
    height k s H r ≤ height k s H (r - 1) + 1 ∧
      height k s H (r - 1) ≤ height k s H r + 1 := by
  have h := height_step k s H r .backward
  have h' := height_step k s H (r - 1) .forward
  simpa [cost, step, add_comm] using And.intro h h'



def coverMap (k s H : ℕ) (p : Fin (2 * H + 2) × Fin (2 * H + 1)) : Fin (k + 1) :=
  (p.1.val * s + p.2.val : ℕ) - (H : Fin (k + 1))

theorem low_distance_covered (k s H : ℕ) (hs : k + 1 < s)
    (hs2 : s < 2 * (k + 1)) (hhalf : 3 * (k + 1) < 2 * s)
    (r : Fin (k + 1)) (hr : distance k s r ≤ H) :
    ∃ p, coverMap k s H p = r := by
  obtain ⟨p, hp, hc⟩ := distance_witness k s r
  have hl := path_length_bound k s hs hs2 hhalf r p
  have ha := chronologicalCount_le_length p
  obtain ⟨hb₁, hb₂⟩ := balance_bounds k s r p
  have hz : 0 ≤ (H : ℤ) - balance p := by omega
  have hv : ((H : ℤ) - balance p).toNat ≤ 2 * H := by omega
  let a : Fin (2 * H + 2) := ⟨chronologicalCount p, by omega⟩
  let b : Fin (2 * H + 1) := ⟨((H : ℤ) - balance p).toNat, by omega⟩
  refine ⟨(a, b), ?_⟩
  have he := endpoint_formula k s r p
  rw [hp] at he
  have hb : (b.val : Fin (k + 1)) = (H : Fin (k + 1)) - (balance p : Fin (k + 1)) := by
    have hcast : (b.val : ℤ) = (H : ℤ) - balance p := Int.toNat_of_nonneg hz
    have ht := congrArg (fun z : ℤ => (z : Fin (k + 1))) hcast
    simpa only [Int.cast_natCast, Int.cast_sub] using ht
  dsimp only [coverMap, a]
  rw [Nat.cast_add, hb]
  linear_combination he

noncomputable def lowRanks (k s H : ℕ) : Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter (fun r => distance k s r ≤ H)

noncomputable def topRanks (k s H : ℕ) : Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter (fun r => height k s H r = H)

theorem low_card_bound (k s H : ℕ) (hs : k + 1 < s)
    (hs2 : s < 2 * (k + 1)) (hhalf : 3 * (k + 1) < 2 * s) :
    (lowRanks k s H).card ≤ (2 * H + 2) * (2 * H + 1) := by
  classical
  have hsub : lowRanks k s H ⊆ Finset.univ.image (coverMap k s H) := by
    intro r hr
    obtain ⟨p, hp⟩ := low_distance_covered k s H hs hs2 hhalf r
      (by simpa only [lowRanks, Finset.mem_filter, Finset.mem_univ, true_and] using hr)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  exact (Finset.card_le_card hsub).trans (by simpa using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin (2 * H + 2) × Fin (2 * H + 1))))
      (f := coverMap k s H)))

theorem half_top (k s H : ℕ) (hs : k + 1 < s)
    (hs2 : s < 2 * (k + 1)) (hhalf : 3 * (k + 1) < 2 * s)
    (hcount : 2 * ((2 * H + 2) * (2 * H + 1)) ≤ k + 1) :
    k + 1 ≤ 2 * (topRanks k s H).card := by
  classical
  have hcover : Finset.univ ⊆ lowRanks k s H ∪ topRanks k s H := by
    intro r _
    by_cases h : distance k s r ≤ H
    · exact Finset.mem_union_left _ (by simp [lowRanks, h])
    · apply Finset.mem_union_right
      simp [topRanks, height]
      omega
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hlo := low_card_bound k s H hs hs2 hhalf
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

def cap (n : ℕ) : ℕ := Nat.sqrt n / 4

theorem cap_properties (n : ℕ) (hn : 64 ≤ n) :
    2 ≤ cap n ∧ 16 * (cap n) ^ 2 ≤ n ∧
      2 * ((2 * cap n + 2) * (2 * cap n + 1)) ≤ n := by
  have hs : 8 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hmul : 4 * cap n ≤ Nat.sqrt n := by
    dsimp [cap]
    have := Nat.div_mul_le_self (Nat.sqrt n) 4
    omega
  have hsq := Nat.sqrt_le' n
  have hcap : 2 ≤ cap n := by dsimp [cap]; omega
  have hpow : 16 * (cap n) ^ 2 ≤ n := by nlinarith
  refine ⟨hcap, hpow, ?_⟩
  have hpp : 2 * cap n ≤ (cap n) ^ 2 := by nlinarith
  nlinarith

#print axioms low_card_bound
#print axioms half_top
#print axioms cap_properties

end CollatzConjecture.RankDistanceProfiles

-- RankDistanceWords

namespace CollatzConjecture.RankDistanceProfiles

open RankLift Fin.CommRing BinaryAlphabet

noncomputable def cumulative (k s H i : ℕ) : ℕ := clock k s i + height k s H (rankAt k s i)

noncomputable def exponent (k s H i : ℕ) : ℕ := cumulative k s H (i + 1) - cumulative k s H i

noncomputable def word (k s H : ℕ) : List ℕ := List.ofFn (fun i : Fin (k + 1) => exponent k s H i.val)

theorem cumulative_zero (k s H : ℕ) : cumulative k s H 0 = 0 := by
  simp [cumulative, rankAt, height_zero, clock_zero]

theorem cumulative_total (k s H : ℕ) : cumulative k s H (k + 1) = s := by
  simp [cumulative, rankAt, height_zero, clock_total]

theorem cumulative_step_positive (k s H i : ℕ) (hs : k + 1 < s)
    (hs2 : s < 2 * (k + 1)) : cumulative k s H i < cumulative k s H (i + 1) := by
  have hh := height_step k s H (rankAt k s i) .chronological
  have hw := (wrap_bounds k s hs hs2 (rankAt k s i)).1
  simp only [cost, step, rankAt_step] at hh
  dsimp only [cumulative]
  rw [clock_step]
  omega

theorem exponent_positive (k s H i : ℕ) (hs : k + 1 < s)
    (hs2 : s < 2 * (k + 1)) : 0 < exponent k s H i := by
  exact Nat.sub_pos_of_lt (cumulative_step_positive k s H i hs hs2)

theorem word_length (k s H : ℕ) : (word k s H).length = k + 1 := by simp [word]

theorem word_get (k s H i : ℕ) (hi : i < k + 1) :
    (word k s H).getD i 0 = exponent k s H i := by
  rw [List.getD_eq_getElem _ _ (by simpa [word_length] using hi)]
  exact List.getElem_ofFn _

theorem word_positive (k s H : ℕ) (hs : k + 1 < s) (hs2 : s < 2 * (k + 1)) :
    ∀ a ∈ word k s H, 0 < a := by
  simp only [word, List.forall_mem_ofFn_iff]
  intro i
  exact exponent_positive k s H i.val hs hs2

theorem word_prefix (k s H i : ℕ) (hs : k + 1 < s) (hs2 : s < 2 * (k + 1))
    (hi : i ≤ k + 1) : ((word k s H).take i).sum = cumulative k s H i := by
  induction i with
  | zero => simp [cumulative_zero]
  | succ i ih =>
    have hi' : i < (word k s H).length := by rw [word_length]; omega
    rw [List.take_succ_eq_append_getElem hi', List.sum_append, List.sum_singleton, ih (by omega)]
    have he : (word k s H)[i] = exponent k s H i := List.getElem_ofFn _
    rw [he]
    have hlt := cumulative_step_positive k s H i hs hs2
    dsimp [exponent]
    omega

theorem word_sum (k s H : ℕ) (hs : k + 1 < s) (hs2 : s < 2 * (k + 1)) :
    (word k s H).sum = s := by
  have h := word_prefix k s H (k + 1) hs hs2 le_rfl
  rw [show (word k s H).take (k + 1) = word k s H by
    simpa only [word_length] using (List.take_length (l := word k s H))] at h
  exact h.trans (cumulative_total k s H)

theorem actual_rank_identity (k s H i : ℕ) (hs : k + 1 < s) (hs2 : s < 2 * (k + 1))
    (hi : i ≤ k + 1) :
    (k + 1) * ((word k s H).take i).sum =
      i * s + (rankAt k s i).val + (k + 1) * height k s H (rankAt k s i) := by
  rw [word_prefix k s H i hs hs2 hi, cumulative, Nat.mul_add, clock_identity]

theorem rotate_period_mul {α : Type*} (w : List α) (p : ℕ) (hp : w.rotate p = w) (t : ℕ) :
    w.rotate (t * p) = w := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, ← List.rotate_rotate, ih, hp]

theorem primitive_of_prime_length {w : List ℕ} {k s : ℕ}
    (hlen : w.length = k + 1) (hsum : w.sum = s) (hp : Nat.Prime (k + 1))
    (hs : k + 1 < s) (hs2 : s < 2 * (k + 1)) : PrimitiveRotations w := by
  classical
  by_contra hn
  obtain ⟨p, hp0, hpn, hrot⟩ := PrimitiveCycleReduction.period_of_not_primitive w hn
  have hpd : ¬(k + 1) ∣ p := by
    intro h
    have := Nat.le_of_dvd hp0 h
    omega
  have hcop : Nat.Coprime p (k + 1) := (hp.coprime_iff_not_dvd.mpr hpd).symm
  let u := ZMod.unitOfCoprime p hcop
  let t : ℕ := ((u⁻¹ : (ZMod (k + 1))ˣ) : ZMod (k + 1)).val
  have ht : ((t * p : ℕ) : ZMod (k + 1)) = 1 := by
    rw [Nat.cast_mul]
    dsimp only [t]
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime p hcop]
    exact_mod_cast Units.inv_mul u
  have hmod : (t * p) % w.length = 1 % w.length := by
    rw [hlen]
    exact congrArg ZMod.val ht
  have hrotate : w.rotate 1 = w := by
    rw [← List.rotate_mod w 1, ← hmod, List.rotate_mod]
    exact rotate_period_mul w p hrot t
  obtain ⟨a, ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp hrotate
  have hsum' : s = (k + 1) * a := by
    have he := congrArg List.sum ha
    simpa [hsum, List.sum_replicate, hlen, smul_eq_mul] using he
  have ha1 : 1 < a := by nlinarith
  nlinarith

theorem word_primitive (k s H : ℕ) (hp : Nat.Prime (k + 1))
    (hs : k + 1 < s) (hs2 : s < 2 * (k + 1)) : PrimitiveRotations (word k s H) :=
  primitive_of_prime_length (word_length k s H) (word_sum k s H hs hs2) hp hs hs2

#print axioms word_prefix
#print axioms actual_rank_identity
#print axioms word_primitive

end CollatzConjecture.RankDistanceProfiles

-- RankDistanceShapes

namespace CollatzConjecture.RankDistanceProfiles

noncomputable def shapeSum (n : ℕ) : ℕ :=
  ⌊((n : ℝ) * Real.log 3 + 1) / Real.log 2⌋₊ + 1

theorem shape_log_bounds (n : ℕ) :
    1 < (shapeSum n : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 ∧
      (shapeSum n : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 < 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx : 0 ≤ ((n : ℝ) * Real.log 3 + 1) / Real.log 2 := by positivity
  have hlo := Nat.lt_floor_add_one (((n : ℝ) * Real.log 3 + 1) / Real.log 2)
  have hhi := Nat.floor_le hx
  have hlo' := (div_lt_iff₀ hl2).mp hlo
  have hhi' := (le_div_iff₀ hl2).mp hhi
  dsimp [shapeSum]
  push_cast
  constructor
  · nlinarith
  · nlinarith [Real.log_two_lt_d9]

theorem shape_linear_bounds (n : ℕ) (hn : 67 ≤ n) :
    n < shapeSum n ∧ shapeSum n < 2 * n ∧ 3 * n < 2 * shapeSum n := by
  obtain ⟨hlo, hhi⟩ := shape_log_bounds n
  have hnl : (67 : ℝ) ≤ n := by exact_mod_cast hn
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have h2 : 0 < Real.log 2 := by linarith
  have hdiff : 0 < Real.log 3 - Real.log 2 := by linarith
  have hhalf : 0 < 2 * Real.log 3 - 3 * Real.log 2 := by linarith
  have hend : (2 : ℝ) < n * (2 * Real.log 2 - Real.log 3) := by nlinarith
  have hns : (n : ℝ) < shapeSum n := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h h2.le
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) hdiff.le]
  have hsn : (shapeSum n : ℝ) < 2 * n := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h h2.le
    nlinarith
  have hhalf' : 3 * (n : ℝ) < 2 * shapeSum n := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h h2.le
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) hhalf.le]
  exact ⟨by exact_mod_cast hns, by exact_mod_cast hsn, by exact_mod_cast hhalf'⟩

theorem shape_coprime (n : ℕ) (hn : 67 ≤ n) (hp : Nat.Prime n) :
    Nat.Coprime (shapeSum n) n := by
  obtain ⟨hlo, hhi, _⟩ := shape_linear_bounds n hn
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  rintro ⟨a, ha⟩
  have ha2 : 2 ≤ a := by nlinarith
  nlinarith

theorem shape_power_bounds (n : ℕ) :
    (3 : ℝ) ^ n < 2 ^ shapeSum n ∧ (2 : ℝ) ^ shapeSum n < 9 * 3 ^ n := by
  obtain ⟨hlo, hhi⟩ := shape_log_bounds n
  have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  constructor
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    linarith
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog9]
    linarith

theorem cap_unbounded (B : ℕ) :
    ∃ k : ℕ, Nat.Prime (k + 1) ∧ 67 ≤ k + 1 ∧ B ≤ cap (k + 1) := by
  obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes (max 67 ((4 * B) ^ 2))
  have h67 : 67 ≤ n := (le_max_left _ _).trans hn
  have hsq : (4 * B) ^ 2 ≤ n := (le_max_right _ _).trans hn
  have hsqrt : 4 * B ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
  have hcap : B ≤ cap n := by dsimp [cap]; omega
  have he : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  exact ⟨n - 1, by simpa only [he] using hp,
    by simpa only [he] using h67, by simpa only [he] using hcap⟩

#print axioms shape_log_bounds
#print axioms shape_linear_bounds
#print axioms shape_coprime
#print axioms shape_power_bounds
#print axioms cap_unbounded

end CollatzConjecture.RankDistanceProfiles

-- OneSidedRankCycles

namespace CollatzConjecture.OneSidedRankGap

open RankLift RankSign BinaryAlphabet Fin.CommRing

def phaseIndex (w : List ℕ) (hn : 0 < w.length) (i : ℕ) : Fin w.length :=
  ⟨i % w.length, Nat.mod_lt _ hn⟩

theorem phaseIndex_step (w : List ℕ) (hn : 0 < w.length) (i : ℕ) :
    finRotate w.length (phaseIndex w hn i) = phaseIndex w hn (i + 1) := by
  let : NeZero w.length := ⟨hn.ne'⟩
  apply Fin.ext
  simp [phaseIndex, finRotate_apply, Fin.val_add, Nat.add_mod]

theorem phaseExponent_get (w : List ℕ) (i : Fin w.length) :
    phaseExponent w i = w.getD i.val 0 := by
  simp only [phaseExponent, List.headD_eq_head?_getD, List.getD_eq_getElem?_getD,
    List.head?_rotate i.isLt]

noncomputable def phaseData {k : ℕ} (w : List ℕ) (hlen : w.length = k + 1)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) : CycleData k w.sum where
  state i := phaseHeight w (phaseIndex w (by omega) i)
  exponent i := w.getD i 0
  cumulative i := (w.take i).sum
  cumulative_zero := by simp
  cumulative_total := by rw [← hlen]; simp
  cumulative_step i hlt := by
    have hlt' : i < w.length := by omega
    rw [List.take_succ_eq_append_getElem hlt', List.sum_append, List.sum_singleton,
      List.getD_eq_getElem _ _ hlt']
  state_total := by
    congr 1
    apply Fin.ext
    simp [phaseIndex, ← hlen]
  state_positive i _ := phaseHeight_pos w hd _
  affine_step i hlt := by
    have hlt' : i < w.length := by omega
    have h := phaseHeight_edge w hd (phaseIndex w (by omega) i)
    rw [hi, phaseIndex_step, phaseExponent_get] at h
    simpa only [phaseIndex, Nat.mod_eq_of_lt hlt'] using h

theorem phaseData_state {k : ℕ} (w : List ℕ) (hlen : w.length = k + 1)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (i : Fin (k + 1)) :
    (phaseData w hlen hd hi).state i.val = phaseHeight w (Fin.cast hlen.symm i) := by
  change phaseHeight w (phaseIndex w _ i.val) = _
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by simpa only [hlen] using i.isLt)

theorem primitive_word_rank_gap {k d : ℕ} (w : List ℕ) (hlen : w.length = k + 1)
    (hpos : ∀ a ∈ w, 0 < a) (hprim : PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hcop : Nat.Coprime w.sum (k + 1)) (h : Fin (k + 1) → ℕ)
    (hprefix : ∀ i ≤ k + 1, (w.take i).sum = clock k w.sum i + h (rankAt k w.sum i))
    (hd0 : 0 < d) (hdk : d < k + 1) {ω Q : ℝ}
    (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) (hQ₁ : 1 ≤ Q) (hQ₄ : Q ≤ 4)
    (hratio : ∀ r, (dyadicForcing h r : ℝ) ≤ Q * (transport k d (dyadicForcing h) r : ℝ)) :
    0 < ω ^ w.sum - 3 ∧ ω ^ w.sum - 3 ≤ Q * (ω ^ d - 1) := by
  let C := phaseData w hlen hd hi
  let X : Fin (k + 1) → ℕ := fun r => C.state ((phaseRank k w.sum hcop).symm r).val
  have hXeq (r : Fin (k + 1)) : X r =
      phaseHeight w (Fin.cast hlen.symm ((phaseRank k w.sum hcop).symm r)) :=
    phaseData_state w hlen hd hi _
  have hXpos : ∀ r, 0 < X r := by intro r; rw [hXeq]; exact phaseHeight_pos w hd _
  have hXodd : ∀ r, Odd (X r) := by
    intro r
    rw [hXeq, ← Nat.not_even_iff_odd]
    exact PrimitiveCycleReduction.phaseHeight_not_even w hpos hd hi _
  have hXinj : Function.Injective X := by
    intro r q he
    rw [hXeq, hXeq] at he
    have hp := phaseHeight_injective w hd hpos hprim he
    apply (phaseRank k w.sum hcop).symm.injective
    have hv := congrArg (fun j : Fin w.length => j.val) hp
    exact Fin.ext hv
  have hh (r : Fin (k + 1)) : RankLift.height C 0 ((phaseRank k w.sum hcop).symm r).val = h r := by
    let i := (phaseRank k w.sum hcop).symm r
    have he : rankAt k w.sum i.val = r := by rw [← phaseRank_apply]; exact Equiv.apply_symm_apply _ _
    change (w.take i.val).sum + 0 - clock k w.sum i.val = h r
    rw [hprefix i.val i.isLt.le, he]
    omega
  have hF : forcing C hcop 0 = dyadicForcing h := by ext r; simp only [forcing, hh, dyadicForcing]
  have hG : liftedState C hcop 0 = dyadicState h X := by
    ext r
    simp only [liftedState, hF, dyadicState, dyadicForcing, X]
  have hrec := recurrence C hcop 0 (by
    intro i hil
    change clock k w.sum i ≤ (w.take i).sum + 0
    rw [hprefix i hil]
    omega)
  rw [hF, hG] at hrec
  exact rank_gap hcop hd0 hdk h X hXpos hXodd hXinj hrec hw hω hQ₁ hQ₄ hratio

#print axioms phaseData
#print axioms primitive_word_rank_gap

end CollatzConjecture.OneSidedRankGap

-- RankWeightLower

namespace CollatzConjecture.OneSidedRankGap

open RankLift RankSign Fin.CommRing

/-- The exact rankwise lower bound stated using equality of the actual weights. -/
theorem rank_weight_lower {k d : ℕ} (hd0 : 0 < d) (hd : d < k + 1)
    (h X : Fin (k + 1) → ℕ) (hodd : ∀ r, Odd (X r))
    (hinj : Function.Injective X) (r : Fin (k + 1)) :
    (if dyadicForcing h r = transport k d (dyadicForcing h) r then
      2 * dyadicForcing h r else min (dyadicForcing h r) (transport k d (dyadicForcing h) r)) ≤
      |PeriodicRank.shiftDifference k d (dyadicState h X) r| := by
  have hbase := rank_difference_bounds hd0 hd h X hodd hinj r
  split_ifs with heq
  · apply abs_ge_of_dvd (by dsimp [dyadicForcing]; positivity) _ hbase.1
    obtain ⟨a, ha⟩ := hodd (predecessor k d r)
    obtain ⟨b, hb⟩ := hodd r
    have haZ : (X (predecessor k d r) : ℤ) = 2 * (a : ℤ) + 1 := by omega
    have hbZ : (X r : ℤ) = 2 * (b : ℤ) + 1 := by omega
    have hj : PeriodicRank.shiftDifference k d (dyadicState h X) r =
        dyadicForcing h r * ((X (predecessor k d r) : ℤ) - X r) := by
      rw [PeriodicRank.shiftDifference_apply]
      change (2 : ℤ) ^ wrap k d r * (2 ^ h (predecessor k d r) * X (predecessor k d r)) -
        2 ^ h r * X r = _
      rw [← mul_assoc]
      change transport k d (dyadicForcing h) r * X (predecessor k d r) -
        dyadicForcing h r * X r = _
      rw [← heq]
      ring
    refine ⟨(a : ℤ) - b, ?_⟩
    rw [hj, haZ, hbZ]
    ring
  · exact hbase.2.1

#print axioms rank_weight_lower

end CollatzConjecture.OneSidedRankGap

-- RankDistanceExclusion

namespace CollatzConjecture.RankDistanceProfiles

open RankLift OneSidedRankGap BinaryAlphabet Fin.CommRing

theorem height_forcing_ratio (k s H : ℕ) (r : Fin (k + 1)) :
    (dyadicForcing (height k s H) r : ℝ) ≤
      2 * (transport k 1 (dyadicForcing (height k s H)) r : ℝ) := by
  have h := (height_neighbor k s H r).1
  have hp1 : predecessor k 1 r = r - 1 := by simp only [predecessor_apply, Nat.cast_one]
  rw [← hp1] at h
  have hp : height k s H r ≤ 1 + wrap k 1 r + height k s H (predecessor k 1 r) := by omega
  have he : dyadicForcing (height k s H) r ≤
      2 * transport k 1 (dyadicForcing (height k s H)) r := by
    calc
      _ ≤ (2 : ℤ) ^ (1 + wrap k 1 r + height k s H (predecessor k 1 r)) :=
        pow_le_pow_right₀ (by norm_num) hp
      _ = _ := by simp only [pow_add, pow_one, transport_apply, dyadicForcing]; ring
  exact_mod_cast he

theorem word_denominator_positive (k H : ℕ) (hk : 67 ≤ k + 1) :
    0 < cycleDenominator (word k (shapeSum (k + 1)) H) := by
  obtain ⟨hs, hs2, _⟩ := shape_linear_bounds (k + 1) hk
  have hp := (shape_power_bounds (k + 1)).1
  have hz : (3 : ℤ) ^ (k + 1) < 2 ^ shapeSum (k + 1) := by exact_mod_cast hp
  simpa only [cycleDenominator, word_length, word_sum k _ H hs hs2, sub_pos] using hz

theorem word_nonintegral (k H : ℕ) (hk : 67 ≤ k + 1) (hprime : Nat.Prime (k + 1)) :
    (cycleRoot (word k (shapeSum (k + 1)) H)).den ≠ 1 := by
  let s := shapeSum (k + 1)
  obtain ⟨hs, hs2, _⟩ := shape_linear_bounds (k + 1) hk
  have hsum := word_sum k s H hs hs2
  have hcop := shape_coprime (k + 1) hk hprime
  have hden := word_denominator_positive k H hk
  intro hint
  let ω : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)⁻¹
  have hn : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by positivity)
  have hω : ω ^ (k + 1) = 2 := by
    dsimp only [ω]
    rw [← Real.rpow_mul_natCast (by norm_num), inv_mul_cancel₀ hn.ne', Real.rpow_one]
  have hprefix : ∀ i ≤ k + 1, ((word k s H).take i).sum =
      clock k (word k s H).sum i + height k s H (rankAt k (word k s H).sum i) := by
    intro i hil
    rw [hsum]
    exact word_prefix k s H i hs hs2 hil
  have hgap := primitive_word_rank_gap (word k s H) (word_length k s H)
    (word_positive k s H hs hs2) (word_primitive k s H hprime hs hs2) hden hint
    (by simpa only [hsum] using hcop) (height k s H) hprefix
    (by norm_num : 0 < 1) (by omega : 1 < k + 1) hw hω
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) (height_forcing_ratio k s H)
  rw [hsum, pow_one] at hgap
  exact one_step_contradiction hw hω (shape_log_bounds (k + 1)).1 hgap.2

theorem cap_attained (k : ℕ) (hk : 67 ≤ k + 1) :
    ∃ r : Fin (k + 1), height k (shapeSum (k + 1)) (cap (k + 1)) r = cap (k + 1) := by
  classical
  obtain ⟨hs, hs2, hhalf⟩ := shape_linear_bounds (k + 1) hk
  have hcount := (cap_properties (k + 1) (by omega)).2.2
  have htop := half_top k (shapeSum (k + 1)) (cap (k + 1)) hs hs2 hhalf hcount
  have hn : (topRanks k (shapeSum (k + 1)) (cap (k + 1))).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hn
  exact ⟨r, by simpa only [topRanks, Finset.mem_filter, Finset.mem_univ, true_and] using hr⟩

theorem actual_discrepancy_large (k : ℕ) (hk : 67 ≤ k + 1) (hprime : Nat.Prime (k + 1)) :
    ∃ i < k + 1, i * shapeSum (k + 1) + (k + 1) * cap (k + 1) ≤
      (k + 1) * ((word k (shapeSum (k + 1)) (cap (k + 1))).take i).sum := by
  let s := shapeSum (k + 1)
  obtain ⟨hs, hs2, _⟩ := shape_linear_bounds (k + 1) hk
  have hcop := shape_coprime (k + 1) hk hprime
  obtain ⟨r, hr⟩ := cap_attained k hk
  obtain ⟨i, hi⟩ := (phaseRank k s hcop).surjective r
  have he : rankAt k s i.val = r := by simpa only [phaseRank_apply] using hi
  refine ⟨i.val, i.isLt, ?_⟩
  change i.val * s + (k + 1) * cap (k + 1) ≤
    (k + 1) * ((word k s (cap (k + 1))).take i.val).sum
  have hraw := actual_rank_identity k s (cap (k + 1)) i.val hs hs2 i.isLt.le
  rw [he, hr] at hraw
  omega

#print axioms height_forcing_ratio
#print axioms word_denominator_positive
#print axioms word_nonintegral
#print axioms cap_attained
#print axioms actual_discrepancy_large

end CollatzConjecture.RankDistanceProfiles

-- RankPhaseGrowth

namespace CollatzConjecture.RankDistanceProfiles

open RankLift OneSidedRankGap BinaryAlphabet Fin.CommRing

theorem predecessor_bounded_transitive (k s : ℕ) (hcop : Nat.Coprime s (k + 1))
    (r q : Fin (k + 1)) : ∃ t < k + 1, (predecessor k s)^[t] r = q := by
  obtain ⟨i, rfl⟩ := (phaseRank k s hcop).surjective r
  obtain ⟨j, rfl⟩ := (phaseRank k s hcop).surjective q
  have hrot (t : ℕ) (i : Fin (k + 1)) :
      (finRotate (k + 1))^[t] i = i + (t : Fin (k + 1)) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', ih, finRotate_apply, Nat.cast_succ, add_assoc]
  have hs : Function.Semiconj (phaseRank k s hcop) (finRotate (k + 1)) (predecessor k s) :=
    fun r => (phaseRank_rotate k s hcop r).symm
  refine ⟨(j - i).val, (j - i).isLt, (hs.iterate_right _ i).symm.trans ?_⟩
  rw [hrot, Fin.cast_val_eq_self]
  congr 1
  abel

theorem phase_growth_bound {n H : ℕ} (hn : 0 < n)
    (next : Equiv.Perm (Fin n)) (f Y X : Fin n → ℝ) {lam : ℝ}
    (hY : ∀ r, 0 < Y r) (hf : ∀ r, 0 < f r)
    (hrec : ∀ r, lam * Y (next r) = 3 * Y r + f r)
    (hreach : ∀ r q, ∃ t < n, next^[t] r = q)
    (hpow : (lam / 3) ^ n < 9)
    (hmass : (n : ℝ) * 2 ^ H ≤ 2 * ∑ r, f r)
    (hbound : ∀ r, Y r ≤ 2 * 2 ^ H * X r) :
    ∀ r, (n : ℝ) < 864 * X r := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsumY : 0 < ∑ r, Y r := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun r _ => hY r) Finset.univ_nonempty
  have hsumF : 0 < ∑ r, f r := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun r _ => hf r) Finset.univ_nonempty
  have hbal : (lam - 3) * (∑ r, Y r) = ∑ r, f r := by
    have he := Finset.sum_congr rfl (fun r (_ : r ∈ (Finset.univ : Finset (Fin n))) => hrec r)
    rw [← Finset.mul_sum, Equiv.sum_comp next Y, Finset.sum_add_distrib, ← Finset.mul_sum] at he
    linarith
  have hlam : 3 < lam := by nlinarith
  have ha : 1 < lam / 3 := by linarith
  have ha0 : 0 ≤ lam / 3 := by linarith
  have hstep (r : Fin n) : Y r ≤ (lam / 3) * Y (next r) := by
    have := hrec r
    have := hf r
    nlinarith
  have hit (t : ℕ) (r : Fin n) : Y r ≤ (lam / 3) ^ t * Y (next^[t] r) := by
    induction t generalizing r with
    | zero => simp
    | succ t ih =>
      calc
        Y r ≤ (lam / 3) * Y (next r) := hstep r
        _ ≤ (lam / 3) * ((lam / 3) ^ t * Y (next^[t] (next r))) :=
          mul_le_mul_of_nonneg_left (ih (next r)) ha0
        _ = _ := by rw [pow_succ, Function.iterate_succ_apply]; ring
  have hcompare (r q : Fin n) : Y r ≤ 9 * Y q := by
    obtain ⟨t, ht, hq⟩ := hreach r q
    calc
      Y r ≤ (lam / 3) ^ t * Y q := by simpa only [hq] using hit t r
      _ ≤ (lam / 3) ^ n * Y q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le ht.le) (hY q).le
      _ ≤ 9 * Y q := mul_le_mul_of_nonneg_right hpow.le (hY q).le
  have hgap : (n : ℝ) * (lam - 3) < 24 := by
    have hb := one_add_mul_sub_le_pow (a := lam / 3) (by linarith) n
    nlinarith
  intro q
  have hsumBound : (∑ r, Y r) ≤ 9 * n * Y q := by
    calc
      _ ≤ ∑ _r : Fin n, 9 * Y q := Finset.sum_le_sum (fun r _ => hcompare r q)
      _ = _ := by simp; ring
  have hp2 : (0 : ℝ) < 2 ^ H := by positivity
  have hmass' : (n : ℝ) * 2 ^ H ≤ 18 * n * (lam - 3) * Y q := by
    nlinarith [mul_le_mul_of_nonneg_left hsumBound (by linarith : 0 ≤ lam - 3)]
  have hmass'' : (2 : ℝ) ^ H ≤ 18 * (lam - 3) * Y q := by
    nlinarith
  have hX : 0 < X q := by nlinarith [hY q, hbound q]
  have hone : (1 : ℝ) ≤ 36 * (lam - 3) * X q := by
    have ht := mul_le_mul_of_nonneg_left (hbound q) (by linarith : 0 ≤ 18 * (lam - 3))
    nlinarith
  have ht := mul_lt_mul_of_pos_right hgap hX
  have ht' := mul_le_mul_of_nonneg_left hone hnR.le
  nlinarith

#print axioms predecessor_bounded_transitive
#print axioms phase_growth_bound

end CollatzConjecture.RankDistanceProfiles

-- RationalRankProfiles

namespace CollatzConjecture.RankDistanceProfiles

open RankLift OneSidedRankGap BinaryAlphabet Fin.CommRing

theorem cast_finRotate {m n : ℕ} (h : m = n) (i : Fin m) :
    Fin.cast h (finRotate m i) = finRotate n (Fin.cast h i) := by
  subst n
  rfl

noncomputable def rationalCore {k : ℕ} (w : List ℕ) (hlen : w.length = k + 1)
    (hcop : Nat.Coprime w.sum (k + 1)) (r : Fin (k + 1)) : ℝ :=
  (phaseRoot w (Fin.cast hlen.symm ((phaseRank k w.sum hcop).symm r)) : ℝ)

theorem rationalCore_positive {k : ℕ} (w : List ℕ) (hlen : w.length = k + 1)
    (hcop : Nat.Coprime w.sum (k + 1)) (hd : 0 < cycleDenominator w) (r : Fin (k + 1)) :
    0 < rationalCore w hlen hcop r := by
  unfold rationalCore
  exact_mod_cast phaseRoot_pos w hd (Fin.cast hlen.symm ((phaseRank k w.sum hcop).symm r))

theorem rational_rank_recurrence {k : ℕ} (w : List ℕ) (hlen : w.length = k + 1)
    (hcop : Nat.Coprime w.sum (k + 1)) (hd : 0 < cycleDenominator w)
    (h : Fin (k + 1) → ℕ)
    (hprefix : ∀ i ≤ k + 1, (w.take i).sum = clock k w.sum i + h (rankAt k w.sum i))
    (r : Fin (k + 1)) :
    (2 : ℝ) ^ wrap k w.sum r * (2 ^ h (predecessor k w.sum r) *
      rationalCore w hlen hcop (predecessor k w.sum r)) =
      3 * (2 ^ h r * rationalCore w hlen hcop r) + 2 ^ h r := by
  obtain ⟨i, rfl⟩ := (phaseRank k w.sum hcop).surjective r
  have hi : i.val < w.length := by simpa only [hlen] using i.isLt
  have hstep : (w.take (i.val + 1)).sum = (w.take i.val).sum + w.getD i.val 0 := by
    rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton,
      List.getD_eq_getElem _ _ hi]
  rw [hprefix (i.val + 1) (by omega), hprefix i.val i.isLt.le, clock_step] at hstep
  have hh : wrap k w.sum (phaseRank k w.sum hcop i) +
      h (phaseRank k w.sum hcop (finRotate (k + 1) i)) =
      w.getD i.val 0 + h (phaseRank k w.sum hcop i) := by
    rw [← phaseRank_rotate, phaseRank_apply, rankAt_step]
    omega
  have heQ := phaseRoot_edge w hd (Fin.cast hlen.symm i)
  rw [phaseExponent_get, ← cast_finRotate] at heQ
  have he : (2 : ℝ) ^ w.getD i.val 0 *
      (phaseRoot w (Fin.cast hlen.symm (finRotate (k + 1) i)) : ℝ) =
      3 * (phaseRoot w (Fin.cast hlen.symm i) : ℝ) + 1 := by exact_mod_cast heQ
  rw [phaseRank_rotate]
  simp only [rationalCore, Equiv.symm_apply_apply]
  rw [← mul_assoc, ← pow_add, hh, pow_add]
  calc
    _ = (2 : ℝ) ^ h (phaseRank k w.sum hcop i) *
        ((2 : ℝ) ^ w.getD i.val 0 * (phaseRoot w (Fin.cast hlen.symm (finRotate (k + 1) i)) : ℝ)) := by ring
    _ = _ := by rw [he]; ring

#print axioms rationalCore_positive
#print axioms rational_rank_recurrence

end CollatzConjecture.RankDistanceProfiles

-- RankDistanceFamily

namespace CollatzConjecture.RankDistanceProfiles

open RankLift OneSidedRankGap BinaryAlphabet Fin.CommRing

theorem all_phases_large (k : ℕ) (hk : 67 ≤ k + 1) (hprime : Nat.Prime (k + 1)) :
    ∀ i : Fin (word k (shapeSum (k + 1)) (cap (k + 1))).length,
      (k + 1 : ℕ) < 864 * (phaseRoot (word k (shapeSum (k + 1)) (cap (k + 1))) i : ℝ) := by
  classical
  let s := shapeSum (k + 1)
  let H := cap (k + 1)
  let w := word k s H
  have hlen : w.length = k + 1 := word_length k s H
  obtain ⟨hs, hs2, hhalf⟩ := shape_linear_bounds (k + 1) hk
  have hsum : w.sum = s := word_sum k s H hs hs2
  have hcop : Nat.Coprime w.sum (k + 1) := by rw [hsum]; exact shape_coprime _ hk hprime
  have hden : 0 < cycleDenominator w := word_denominator_positive k H hk
  let h := height k s H
  let X := rationalCore w hlen hcop
  have hX : ∀ r, 0 < X r := rationalCore_positive w hlen hcop hden
  have hprefix : ∀ i ≤ k + 1, (w.take i).sum = clock k w.sum i + h (rankAt k w.sum i) := by
    intro i hil
    rw [hsum]
    exact word_prefix k s H i hs hs2 hil
  let ω : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ)⁻¹
  have hn : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by positivity)
  have hw0 : 0 < ω := by linarith
  have hω : ω ^ (k + 1) = 2 := by
    dsimp only [ω]
    rw [← Real.rpow_mul_natCast (by norm_num), inv_mul_cancel₀ hn.ne', Real.rpow_one]
  let lam := ω ^ w.sum
  let f : Fin (k + 1) → ℝ := fun r => ω ^ r.val * 2 ^ h r
  let Y : Fin (k + 1) → ℝ := fun r => ω ^ r.val * (2 ^ h r * X r)
  have hf : ∀ r, 0 < f r := fun r => mul_pos (pow_pos hw0 _) (by positivity)
  have hY : ∀ r, 0 < Y r := fun r => mul_pos (pow_pos hw0 _) (mul_pos (by positivity) (hX r))
  have hrec (r : Fin (k + 1)) : lam * Y (predecessor k w.sum r) = 3 * Y r + f r := by
    have hr := rational_rank_recurrence w hlen hcop hden h hprefix r
    have hc := RankGap.transport_calibration k w.sum hω r
    push_cast at hc
    change ω ^ w.sum * (ω ^ (predecessor k w.sum r).val *
      (2 ^ h (predecessor k w.sum r) * X (predecessor k w.sum r))) =
      3 * (ω ^ r.val * (2 ^ h r * X r)) + ω ^ r.val * 2 ^ h r
    calc
      _ = (ω ^ r.val * 2 ^ wrap k w.sum r) *
          (2 ^ h (predecessor k w.sum r) * X (predecessor k w.sum r)) := by rw [hc]; ring
      _ = _ := by linear_combination ω ^ r.val * hr
  have hpow : (lam / 3) ^ (k + 1) < 9 := by
    have he : lam ^ (k + 1) = (2 : ℝ) ^ s := by
      dsimp only [lam]
      rw [← pow_mul, Nat.mul_comm, pow_mul, hω, hsum]
    rw [div_pow, he]
    exact (div_lt_iff₀ (by positivity)).mpr (shape_power_bounds (k + 1)).2
  have htop : k + 1 ≤ 2 * (topRanks k s H).card :=
    half_top k s H hs hs2 hhalf (cap_properties (k + 1) (by omega)).2.2
  have hmass : (k + 1 : ℕ) * (2 : ℝ) ^ H ≤ 2 * ∑ r, f r := by
    have hfTop (r : Fin (k + 1)) (hr : r ∈ topRanks k s H) : (2 : ℝ) ^ H ≤ f r := by
      have hh : h r = H := by simpa only [topRanks, Finset.mem_filter, Finset.mem_univ, true_and] using hr
      dsimp only [f]
      rw [hh]
      have hpow1 : (1 : ℝ) ≤ ω ^ r.val := one_le_pow₀ hw.le
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) H]
    have htopSum : ((topRanks k s H).card : ℝ) * 2 ^ H ≤ ∑ r, f r := by
      calc
        _ = ∑ _r ∈ topRanks k s H, (2 : ℝ) ^ H := by simp
        _ ≤ ∑ r ∈ topRanks k s H, f r := Finset.sum_le_sum hfTop
        _ ≤ ∑ r, f r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun r _ _ => (hf r).le)
    have htopR : ((k + 1 : ℕ) : ℝ) ≤ 2 * (topRanks k s H).card := by exact_mod_cast htop
    nlinarith [mul_le_mul_of_nonneg_right htopR (show (0 : ℝ) ≤ 2 ^ H by positivity)]
  have hbound (r : Fin (k + 1)) : Y r ≤ 2 * 2 ^ H * X r := by
    have hwle : ω ^ r.val ≤ 2 := by
      rw [← hω]
      exact pow_le_pow_right₀ hw.le r.isLt.le
    have hhle : (2 : ℝ) ^ h r ≤ 2 ^ H := pow_le_pow_right₀ (by norm_num) (height_le k s H r)
    dsimp only [Y]
    have ht : ω ^ r.val * (2 : ℝ) ^ h r ≤ 2 * 2 ^ H :=
      mul_le_mul hwle hhle (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right ht (hX r).le]
  have hout := phase_growth_bound (by omega : 0 < k + 1) (predecessor k w.sum)
    f Y X hY hf hrec (predecessor_bounded_transitive k w.sum hcop) hpow hmass hbound
  intro i
  let j : Fin (k + 1) := Fin.cast hlen i
  have he : Fin.cast hlen.symm j = i := by simp [j]
  have hresult := hout (phaseRank k w.sum hcop j)
  simpa only [X, rationalCore, Equiv.symm_apply_apply, he] using hresult

/-- Actual positive primitive rational cycles of unbounded discrepancy and unbounded
all-phase height, all certified nonintegral. No external logarithmic bound. -/
theorem infinite_nonintegral_family (B : ℕ) :
    ∃ k s H : ℕ, Nat.Prime (k + 1) ∧ 67 ≤ k + 1 ∧ B ≤ H ∧
      H = cap (k + 1) ∧ s = shapeSum (k + 1) ∧
      (word k s H).length = k + 1 ∧ (word k s H).sum = s ∧
      (∀ a ∈ word k s H, 0 < a) ∧ PrimitiveRotations (word k s H) ∧
      Nat.Coprime s (k + 1) ∧ 0 < cycleDenominator (word k s H) ∧
      (cycleRoot (word k s H)).den ≠ 1 ∧
      (∀ i ≤ k + 1, (k + 1) * ((word k s H).take i).sum =
        i * s + (rankAt k s i).val + (k + 1) * height k s H (rankAt k s i)) ∧
      (∃ i < k + 1, i * s + (k + 1) * B ≤ (k + 1) * ((word k s H).take i).sum) ∧
      (∀ i : Fin (word k s H).length, (B : ℝ) < (phaseRoot (word k s H) i : ℝ)) := by
  obtain ⟨k, hp, hk, hcap⟩ := cap_unbounded (864 * B + 1)
  let s := shapeSum (k + 1)
  let H := cap (k + 1)
  obtain ⟨hs, hs2, _⟩ := shape_linear_bounds (k + 1) hk
  have hB : B ≤ H := by dsimp [H]; omega
  have hsize := (cap_properties (k + 1) (by omega)).2.1
  have hperiod : 864 * B < k + 1 := by
    have : 864 * B + 1 ≤ cap (k + 1) := hcap
    nlinarith
  refine ⟨k, s, H, hp, hk, hB, rfl, rfl, word_length k s H,
    word_sum k s H hs hs2, word_positive k s H hs hs2, word_primitive k s H hp hs hs2,
    shape_coprime _ hk hp, word_denominator_positive k H hk, word_nonintegral k H hk hp,
    (fun i hil => actual_rank_identity k s H i hs hs2 hil), ?_, ?_⟩
  · obtain ⟨i, hi, hraw⟩ := actual_discrepancy_large k hk hp
    refine ⟨i, hi, ?_⟩
    have hm := Nat.mul_le_mul_left (k + 1) hB
    change i * s + (k + 1) * B ≤ (k + 1) * ((word k s H).take i).sum
    change i * s + (k + 1) * H ≤ (k + 1) * ((word k s H).take i).sum at hraw
    omega
  · intro i
    have he := all_phases_large k hk hp i
    have hb : (864 : ℝ) * B < (k + 1 : ℕ) := by exact_mod_cast hperiod
    nlinarith

#print axioms all_phases_large
#print axioms infinite_nonintegral_family

end CollatzConjecture.RankDistanceProfiles
