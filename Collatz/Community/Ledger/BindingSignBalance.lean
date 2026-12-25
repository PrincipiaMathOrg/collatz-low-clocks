import Mathlib.Tactic

set_option maxRecDepth 10000

/-!
# Binding sign-balance / N(rho) / joint wedge / N(R) / gap-L1 SplitMu510

Abstract exact-rational finite algebra: c(s,A)=25A-(549/100)s,
s=8..25, A=0..s, R=1049/40, binding |c|<=R, 38 values C sorted,
centres p_j=(C[2j]+C[2j+1])/2. All stated values exact-verified in
Python Fractions before drafting. No Collatz identification;
persistence/Gamma/coverage not established.
-/

namespace BindingSignBalance

@[reducible] def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

@[reducible] def allPairs : List (ℕ × ℕ) :=
  (List.range 18).flatMap fun i =>
    let s := i + 8
    (List.range (s + 1)).map fun A => (s, A)

@[reducible] def bindingPairs : List (ℕ × ℕ) :=
  allPairs.filter fun p => |c100 p| ≤ 2622

@[reducible] def sortedPairs : List (ℕ × ℕ) :=
  [(9, 1), (18, 3), (13, 2), (22, 4), (8, 1), (17, 3), (12, 2), (21, 4), (16, 3), (25, 5), (11, 2), (20, 4), (15, 3), (24, 5), (10, 2), (19, 4), (14, 3), (23, 5), (9, 2), (18, 4), (13, 3), (22, 5), (8, 2), (17, 4), (12, 3), (21, 5), (16, 4), (25, 6), (11, 3), (20, 5), (15, 4), (24, 6), (10, 3), (19, 5), (14, 4), (23, 6), (9, 3), (18, 5)]

theorem bindingPairs_perm : bindingPairs.Perm sortedPairs := by decide
theorem binding_length : bindingPairs.length = 38 := by decide

@[reducible] def sortedC : List ℚ :=
  [(-2441/100 : ℚ), (-1191/50 : ℚ), (-2137/100 : ℚ), (-1039/50 : ℚ), (-473/25 : ℚ), (-1833/100 : ℚ), (-397/25 : ℚ), (-1529/100 : ℚ), (-321/25 : ℚ), (-49/4 : ℚ), (-1039/100 : ℚ), (-49/5 : ℚ), (-147/20 : ℚ), (-169/25 : ℚ), (-49/10 : ℚ), (-431/100 : ℚ), (-93/50 : ℚ), (-127/100 : ℚ), (59/100 : ℚ), (59/50 : ℚ), (363/100 : ℚ), (211/50 : ℚ), (152/25 : ℚ), (667/100 : ℚ), (228/25 : ℚ), (971/100 : ℚ), (304/25 : ℚ), (51/4 : ℚ), (1461/100 : ℚ), (76/5 : ℚ), (353/20 : ℚ), (456/25 : ℚ), (201/10 : ℚ), (2069/100 : ℚ), (1157/50 : ℚ), (2373/100 : ℚ), (2559/100 : ℚ), (1309/50 : ℚ)]

theorem sortedC_eq : sortedPairs.map (fun p => (c100 p : ℚ) / 100) = sortedC := by
  norm_num [sortedPairs, sortedC, c100]
theorem sortedC_length : sortedC.length = 38 := by norm_num [sortedC]
theorem sign_counts_C :
    (sortedC.filter fun x => 0 < x).length = 20 ∧
    (sortedC.filter fun x => x < 0).length = 18 := by
  norm_num [sortedC]

@[reducible] def centres : List ℚ :=
  [(-4823/200 : ℚ), (-843/40 : ℚ), (-149/8 : ℚ), (-3117/200 : ℚ), (-2509/200 : ℚ), (-2019/200 : ℚ), (-1411/200 : ℚ), (-921/200 : ℚ), (-313/200 : ℚ), (177/200 : ℚ), (157/40 : ℚ), (51/8 : ℚ), (1883/200 : ℚ), (2491/200 : ℚ), (2981/200 : ℚ), (3589/200 : ℚ), (4079/200 : ℚ), (4687/200 : ℚ), (5177/200 : ℚ)]

theorem centres_length : centres.length = 19 := by norm_num [centres]
theorem sign_counts_centres :
    (centres.filter fun x => 0 < x).length = 10 ∧
    (centres.filter fun x => x < 0).length = 9 := by
  norm_num [centres]
theorem centre_shift : ∀ j : ℕ, j ≤ 9 →
    centres[j + 9]! - centres[j]! = 25 := by
  intro j hj
  interval_cases j <;> norm_num [centres]
theorem gap_L1 :
    (centres.map fun x => |x|).sum = 50177 / 200 ∧
    (sortedC.map fun x => |x|).sum = 50177 / 100 := by
  norm_num [centres, sortedC]

@[reducible] def centreGaps : List ℚ :=
  [(76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ)]

@[reducible] def centres200 : List ℤ :=
  [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]
theorem centres200_eq : centres = centres200.map (fun x => (x : ℚ) / 200) := by
  norm_num [centres, centres200]
theorem centreGaps200_eq :
    (List.range 18).map (fun j => centres200[j+1]! - centres200[j]!) =
      [608, 490, 608, 608, 490, 608, 490, 608, 490, 608, 490, 608, 608, 490, 608, 490, 608, 490] := by
  decide
theorem centre_gap_counts :
    (centreGaps.filter fun x => x = 76/25).length = 10 ∧
    (centreGaps.filter fun x => x = 49/20).length = 8 := by
  norm_num [centreGaps]

@[reducible] def cGaps : List ℚ :=
  [(59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ)]

@[reducible] def sortedC100 : List ℤ :=
  [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]
theorem sortedC100_eq : sortedC = sortedC100.map (fun x => (x : ℚ) / 100) := by
  norm_num [sortedC, sortedC100]
theorem cGaps100_eq :
    (List.range 37).map (fun j => sortedC100[j+1]! - sortedC100[j]!) =
      [59, 245, 59, 186, 59, 245, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59] := by
  decide
theorem c_gap_counts :
    (cGaps.filter fun x => x = 59/100).length = 19 ∧
    (cGaps.filter fun x => x = 49/20).length = 10 ∧
    (cGaps.filter fun x => x = 93/50).length = 8 := by
  norm_num [cGaps]

/-- Centre j as a function of rho: 25*(A1+A2)/2 - rho*(s1+s2)/2. -/
@[reducible] def centreRho (j : ℕ) (rho : ℚ) : ℚ :=
  match j with
  | 0 => 100/2 - rho * 27/2
  | 1 => 150/2 - rho * 35/2
  | 2 => 100/2 - rho * 25/2
  | 3 => 150/2 - rho * 33/2
  | 4 => 200/2 - rho * 41/2
  | 5 => 150/2 - rho * 31/2
  | 6 => 200/2 - rho * 39/2
  | 7 => 150/2 - rho * 29/2
  | 8 => 200/2 - rho * 37/2
  | 9 => 150/2 - rho * 27/2
  | 10 => 200/2 - rho * 35/2
  | 11 => 150/2 - rho * 25/2
  | 12 => 200/2 - rho * 33/2
  | 13 => 250/2 - rho * 41/2
  | 14 => 200/2 - rho * 31/2
  | 15 => 250/2 - rho * 39/2
  | 16 => 200/2 - rho * 29/2
  | 17 => 250/2 - rho * 37/2
  | 18 => 200/2 - rho * 27/2
  | _ => 0

theorem centre_sign_pattern_iff (rho : ℚ) :
    (∀ j : ℕ, j < 19 → (0 < centreRho j rho ↔ 0 < centreRho j (549/100)) ∧
      (centreRho j rho < 0 ↔ centreRho j (549/100) < 0)) ↔
    200/37 < rho ∧ rho < 50/9 := by
  constructor
  · intro h
    have h8 := (h 8 (by norm_num)).2
    have h9 := (h 9 (by norm_num)).1
    norm_num [centreRho] at h8 h9
    constructor <;> linarith
  · intro h j hj
    interval_cases j <;> norm_num [centreRho] <;> constructor <;> linarith [h.1, h.2]

/-- Binding value i (sorted order) as a function of rho. -/
@[reducible] def cRho (i : ℕ) (rho : ℚ) : ℚ :=
  match i with
  | 0 => 25 - rho * 9
  | 1 => 75 - rho * 18
  | 2 => 50 - rho * 13
  | 3 => 100 - rho * 22
  | 4 => 25 - rho * 8
  | 5 => 75 - rho * 17
  | 6 => 50 - rho * 12
  | 7 => 100 - rho * 21
  | 8 => 75 - rho * 16
  | 9 => 125 - rho * 25
  | 10 => 50 - rho * 11
  | 11 => 100 - rho * 20
  | 12 => 75 - rho * 15
  | 13 => 125 - rho * 24
  | 14 => 50 - rho * 10
  | 15 => 100 - rho * 19
  | 16 => 75 - rho * 14
  | 17 => 125 - rho * 23
  | 18 => 50 - rho * 9
  | 19 => 100 - rho * 18
  | 20 => 75 - rho * 13
  | 21 => 125 - rho * 22
  | 22 => 50 - rho * 8
  | 23 => 100 - rho * 17
  | 24 => 75 - rho * 12
  | 25 => 125 - rho * 21
  | 26 => 100 - rho * 16
  | 27 => 150 - rho * 25
  | 28 => 75 - rho * 11
  | 29 => 125 - rho * 20
  | 30 => 100 - rho * 15
  | 31 => 150 - rho * 24
  | 32 => 75 - rho * 10
  | 33 => 125 - rho * 19
  | 34 => 100 - rho * 14
  | 35 => 150 - rho * 23
  | 36 => 75 - rho * 9
  | 37 => 125 - rho * 18
  | _ => 0

theorem c_sign_pattern_iff (rho : ℚ) :
    (∀ i : ℕ, i < 38 → (0 < cRho i rho ↔ 0 < cRho i (549/100)) ∧
      (cRho i rho < 0 ↔ cRho i (549/100) < 0)) ↔
    125/23 < rho ∧ rho < 50/9 := by
  constructor
  · intro h
    have h17 := (h 17 (by norm_num)).2
    have h18 := (h 18 (by norm_num)).1
    norm_num [cRho] at h17 h18
    constructor <;> linarith
  · intro h i hi
    interval_cases i <;> norm_num [cRho] <;> constructor <;> linarith [h.1, h.2]



@[reducible] def allFinset : Finset (ℕ × ℕ) :=
  (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 25).filter fun p => p.2 ≤ p.1

@[reducible] def Nrho (rho : ℚ) : ℕ :=
  (allFinset.filter fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40).card

theorem Nrho_reduced (rho : ℚ) (h1 : 4049/760 ≤ rho) (h2 : rho ≤ 459/80) :
    Nrho rho =
      ((Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40).card := by
  unfold Nrho allFinset
  congr 1
  ext p
  obtain ⟨s, A⟩ := p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨hs1, hs2⟩, -⟩, -⟩, hle⟩
    refine ⟨⟨⟨hs1, hs2⟩, ⟨Nat.zero_le A, ?_⟩⟩, hle⟩
    by_contra hA
    push Not at hA
    have hA8 : (8 : ℚ) ≤ A := by exact_mod_cast hA
    have hs25 : (s : ℚ) ≤ 25 := by exact_mod_cast hs2
    rw [abs_le] at hle
    nlinarith [hle.2]
  · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
    exact ⟨⟨⟨⟨hs1, hs2⟩, ⟨Nat.zero_le A, by omega⟩⟩, by omega⟩, hle⟩


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_0 (rho : ℚ) (h1 : (4049/760 : ℚ) < rho)
    (h2 : rho < (4951/920 : ℚ)) : Nrho rho = 37 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 2), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 4), (23, 5), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_1 (rho : ℚ) (h1 : (4951/920 : ℚ) < rho)
    (h2 : rho < (1951/360 : ℚ)) : Nrho rho = 38 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 2), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 4), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_2 (rho : ℚ) (h1 : (1951/360 : ℚ) < rho)
    (h2 : rho < (3049/560 : ℚ)) : Nrho rho = 39 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 2), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 4), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_3 (rho : ℚ) (h1 : (3049/560 : ℚ) < rho)
    (h2 : rho < (439/80 : ℚ)) : Nrho rho = 38 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 4), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_4 (rho : ℚ) (h1 : (439/80 : ℚ) < rho)
    (h2 : rho < (5049/920 : ℚ)) : Nrho rho = 39 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 4), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_5 (rho : ℚ) (h1 : (5049/920 : ℚ) < rho)
    (h2 : rho < (4049/720 : ℚ)) : Nrho rho = 38 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_6 (rho : ℚ) (h1 : (4049/720 : ℚ) < rho)
    (h2 : rho < (4951/880 : ℚ)) : Nrho rho = 37 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_7 (rho : ℚ) (h1 : (4951/880 : ℚ) < rho)
    (h2 : rho < (227/40 : ℚ)) : Nrho rho = 38 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (22, 6), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_8 (rho : ℚ) (h1 : (227/40 : ℚ) < rho)
    (h2 : rho < (683/120 : ℚ)) : Nrho rho = 39 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (13, 4), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (22, 6), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


set_option maxHeartbeats 6400000 in
theorem Nrho_interval_9 (rho : ℚ) (h1 : (683/120 : ℚ) < rho)
    (h2 : rho < (459/80 : ℚ)) : Nrho rho = 38 := by
  rw [Nrho_reduced rho (by linarith) (by linarith)]
  have hset : (Finset.Icc (8 : ℕ) 25 ×ˢ Finset.Icc (0 : ℕ) 7).filter
        (fun p => |25 * (p.2 : ℚ) - rho * p.1| ≤ 1049/40) =
      ([(8, 1), (8, 2), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (13, 4), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (22, 6), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] : List (ℕ × ℕ)).toFinset := by
    ext ⟨s, A⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hs1, hs2⟩, ⟨-, hA7⟩⟩, hle⟩
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      interval_cases s <;> interval_cases A <;>
        norm_num at hle1 hle2 ⊢ <;> linarith
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | contradiction | (norm_num; rw [abs_le]; constructor <;> linarith)
  rw [hset]
  decide


theorem Nrho_profile :
    ∀ rho : ℚ, (4049/760 < rho ∧ rho < 4951/920 → Nrho rho = 37) ∧
      (4951/920 < rho ∧ rho < 1951/360 → Nrho rho = 38) ∧
      (1951/360 < rho ∧ rho < 3049/560 → Nrho rho = 39) ∧
      (3049/560 < rho ∧ rho < 439/80 → Nrho rho = 38) ∧
      (439/80 < rho ∧ rho < 5049/920 → Nrho rho = 39) ∧
      (5049/920 < rho ∧ rho < 4049/720 → Nrho rho = 38) ∧
      (4049/720 < rho ∧ rho < 4951/880 → Nrho rho = 37) ∧
      (4951/880 < rho ∧ rho < 227/40 → Nrho rho = 38) ∧
      (227/40 < rho ∧ rho < 683/120 → Nrho rho = 39) ∧
      (683/120 < rho ∧ rho < 459/80 → Nrho rho = 38) := by
  intro rho
  refine ⟨fun h => Nrho_interval_0 rho h.1 h.2, fun h => Nrho_interval_1 rho h.1 h.2,
    fun h => Nrho_interval_2 rho h.1 h.2, fun h => Nrho_interval_3 rho h.1 h.2,
    fun h => Nrho_interval_4 rho h.1 h.2, fun h => Nrho_interval_5 rho h.1 h.2,
    fun h => Nrho_interval_6 rho h.1 h.2, fun h => Nrho_interval_7 rho h.1 h.2,
    fun h => Nrho_interval_8 rho h.1 h.2, fun h => Nrho_interval_9 rho h.1 h.2⟩

/-- Joint wedge at rho0: R_lo = 1309/50 (max inside, at (18,5)),
R_hi = 2627/100 (min outside, at (23,4)); integer-scaled by 100. -/
theorem wedge_rho0 :
    (∀ p ∈ bindingPairs, |c100 p| ≤ 2618) ∧ |c100 (18, 5)| = 2618 ∧
    (∀ p ∈ allPairs, p ∉ bindingPairs → 2627 ≤ |c100 p|) ∧
    |c100 (23, 4)| = 2627 ∧
    ((2618 : ℚ) / 100 = 1309/50) ∧ ((2627 : ℚ) / 100 = 2627/100) := by
  refine ⟨?_, by decide, ?_, by decide, by norm_num, by norm_num⟩ <;> decide

/-- Pinch at rho = 225/41: |41*c| = |1025A - 225s| ≤ 1075 on the
binding set and ≥ 1075 outside, equality at (18,5) and (23,4);
R_lo = R_hi = 1075/41. -/
theorem wedge_pinch :
    (∀ p ∈ bindingPairs, |1025 * (p.2 : ℤ) - 225 * p.1| ≤ 1075) ∧
    (∀ p ∈ allPairs, p ∉ bindingPairs → 1075 ≤ |1025 * (p.2 : ℤ) - 225 * p.1|) ∧
    |1025 * (5 : ℤ) - 225 * 18| = 1075 ∧
    |1025 * (4 : ℤ) - 225 * 23| = 1075 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> decide

/-- N(R) thresholds at rho0, integer-scaled by 100: counts at
R = 1309/50, 2627/100, 1343/50, 2863/100. -/
theorem NR_thresholds :
    (allPairs.filter fun p => |c100 p| ≤ 2618).length = 38 ∧
    (allPairs.filter fun p => |c100 p| ≤ 2626).length = 38 ∧
    (allPairs.filter fun p => |c100 p| ≤ 2627).length = 39 ∧
    (allPairs.filter fun p => |c100 p| ≤ 2685).length = 39 ∧
    (allPairs.filter fun p => |c100 p| ≤ 2686).length = 40 ∧
    (allPairs.filter fun p => |c100 p| ≤ 2862).length = 40 ∧
    (allPairs.filter fun p => |c100 p| ≤ 2863).length = 41 ∧
    |c100 (23, 4)| = 2627 ∧ |c100 (14, 2)| = 2686 ∧
    |c100 (13, 4)| = 2863 ∧ |c100 (18, 5)| = 2618 := by
  decide

end BindingSignBalance
