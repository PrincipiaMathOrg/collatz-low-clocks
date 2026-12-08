import Collatz.Community.Ledger.MinusEightTowerLabel

/-! # Minus-eight class of tied widths 5 and 7, heights `40 ≤ H ≤ 49`: the gate is light

`MinusEightTowerLabel.minusEightLabel_five_of_gate` pays the label `9C - 1` of
`C = 27·2^H w - 8` once `W G < W B`, with `G = 3^10·2^(H-10) w - 17` and `B = 3·2^(H+5) w - 29`.
For `40 ≤ H ≤ 49` the point `G` is light for every `TriplingRaisedWeightCompatible W`:
`G + 17 = 3^10 N` with `N = 2^(H-10) w`, `2^30 ∣ N`, `2^40 ∤ N`, `3 ∤ N`, so `G` misses every
charged class of `extendedTriplingWeight`, `G ≡ 3 mod 4` and `G ≢ 194543 mod 2^18`; hence
`W G ≤ G < B ≤ W B`. Width 7 is the same with `3^9` and `B = (2^(H+7) w - 119)/3`. -/

namespace CollatzConjecture.MinusEightTowerLight

private theorem light (g : ℕ) (h1 : g % 8192 ≠ 2031) (h2 : g % 16 ≠ 1)
    (h3 : g % 4782969 ≠ 1) (h4 : g % 4782969 ≠ 4782952)
    (h5 : g % 1099511627776 ≠ 1099511627759) (h6 : g % 1099511627776 ≠ 1099511627768)
    (h7 : g % 1099511627776 ≠ 1099511627775) (h8 : g % 1099511627776 ≠ 0) :
    extendedTriplingWeight g = g := by
  unfold extendedTriplingWeight
  split_ifs <;> omega

private theorem pow_split (a b c w K y : ℕ) (h : a + b = c) (hK : 2^a = K) (hy : 2^b*w = y) :
    2^c*w = K*y := by
  subst h; subst hK; subst hy; rw [pow_add, mul_assoc]

private theorem prod_eq {c K p q y : ℕ} (hc : c = K) (h : p*q = y) : c*p*q = K*y := by
  subst hc; subst h; exact mul_assoc _ _ _

private theorem pows10 (H w : ℕ) (hH : 40 ≤ H) :
    2^H*w = 1024*(2^(H-10)*w) ∧ 2^(H-10)*w = 262144*(2^(H-28)*w) ∧
    2^(H-10)*w = 1073741824*(2^(H-40)*w) ∧ 2^(H+5)*w = 32768*(2^(H-10)*w) ∧
    2^(H+7)*w = 131072*(2^(H-10)*w) :=
  ⟨pow_split 10 (H-10) H w 1024 _ (by omega) (by norm_num) rfl,
   pow_split 18 (H-28) (H-10) w 262144 _ (by omega) (by norm_num) rfl,
   pow_split 30 (H-40) (H-10) w 1073741824 _ (by omega) (by norm_num) rfl,
   pow_split 15 (H-10) (H+5) w 32768 _ (by omega) (by norm_num) rfl,
   pow_split 17 (H-10) (H+7) w 131072 _ (by omega) (by norm_num) rfl⟩

private theorem mul_mod_zero (c K N M : ℕ) (hM : N = K*M) : (c*N) % K = 0 := by
  subst hM
  exact (congrArg (fun x : ℕ => x % K) (Nat.mul_left_comm c K M)).trans (Nat.mul_mod_right K (c*M))

private theorem pow2_mods (x : ℕ) (hx : 0 < x) (h : x % 262144 = 0) :
    17 ≤ x ∧ (x-17) % 8192 ≠ 2031 ∧ (x-17) % 16 ≠ 1 ∧ (x-17) % 4 ≠ 1 ∧
      (x-17) % 262144 ≠ 194543 ∧ (x-17) % 32 = 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem pow3_five (N : ℕ) (hN : 0 < N) (h3 : N % 3 ≠ 0) :
    (59049*N-17) % 4782969 ≠ 1 ∧ (59049*N-17) % 4782969 ≠ 4782952 := by
  constructor <;> omega

private theorem pow3_seven (N : ℕ) (hN : 0 < N) (h3 : N % 3 ≠ 0) :
    (19683*N-17) % 4782969 ≠ 1 ∧ (19683*N-17) % 4782969 ≠ 4782952 := by
  constructor <;> omega

private theorem mod32 (g r : ℕ) (h : g % 1099511627776 = r) : g % 32 = r % 32 := by
  subst h
  exact (Nat.mod_mod_of_dvd g (by norm_num : (32:ℕ) ∣ 1099511627776)).symm

private theorem big_ne (g : ℕ) (h : g % 32 = 15) :
    g % 1099511627776 ≠ 1099511627768 ∧ g % 1099511627776 ≠ 1099511627775 ∧
      g % 1099511627776 ≠ 0 := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have t := (mod32 g _ e).symm.trans h
    exact absurd t (by norm_num)
  · have t := (mod32 g _ e).symm.trans h
    exact absurd t (by norm_num)
  · have t := (mod32 g _ e).symm.trans h
    exact absurd t (by norm_num)

private theorem mod_shift (m x r : ℕ) (hr : r + 17 = m) (hx : 17 ≤ x) (h : (x-17) % m = r) :
    m ∣ x := by
  have d := Nat.div_add_mod (x-17) m
  rewrite [h] at d
  refine ⟨(x-17)/m + 1, ?_⟩
  rewrite [Nat.mul_add, Nat.mul_one]
  generalize m*((x-17)/m) = p at d ⊢
  clear h
  omega

private theorem dvd_cancel (K a c Z T N : ℕ) (hK : 0 < K) (hT : T = K*a) (hN : N = K*Z)
    (d : T ∣ c*N) : a ∣ c*Z := by
  subst hT hN
  obtain ⟨t, ht⟩ := d
  exact ⟨t, Nat.eq_of_mul_eq_mul_left hK
    ((Nat.mul_left_comm K c Z).trans (ht.trans (Nat.mul_assoc K a t)))⟩

private theorem dvd_five (Z : ℕ) (d : 1024 ∣ 59049*Z) : Z % 1024 = 0 := by omega

private theorem dvd_seven (Z : ℕ) (d : 1024 ∣ 19683*Z) : Z % 1024 = 0 := by omega

private theorem lt_five (N : ℕ) (hN : 0 < N) : 59049*N - 17 < 3*(32768*N) - 29 := by omega

private theorem lt_seven (N : ℕ) (hN : 0 < N) : 19683*N - 17 < (131072*N - 119)/3 := by omega

private theorem phase_five (T N : ℕ) (hT : T = 1024*N) (ph : T % 3 = 2) : N % 3 ≠ 0 := by omega

private theorem phase_seven (T N : ℕ) (hT : T = 1024*N) (ph : T % 27 = 25) : N % 3 ≠ 0 := by
  omega

private theorem light_five (G0 B0 N M Z : ℕ) (hG : G0 = 59049*N) (hB : B0 = 3*(32768*N))
    (hN : 0 < N) (hM : N = 262144*M) (h3 : N % 3 ≠ 0) (hZ : N = 1073741824*Z)
    (h1024 : Z % 1024 ≠ 0) :
    extendedTriplingWeight (G0-17) = G0-17 ∧ (G0-17) % 4 ≠ 1 ∧
      (G0-17) % 262144 ≠ 194543 ∧ G0-17 < B0-29 := by
  subst hG hB
  have hx : (59049*N) % 262144 = 0 := mul_mod_zero 59049 262144 N M hM
  have hx0 : 0 < 59049*N := Nat.mul_pos (by norm_num) hN
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := pow2_mods _ hx0 hx
  obtain ⟨q1, q2⟩ := pow3_five N hN h3
  obtain ⟨b1, b2, b3⟩ := big_ne _ p5
  have b0 : (59049*N-17) % 1099511627776 ≠ 1099511627759 := fun e =>
    h1024 (dvd_five Z (dvd_cancel 1073741824 1024 59049 Z 1099511627776 N (by norm_num)
      (by norm_num) hZ (mod_shift 1099511627776 (59049*N) 1099511627759 (by norm_num) p0 e)))
  exact ⟨light _ p1 p2 q1 q2 b0 b1 b2 b3, p3, p4, lt_five N hN⟩

private theorem light_seven (G0 B0 N M Z : ℕ) (hG : G0 = 19683*N) (hB : B0 = 131072*N)
    (hN : 0 < N) (hM : N = 262144*M) (h3 : N % 3 ≠ 0) (hZ : N = 1073741824*Z)
    (h1024 : Z % 1024 ≠ 0) :
    extendedTriplingWeight (G0-17) = G0-17 ∧ (G0-17) % 4 ≠ 1 ∧
      (G0-17) % 262144 ≠ 194543 ∧ G0-17 < (B0-119)/3 := by
  subst hG hB
  have hx : (19683*N) % 262144 = 0 := mul_mod_zero 19683 262144 N M hM
  have hx0 : 0 < 19683*N := Nat.mul_pos (by norm_num) hN
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := pow2_mods _ hx0 hx
  obtain ⟨q1, q2⟩ := pow3_seven N hN h3
  obtain ⟨b1, b2, b3⟩ := big_ne _ p5
  have b0 : (19683*N-17) % 1099511627776 ≠ 1099511627759 := fun e =>
    h1024 (dvd_seven Z (dvd_cancel 1073741824 1024 19683 Z 1099511627776 N (by norm_num)
      (by norm_num) hZ (mod_shift 1099511627776 (19683*N) 1099511627759 (by norm_num) p0 e)))
  exact ⟨light _ p1 p2 q1 q2 b0 b1 b2 b3, p3, p4, lt_seven N hN⟩

/-- `2^(H-40) w` is not divisible by `1024` when `H ≤ 49` and `w` is odd. -/
private theorem not_dvd_1024 (H w : ℕ) (hH : 40 ≤ H) (hH' : H ≤ 49) (ow : Odd w) :
    (2^(H-40)*w) % 1024 ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ : ∃ m, 2^(H-40)*w = 1024*m := ⟨(2^(H-40)*w)/1024, by omega⟩
  have h512 : 2^(49-H)*(2^(H-40)*w) = 512*w := by
    rw [← mul_assoc, ← pow_add, show 49-H+(H-40) = 9 by omega] <;> norm_num
  rw [hm, show 2^(49-H)*(1024*m) = 1024*(2^(49-H)*m) by ring] at h512
  generalize 2^(49-H)*m = t at h512
  obtain ⟨j, hj⟩ := ow
  omega

/-- Width 5, minus-eight class, `40 ≤ H ≤ 49`: the gate is light for every compatible `W`. -/
theorem minusEightLabel_five {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (H w : ℕ) (hH : 40 ≤ H) (hH' : H ≤ 49) (ow : Odd w) (phase : (2^H*w) % 3 = 2)
    (below : TriplingAgreementBelowWith W P (3*2^(H+5)*w-29)) :
    P (9*(27*2^H*w-8)-1) ↔ P 1 := by
  obtain ⟨eT, eM, eZ, e5, -⟩ := pows10 H w hH
  have hN : 0 < 2^(H-10)*w := Nat.mul_pos (pow_pos (by norm_num) _) ow.pos
  have g1 : 3^10*2^(H-10)*w = 59049*(2^(H-10)*w) := prod_eq (by norm_num) rfl
  have g5 : 3*2^(H+5)*w = 3*(32768*(2^(H-10)*w)) := prod_eq rfl e5
  obtain ⟨l1, l2, l3, l4⟩ := light_five _ _ _ _ _ g1 g5 hN eM (phase_five _ _ eT phase) eZ
    (not_dvd_1024 H w hH hH' ow)
  have hWg : W (3^10*2^(H-10)*w-17) ≤ 3^10*2^(H-10)*w-17 := hw.2.2 _ l1 (Or.inl l2) l3
  have hWb : 3*2^(H+5)*w-29 ≤ W (3*2^(H+5)*w-29) :=
    (extendedTriplingWeight_ge _).trans (hw.1 _)
  exact MinusEightTowerLabel.minusEightLabel_five_of_gate hp hw H w hH ow phase
    (lt_of_le_of_lt hWg (lt_of_lt_of_le l4 hWb)) below

/-- Width 7, minus-eight class, `40 ≤ H ≤ 49`: the gate is light for every compatible `W`. -/
theorem minusEightLabel_seven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (H w : ℕ) (hH : 40 ≤ H) (hH' : H ≤ 49) (ow : Odd w) (phase : (2^H*w) % 27 = 25)
    (below : TriplingAgreementBelowWith W P ((2^(H+7)*w-119)/3)) :
    P (3*(9*2^H*w-8)-1) ↔ P 1 := by
  obtain ⟨eT, eM, eZ, -, e7⟩ := pows10 H w hH
  have hN : 0 < 2^(H-10)*w := Nat.mul_pos (pow_pos (by norm_num) _) ow.pos
  have g1 : 3^9*2^(H-10)*w = 19683*(2^(H-10)*w) := prod_eq (by norm_num) rfl
  obtain ⟨l1, l2, l3, l4⟩ := light_seven _ _ _ _ _ g1 e7 hN eM (phase_seven _ _ eT phase) eZ
    (not_dvd_1024 H w hH hH' ow)
  have hWg : W (3^9*2^(H-10)*w-17) ≤ 3^9*2^(H-10)*w-17 := hw.2.2 _ l1 (Or.inl l2) l3
  have hWb : (2^(H+7)*w-119)/3 ≤ W ((2^(H+7)*w-119)/3) :=
    (extendedTriplingWeight_ge _).trans (hw.1 _)
  exact MinusEightTowerLabel.minusEightLabel_seven_of_gate hp hw H w hH ow phase
    (lt_of_le_of_lt hWg (lt_of_lt_of_le l4 hWb)) below

end CollatzConjecture.MinusEightTowerLight

#print axioms CollatzConjecture.MinusEightTowerLight.minusEightLabel_five
#print axioms CollatzConjecture.MinusEightTowerLight.minusEightLabel_seven
