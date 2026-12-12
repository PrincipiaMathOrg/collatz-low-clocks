import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.TriplingAlternativeJointDiscountRank

private inductive RateTree where
  | leaf : ℕ → RateTree
  | two : RateTree → RateTree → RateTree
  | three : RateTree → RateTree → RateTree → RateTree

private def rate : RateTree → ℕ → ℕ
  | .leaf w, _ => w
  | .two x y, n => if n % 2 = 0 then rate x (n / 2) else rate y (n / 2)
  | .three x y z, n =>
    if n % 3 = 0 then rate x (n / 3)
    else if n % 3 = 1 then rate y (n / 3) else rate z (n / 3)

private def paid : RateTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf w, _, _, h, hs, p, ps, wp => decide (w*h < wp*p ∧ w*hs ≤ wp*ps)
  | .two x y, a, s, h, hs, p, ps, wp =>
    if s % 2 = 0 then
      if a % 2 = 0 then paid x (a/2) (s/2) h hs p ps wp
      else paid y (a/2) (s/2) h hs p ps wp
    else
      (if a % 2 = 0 then paid x (a/2) s h (2*hs) p (2*ps) wp
        else paid y (a/2) s h (2*hs) p (2*ps) wp) &&
      (if (a+s) % 2 = 0 then paid x ((a+s)/2) s (h+hs) (2*hs) (p+ps) (2*ps) wp
        else paid y ((a+s)/2) s (h+hs) (2*hs) (p+ps) (2*ps) wp)
  | .three x y z, a, s, h, hs, p, ps, wp =>
    if s % 3 = 0 then
      if a % 3 = 0 then paid x (a/3) (s/3) h hs p ps wp
      else if a % 3 = 1 then paid y (a/3) (s/3) h hs p ps wp
      else paid z (a/3) (s/3) h hs p ps wp
    else
      (if a % 3 = 0 then paid x (a/3) s h (3*hs) p (3*ps) wp
        else if a % 3 = 1 then paid y (a/3) s h (3*hs) p (3*ps) wp
        else paid z (a/3) s h (3*hs) p (3*ps) wp) &&
      (if (a+s) % 3 = 0 then paid x ((a+s)/3) s (h+hs) (3*hs) (p+ps) (3*ps) wp
        else if (a+s) % 3 = 1 then paid y ((a+s)/3) s (h+hs) (3*hs) (p+ps) (3*ps) wp
        else paid z ((a+s)/3) s (h+hs) (3*hs) (p+ps) (3*ps) wp) &&
      (if (a+2*s) % 3 = 0 then paid x ((a+2*s)/3) s (h+2*hs) (3*hs) (p+2*ps) (3*ps) wp
        else if (a+2*s) % 3 = 1 then paid y ((a+2*s)/3) s (h+2*hs) (3*hs) (p+2*ps) (3*ps) wp
        else paid z ((a+2*s)/3) s (h+2*hs) (3*hs) (p+2*ps) (3*ps) wp)

private theorem radix_split (a s q r m : ℕ) (hm : 0 < m) :
    (a+s*(r+m*q))%m=(a+s*r)%m ∧
    (a+s*(r+m*q))/m=(a+s*r)/m+s*q := by
  rw [show a+s*(r+m*q) = (a+s*r)+(s*q)*m by ring]
  constructor
  · simp
  · exact Nat.add_mul_div_right _ _ hm

private theorem radix_fixed (a s t m : ℕ) (hm : 0 < m) (hs : s%m=0) :
    (a+s*t)%m=a%m ∧ (a+s*t)/m=a/m+(s/m)*t := by
  have e : s = m*(s/m) := by have := Nat.mod_add_div s m; omega
  have split := radix_split a (s/m) t 0 m hm
  have ea : a+(s/m)*(m*t)=a+s*t := by
    calc a+(s/m)*(m*t) = a+(m*(s/m))*t := by ring
         _ = a+s*t := by rw [←e]
  simpa only [mul_zero,add_zero,zero_add,ea] using split

private theorem paid_sound (tree : RateTree) (a s h hs p ps wp : ℕ)
    (ok : paid tree a s h hs p ps wp = true) (t : ℕ) :
    rate tree (a+s*t) * (h+hs*t) < wp*(p+ps*t) := by
  induction tree generalizing a s h hs p ps wp t with
  | leaf w =>
    simp only [paid, decide_eq_true_eq] at ok
    simp only [rate]
    nlinarith only [ok.1, Nat.mul_le_mul_right t ok.2]
  | two x y ix iy =>
    by_cases hz : s%2=0
    · simp only [paid, ite_eq_left hz] at ok
      obtain ⟨hr,hd⟩ := radix_fixed a s t 2 (by decide) hz
      simp only [rate,hr,hd]
      split_ifs at ok ⊢ with ha
      · exact ix _ _ _ _ _ _ _ ok t
      · exact iy _ _ _ _ _ _ _ ok t
    · simp only [paid, ite_eq_right hz, Bool.and_eq_true] at ok
      rcases (show t%2=0 ∨ t%2=1 by omega) with ht | ht
      · have et : t=0+2*(t/2) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/2) 0 2 (by decide)
        simp only [rate,hr,hd,mul_zero,add_zero]
        split_ifs at ok ⊢ with ha
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.1 (t/2) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.1 (t/2) using 1 <;> ring)
      · have et : t=1+2*(t/2) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/2) 1 2 (by decide)
        simp only [rate,hr,hd,mul_one]
        split_ifs at ok ⊢ with ha
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.2 (t/2) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.2 (t/2) using 1 <;> ring)
  | three x y z ix iy iz =>
    by_cases hz : s%3=0
    · simp only [paid, ite_eq_left hz] at ok
      obtain ⟨hr,hd⟩ := radix_fixed a s t 3 (by decide) hz
      simp only [rate,hr,hd]
      split_ifs at ok ⊢ with ha hb
      · exact ix _ _ _ _ _ _ _ ok t
      · exact iy _ _ _ _ _ _ _ ok t
      · exact iz _ _ _ _ _ _ _ ok t
    · simp only [paid, ite_eq_right hz, Bool.and_eq_true] at ok
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with ht | ht | ht
      · have et : t=0+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 0 3 (by decide)
        simp only [rate,hr,hd,mul_zero,add_zero]
        split_ifs at ok ⊢ with ha hb
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.1.1 (t/3) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.1.1 (t/3) using 1 <;> ring)
          | (convert iz _ _ _ _ _ _ _ ok.1.1 (t/3) using 1 <;> ring)
      · have et : t=1+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 1 3 (by decide)
        simp only [rate,hr,hd,mul_one]
        split_ifs at ok ⊢ with ha hb
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.1.2 (t/3) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.1.2 (t/3) using 1 <;> ring)
          | (convert iz _ _ _ _ _ _ _ ok.1.2 (t/3) using 1 <;> ring)
      · have et : t=2+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 2 3 (by decide)
        simp only [rate,hr,hd,show s*2=2*s by ring]
        split_ifs at ok ⊢ with ha hb
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.2 (t/3) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.2 (t/3) using 1 <;> ring)
          | (convert iz _ _ _ _ _ _ _ ok.2 (t/3) using 1 <;> ring)
private def bounded : RateTree → ℕ → Bool
  | .leaf w, cap => decide (w ≤ cap)
  | .two x y, cap => bounded x cap && bounded y cap
  | .three x y z, cap => bounded x cap && bounded y cap && bounded z cap

private theorem rate_bounded (tree : RateTree) (cap : ℕ)
    (ok : bounded tree cap = true) (k : ℕ) : rate tree k ≤ cap := by
  induction tree generalizing k with
  | leaf w => exact of_decide_eq_true ok
  | two x y ix iy =>
    simp only [bounded, Bool.and_eq_true] at ok
    simp only [rate]
    split_ifs
    · exact ix ok.1 _
    · exact iy ok.2 _
  | three x y z ix iy iz =>
    simp only [bounded, Bool.and_eq_true] at ok
    simp only [rate]
    split_ifs
    · exact ix ok.1.1 _
    · exact iy ok.1.2 _
    · exact iz ok.2 _

private def constant : RateTree → ℕ → ℕ → ℕ → Bool
  | .leaf w, _, _, want => decide (w=want)
  | .two x y, a, s, want =>
    if s%2=0 then
      if a%2=0 then constant x (a/2) (s/2) want else constant y (a/2) (s/2) want
    else
      (if a%2=0 then constant x (a/2) s want else constant y (a/2) s want) &&
      (if (a+s)%2=0 then constant x ((a+s)/2) s want else constant y ((a+s)/2) s want)
  | .three x y z, a, s, want =>
    if s%3=0 then
      if a%3=0 then constant x (a/3) (s/3) want
      else if a%3=1 then constant y (a/3) (s/3) want else constant z (a/3) (s/3) want
    else
      (if a%3=0 then constant x (a/3) s want
        else if a%3=1 then constant y (a/3) s want else constant z (a/3) s want) &&
      (if (a+s)%3=0 then constant x ((a+s)/3) s want
        else if (a+s)%3=1 then constant y ((a+s)/3) s want else constant z ((a+s)/3) s want) &&
      (if (a+2*s)%3=0 then constant x ((a+2*s)/3) s want
        else if (a+2*s)%3=1 then constant y ((a+2*s)/3) s want else constant z ((a+2*s)/3) s want)

private theorem constant_sound (tree : RateTree) (a s want : ℕ)
    (ok : constant tree a s want = true) (t : ℕ) : rate tree (a+s*t)=want := by
  induction tree generalizing a s want t with
  | leaf w => exact of_decide_eq_true ok
  | two x y ix iy =>
    by_cases hz : s%2=0
    · simp only [constant,ite_eq_left hz] at ok
      obtain ⟨hr,hd⟩ := radix_fixed a s t 2 (by decide) hz
      simp only [rate,hr,hd]
      split_ifs at ok ⊢
      · exact ix _ _ _ ok t
      · exact iy _ _ _ ok t
    · simp only [constant,ite_eq_right hz,Bool.and_eq_true] at ok
      rcases (show t%2=0 ∨ t%2=1 by omega) with ht|ht
      · have et : t=0+2*(t/2) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/2) 0 2 (by decide)
        simp only [rate,hr,hd,mul_zero,add_zero]
        split_ifs at ok ⊢
        all_goals first | exact ix _ _ _ ok.1 _ | exact iy _ _ _ ok.1 _
      · have et : t=1+2*(t/2) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/2) 1 2 (by decide)
        simp only [rate,hr,hd,mul_one]
        split_ifs at ok ⊢
        all_goals first | exact ix _ _ _ ok.2 _ | exact iy _ _ _ ok.2 _
  | three x y z ix iy iz =>
    by_cases hz : s%3=0
    · simp only [constant,ite_eq_left hz] at ok
      obtain ⟨hr,hd⟩ := radix_fixed a s t 3 (by decide) hz
      simp only [rate,hr,hd]
      split_ifs at ok ⊢
      · exact ix _ _ _ ok t
      · exact iy _ _ _ ok t
      · exact iz _ _ _ ok t
    · simp only [constant,ite_eq_right hz,Bool.and_eq_true] at ok
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with ht|ht|ht
      · have et : t=0+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 0 3 (by decide)
        simp only [rate,hr,hd,mul_zero,add_zero]
        split_ifs at ok ⊢
        all_goals first | exact ix _ _ _ ok.1.1 _ | exact iy _ _ _ ok.1.1 _ | exact iz _ _ _ ok.1.1 _
      · have et : t=1+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 1 3 (by decide)
        simp only [rate,hr,hd,mul_one]
        split_ifs at ok ⊢
        all_goals first | exact ix _ _ _ ok.1.2 _ | exact iy _ _ _ ok.1.2 _ | exact iz _ _ _ ok.1.2 _
      · have et : t=2+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 2 3 (by decide)
        simp only [rate,hr,hd,show s*2=2*s by ring]
        split_ifs at ok ⊢
        all_goals first | exact ix _ _ _ ok.2 _ | exact iy _ _ _ ok.2 _ | exact iz _ _ _ ok.2 _

private def heightTree : ℕ → RateTree
  | 0 => .leaf 77460406272
  | n+1 => .two (heightTree n) (.leaf 1)

private theorem height_rate (n k : ℕ) :
    rate (heightTree n) k = if 2^n ∣ k then 77460406272 else 1 := by
  induction n generalizing k with
  | zero => simp [heightTree,rate]
  | succ n ih =>
    simp only [heightTree,rate]
    by_cases h : k%2=0
    · rw [ite_eq_left h, ih]
      have ek : k=2*(k/2) := by omega
      have dd : 2^(n+1) ∣ k ↔ 2^n ∣ k/2 := by
        conv_lhs => rw [ek,pow_succ,Nat.mul_comm (2^n) 2]
        exact Nat.mul_dvd_mul_iff_left (by decide : 0<2)
      simp only [dd]
    · rw [ite_eq_right h]
      have nh : ¬2^(n+1) ∣ k := by
        intro d
        have even : 2 ∣ k := (dvd_pow_self 2 (Nat.succ_ne_zero n)).trans d
        exact h (Nat.mod_eq_zero_of_dvd even)
      rw [ite_eq_right nh]

private abbrev rateLeaf := RateTree.leaf
private abbrev rateTwo := RateTree.two
private abbrev rateThree := RateTree.three
/-- Every value of a finite rate tree is bounded by its checked cap. -/
theorem rate_le_of_bounded (tree : RateTree) (cap : ℕ)
    (ok : bounded tree cap = true) (k : ℕ) : rate tree k ≤ cap :=
  rate_bounded tree cap ok k
#print axioms rate_le_of_bounded
end CollatzConjecture.TriplingAlternativeJointDiscountRank
