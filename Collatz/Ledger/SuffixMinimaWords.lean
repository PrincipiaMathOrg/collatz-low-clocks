import Collatz.Ledger.SuffixMinimaDynamics

/-! # Exact residue restrictions for repeated words of the minima map -/

namespace CollatzConjecture

private def suffixMinLetter (b : Bool) (u : ℕ) : Option ℕ :=
  if u % 2 = (if b then 1 else 0) then suffixMinStep u else none

/-- `false` selects the even branch and `true` the branch on seven modulo eight. -/
def suffixMinRead : List Bool → ℕ → Option ℕ
  | [], u => some u
  | b :: w, u => (suffixMinLetter b u).bind (suffixMinRead w)

def suffixMinBinaryCost : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 3 else 1) + suffixMinBinaryCost w

def suffixMinTernaryCost : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 2 else 1) + suffixMinTernaryCost w

private def suffixMinWordOffset : List Bool → ℕ
  | [] => 0
  | b :: w => 3^(suffixMinTernaryCost w) * (if b then 1 else 0) +
    2^(if b then 3 else 1) * suffixMinWordOffset w

private theorem suffixMinStep_of_letter {b : Bool} {u v : ℕ}
    (h : suffixMinLetter b u = some v) : suffixMinStep u = some v := by
  by_cases hpar : u % 2 = (if b then 1 else 0)
  · simpa [suffixMinLetter, hpar] using h
  · simp [suffixMinLetter, hpar] at h

/-- A finite iterate can be read as a word of exactly its clock length,
and every accepted word reads the underlying iteration. -/
theorem suffixMinIterate_eq_some_iff_read {j u v : ℕ} :
    suffixMinIterate j u = some v ↔
      ∃ w : List Bool, w.length = j ∧ suffixMinRead w u = some v := by
  induction j generalizing u v with
  | zero =>
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨w, hw, hv⟩
      have he : w = [] := List.length_eq_zero_iff.mp hw
      simpa [he, suffixMinRead, suffixMinIterate] using hv
  | succ j ih =>
    constructor
    · intro h
      cases hs : suffixMinStep u with
      | none => simp [suffixMinIterate, hs] at h
      | some a =>
        have ha : suffixMinIterate j a = some v := by
          simpa [suffixMinIterate, hs] using h
        obtain ⟨w, hw, hv⟩ := (ih (u := a) (v := v)).mp ha
        have hb : ∃ b : Bool, suffixMinLetter b u = some a := by
          by_cases he : u % 2 = 0
          · exact ⟨false, by simp [suffixMinLetter, he, hs]⟩
          · exact ⟨true, by simp [suffixMinLetter, show u % 2 = 1 by omega, hs]⟩
        obtain ⟨b, hb⟩ := hb
        exact ⟨b::w, by simp [hw], by simp [suffixMinRead, hb, hv]⟩
    · rintro ⟨w, hw, hv⟩
      cases w with
      | nil => simp at hw
      | cons b w =>
        cases hb : suffixMinLetter b u with
        | none => simp [suffixMinRead, hb] at hv
        | some a =>
          have ha : suffixMinRead w a = some v := by
            simpa [suffixMinRead, hb] using hv
          have hl : w.length = j := by simpa using hw
          have hi := (ih (u := a) (v := v)).mpr ⟨w, hl, ha⟩
          simpa [suffixMinIterate, suffixMinStep_of_letter hb] using hi

private theorem suffixMinLetter_affine {b : Bool} {u v : ℕ}
    (h : suffixMinLetter b u = some v) :
    2^(if b then 3 else 1)*v = 3^(if b then 2 else 1)*u + (if b then 1 else 0) := by
  have hpar : u % 2 = (if b then 1 else 0) := by
    by_contra hbad
    simp [suffixMinLetter, hbad] at h
  have hstep := suffixMinStep_of_letter h
  cases b with
  | false =>
    have hmod : u % 2 = 0 := by simpa using hpar
    have he : Even u := Nat.even_iff.mpr hmod
    simp [suffixMinStep, he] at hstep
    norm_num
    omega
  | true =>
    have ho : ¬Even u := by rw [Nat.even_iff]; simp at hpar; omega
    by_cases h7 : u % 8 = 7
    · simp [suffixMinStep, ho, h7] at hstep
      norm_num
      omega
    · simp [suffixMinStep, ho, h7] at hstep

private theorem suffixMinRead_affine {w : List Bool} {u v : ℕ}
    (h : suffixMinRead w u = some v) :
    2^(suffixMinBinaryCost w)*v = 3^(suffixMinTernaryCost w)*u + suffixMinWordOffset w := by
  induction w generalizing u v with
  | nil =>
    have he : u = v := Option.some.inj h
    simp [suffixMinBinaryCost, suffixMinTernaryCost, suffixMinWordOffset, he]
  | cons b w ih =>
    cases hs : suffixMinLetter b u with
    | none => simp [suffixMinRead, hs] at h
    | some a =>
      have hi : suffixMinRead w a = some v := by simpa [suffixMinRead, hs] using h
      have ha := suffixMinLetter_affine hs
      have hb := ih hi
      simp only [suffixMinBinaryCost, suffixMinTernaryCost, suffixMinWordOffset, pow_add]
      calc
        _ = 2^(if b then (3 : ℕ) else 1) * (2^(suffixMinBinaryCost w)*v) := by ring
        _ = 3^(suffixMinTernaryCost w) * (2^(if b then (3 : ℕ) else 1)*a) +
              2^(if b then (3 : ℕ) else 1)*suffixMinWordOffset w := by rw [hb]; ring
        _ = _ := by rw [ha]; ring

/-- Reading the same word forces congruence of the starting states modulo
its binary cost and of the endpoints modulo its ternary cost. -/
theorem suffixMinRead_commonWord_modEq {w : List Bool} {u u' v v' : ℕ}
    (h : suffixMinRead w u = some v) (h' : suffixMinRead w u' = some v') :
    Nat.ModEq (2^(suffixMinBinaryCost w)) u u' ∧
      Nat.ModEq (3^(suffixMinTernaryCost w)) v v' := by
  let P := (2 : ℕ)^(suffixMinBinaryCost w)
  let Q := (3 : ℕ)^(suffixMinTernaryCost w)
  let C := suffixMinWordOffset w
  have hP : P * v = Q*u + C := suffixMinRead_affine h
  have hP' : P * v' = Q*u' + C := suffixMinRead_affine h'
  have hcop : Nat.Coprime P Q := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have hu : Nat.ModEq P (Q*u + C) 0 := Nat.modEq_zero_iff_dvd.mpr ⟨v,hP.symm⟩
  have hu' : Nat.ModEq P (Q*u' + C) 0 := Nat.modEq_zero_iff_dvd.mpr ⟨v',hP'.symm⟩
  have hv : Nat.ModEq Q (P*v) C := by
    rw [hP]
    simpa only [zero_add] using (dvd_mul_right Q u).modEq_zero_nat.add (Nat.ModEq.refl C)
  have hv' : Nat.ModEq Q (P*v') C := by
    rw [hP']
    simpa only [zero_add] using (dvd_mul_right Q u').modEq_zero_nat.add (Nat.ModEq.refl C)
  exact ⟨(Nat.ModEq.add_right_cancel' C (hu.trans hu'.symm)).cancel_left_of_coprime hcop,
    (hv.trans hv'.symm).cancel_left_of_coprime hcop.symm⟩

/-- Agreement on both a past word and a future word gives their full
two-prime modulus as a divisor of the center difference. -/
theorem suffixMinRead_two_sided_dvd {past future : List Bool}
    {a a' u u' v v' : ℕ}
    (ha : suffixMinRead past a = some u) (ha' : suffixMinRead past a' = some u')
    (hv : suffixMinRead future u = some v) (hv' : suffixMinRead future u' = some v') :
    2^(suffixMinBinaryCost future)*3^(suffixMinTernaryCost past) ∣ u'-u := by
  have hcop : Nat.Coprime (2^(suffixMinBinaryCost future)) (3^(suffixMinTernaryCost past)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  exact hcop.mul_dvd_of_dvd_of_dvd (suffixMinRead_commonWord_modEq hv hv').1.dvd'
    (suffixMinRead_commonWord_modEq ha ha').2.dvd'

private theorem suffixMinRead_shiftedHeight {w : List Bool} {u v : ℕ}
    (hu : 0 < u) (h : suffixMinRead w u = some v) :
    u + w.length ≤ v ∧ 2^(suffixMinBinaryCost w)*(v+1) ≤ 3^(suffixMinTernaryCost w)*(u+1) := by
  induction w generalizing u v with
  | nil =>
    have h₀ : u = v := Option.some.inj h
    simp [suffixMinBinaryCost, suffixMinTernaryCost, h₀]
  | cons b w ih =>
    cases hs : suffixMinLetter b u with
    | none => simp [suffixMinRead, hs] at h
    | some a =>
      have hi : suffixMinRead w a = some v := by simpa [suffixMinRead, hs] using h
      have hstep := suffixMinLetter_affine hs
      have hstrict : u < a := by cases b <;> simp at hstep <;> omega
      have hlocal : 2^(if b then 3 else 1)*(a+1) ≤ 3^(if b then 2 else 1)*(u+1) := by
        cases b <;> simp at hstep ⊢ <;> omega
      obtain ⟨hgrow, htail⟩ := ih (u := a) (v := v) (by omega) hi
      constructor
      · simp only [List.length_cons]; omega
      · simp only [suffixMinBinaryCost, suffixMinTernaryCost, pow_add]
        calc
          _ = 2^(if b then (3 : ℕ) else 1)*(2^(suffixMinBinaryCost w)*(v+1)) := by ring
          _ ≤ 2^(if b then (3 : ℕ) else 1)*(3^(suffixMinTernaryCost w)*(a+1)) :=
            Nat.mul_le_mul_left _ htail
          _ = 3^(suffixMinTernaryCost w)*(2^(if b then (3 : ℕ) else 1)*(a+1)) := by ring
          _ ≤ 3^(suffixMinTernaryCost w)*(3^(if b then (2 : ℕ) else 1)*(u+1)) :=
            Nat.mul_le_mul_left _ hlocal
          _ = _ := by ring

/-- Two consecutive copies of a nonempty word force a large starting
height. This uses exact divisibility, with no distribution estimate. -/
theorem suffixMinRead_square_height {w : List Bool} {u v z : ℕ}
    (hu : 0 < u) (hw : w ≠ []) (h₁ : suffixMinRead w u = some v)
    (h₂ : suffixMinRead w v = some z) :
    2^(2*suffixMinBinaryCost w) ≤ 3^(suffixMinTernaryCost w)*(u+1) := by
  obtain ⟨hg, hb⟩ := suffixMinRead_shiftedHeight hu h₁
  have hlen : 0 < w.length := by cases w <;> simp_all
  have hmod := (suffixMinRead_commonWord_modEq h₁ h₂).1
  have hd : (2 : ℕ)^(suffixMinBinaryCost w) ≤ v-u :=
    Nat.le_of_dvd (by omega) hmod.dvd'
  have hle : (2 : ℕ)^(suffixMinBinaryCost w) ≤ v+1 := by omega
  calc
    _ = 2^(suffixMinBinaryCost w)*2^(suffixMinBinaryCost w) := by rw [two_mul, pow_add]
    _ ≤ 2^(suffixMinBinaryCost w)*(v+1) := Nat.mul_le_mul_left _ hle
    _ ≤ _ := hb

/-- The same obstruction with a prescribed prefix, measured at its original
positive start. -/
theorem suffixMinRead_square_after_prefix_height {prefixWord w : List Bool} {u x y z : ℕ}
    (hu : 0 < u) (hw : w ≠ []) (hp : suffixMinRead prefixWord u = some x)
    (h₁ : suffixMinRead w x = some y) (h₂ : suffixMinRead w y = some z) :
    2^(suffixMinBinaryCost prefixWord + 2*suffixMinBinaryCost w) ≤
      3^(suffixMinTernaryCost prefixWord + suffixMinTernaryCost w)*(u+1) := by
  obtain ⟨hg, hb⟩ := suffixMinRead_shiftedHeight hu hp
  have h := suffixMinRead_square_height (by omega) hw h₁ h₂
  calc
    _ = 2^(suffixMinBinaryCost prefixWord)*2^(2*suffixMinBinaryCost w) := by rw [pow_add]
    _ ≤ 2^(suffixMinBinaryCost prefixWord)*(3^(suffixMinTernaryCost w)*(x+1)) :=
      Nat.mul_le_mul_left _ h
    _ = 3^(suffixMinTernaryCost w)*(2^(suffixMinBinaryCost prefixWord)*(x+1)) := by ring
    _ ≤ 3^(suffixMinTernaryCost w)*(3^(suffixMinTernaryCost prefixWord)*(u+1)) :=
      Nat.mul_le_mul_left _ hb
    _ = _ := by rw [pow_add]; ring

end CollatzConjecture
