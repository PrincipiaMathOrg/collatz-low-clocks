import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.PairedFloor
local notation "T" => shortcutStep

/-- Replacing the ternary factors of n+1 with binary factors gives an
    actual shortcut predecessor, preserving every invariant predicate. -/
theorem cofactor_label {Bad : ℕ → Prop} (stable : ∀ t, Bad t ↔ Bad (T t))
    {n i j y : ℕ} (eqn : n+1=2^i*3^j*y) : Bad (2^(i+j)*y-1) ↔ Bad n := by
  have lab := shortcutLabel_two_pow_mul_sub_one stable j (2^i*y)
  have left : 2^(i+j)*y=2^j*(2^i*y) := by rw [pow_add]; ring
  have right : 3^j*(2^i*y)=n+1 := by rw [eqn]; ring
  simpa only [left,right,Nat.add_sub_cancel] using lab

/-- A nonempty positive invariant class excluding one has a least cofactor
    coprime to six and a least total height there. Both extreme tower
    endpoints belong to the class, and the least height is at least two. -/
theorem exists_cofactor_floor {Bad : ℕ → Prop} (stable : ∀ n, Bad n ↔ Bad (T n))
    {a : ℕ} (positive : 0< a) (bad_a : Bad a) (one : ¬Bad 1) :
    ∃ Z h : ℕ, 0< Z ∧ ¬2∣Z ∧ ¬3∣Z ∧ 2≤ h ∧ Bad (2^h*Z-1) ∧ 0<2^h*Z-1 ∧
      Bad (3^h*Z-1) ∧ ∀ n i j y : ℕ, 0< n → Bad n → n+1=2^i*3^j*y →
        Z≤ y ∧ (Z=y → h≤ i+j) := by
  classical
  let seen (z q : ℕ) := ∃ n i j : ℕ, 0< n ∧ Bad n ∧ n+1=2^i*3^j*z ∧ i+j=q
  have existsZ : ∃ z q : ℕ, seen z q := ⟨a+1,0,a,0,0,positive,bad_a,by simp,rfl⟩
  let Z := Nat.find existsZ
  have existsH : ∃ q : ℕ, seen Z q := Nat.find_spec existsZ
  let h := Nat.find existsH
  obtain ⟨n,i,j,hn,bn,ne,ij⟩ := (show seen Z h from Nat.find_spec existsH)
  have minC (v r s y : ℕ) (hv : 0< v) (bv : Bad v) (ve : v+1=2^r*3^s*y) :
      Z≤ y ∧ (Z=y → h≤ r+s) := by
    have here : seen y (r+s) := ⟨v,r,s,hv,bv,ve,rfl⟩
    refine ⟨Nat.find_min' existsZ ⟨_,here⟩,?_⟩
    intro equal
    exact Nat.find_min' existsH (equal ▸ here)
  have zp : 0< Z := by
    by_contra! zero
    rw [show Z=0 by omega,mul_zero] at ne
    omega
  have z2 : ¬2∣Z := by
    rintro ⟨k,ek⟩
    have eqn : n+1=2^(i+1)*3^j*k := by rw [ne,ek,pow_succ]; ring
    have b := (minC n (i+1) j k hn bn eqn).1
    omega
  have z3 : ¬3∣Z := by
    rintro ⟨k,ek⟩
    have eqn : n+1=2^i*3^(j+1)*k := by rw [ne,ek,pow_succ]; ring
    have b := (minC n i (j+1) k hn bn eqn).1
    omega
  have bin : Bad (2^h*Z-1) := by
    rw [←ij]
    exact (cofactor_label stable ne).mpr bn
  have tern := (shortcutLabel_two_pow_mul_sub_one stable h Z).mp bin
  have bp : 0<2^h*Z-1 := by
    by_contra! small
    have lp : 0<(2:ℕ)^h := by positivity
    have le := Nat.le_mul_of_pos_right ((2:ℕ)^h) zp
    have onepow : (2:ℕ)^h=1 := by omega
    have hz : h=0 := Nat.pow_right_injective (by decide : 2≤2)
      (show (2:ℕ)^h=2^0 from onepow)
    have ii : i=0 := by omega
    have jj : j=0 := by omega
    simp [hz] at small
    simp [ii,jj] at ne
    omega
  refine ⟨Z,h,zp,z2,z3,?_,bin,bp,tern,minC⟩
  by_contra! short
  by_cases hz : h=0
  · have start : Bad (Z-1) := by simpa [hz] using bin
    have above : 0< Z-1 := by simpa [hz] using bp
    have parity : (Z-1)%2=0 := by omega
    have fy := (stable (Z-1)).mp start
    have py := shortcutStep_pos above
    rw [shortcutStep_of_mod_two_eq_zero parity] at fy py
    have smaller := (minC ((Z-1)/2) 0 0 ((Z-1)/2+1) py fy (by simp)).1
    omega
  have hh : h=1 := by omega
  have bz : 1< Z := by
    by_contra! low
    have eql : Z=1 := by omega
    exact one (by simpa [hh,eql] using bin)
  have high : 3< Z := by omega
  have bt : Bad (3*Z-1) := by simpa [hh] using tern
  let t := (3*Z-1)/2
  have step : T (3*Z-1)=t := shortcutStep_of_mod_two_eq_zero (by omega)
  have pt : 0< t := by dsimp [t]; omega
  have badt : Bad t := step ▸ (stable _).mp bt
  by_cases even : t%2=0
  · have next := (stable t).mp badt
    have pos := shortcutStep_pos pt
    rw [shortcutStep_of_mod_two_eq_zero even] at next pos
    have smaller := (minC (t/2) 0 0 (t/2+1) pos next (by simp)).1
    dsimp [t] at smaller
    omega
  have product : t+1=2^1*3^0*((t+1)/2) := by simp; omega
  have smaller := (minC t 1 0 ((t+1)/2) pt badt product).1
  dsimp [t] at smaller
  omega

#print axioms cofactor_label
#print axioms exists_cofactor_floor
end CollatzConjecture.PairedFloor

namespace CollatzConjecture.PairedFloor
local notation "T" => shortcutStep

private theorem pow_three_even (k : ℕ) : ∃ s : ℕ, 3^(2*k)=4*s+1 := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨9*s+2,?_⟩
    rw [show 2*(k+1)=2*k+2 by omega,pow_add,hs]
    ring

/-- A change of label between successive tower heights forces the preceding
    ternary power into 1 modulo 4, and gives an explicit separated pair. -/
theorem floor_parity {U : ℕ → Prop} (st : ∀ n, U n ↔ U (T n))
    {Z h : ℕ} (pos : 0< Z) (oddZ : Odd Z) (high : 2≤ h)
    (upper : U (3^h*Z-1)) (lower : ¬U (2^(h-1)*Z-1)) :
    (∃ t : ℕ, 3^(h-1)*Z=4*t+1 ∧ U (6*t+1) ∧ ¬U t) ∧ (Z=1 → Odd h) := by
  let n := 3^(h-1)*Z
  have no : ¬U (n-1) := fun p => lower ((shortcutLabel_two_pow_mul_sub_one st (h-1) Z).mpr p)
  have yes : U (3*n-1) := by
    have e : 3^h*Z=3*n := by
      dsimp [n]
      conv => lhs; rw [show h=h-1+1 by omega,pow_succ']
      ring
    rwa [←e]
  have on : Odd n := (show Odd (3:ℕ) by decide).pow.mul oddZ
  have pn : 0< n := Nat.mul_pos (pow_pos (by decide) _) pos
  let t := n/4
  have half (k : ℕ) : U (2*k) ↔ U k := by simpa using shortcutLabel_two_pow_mul st 1 k
  have quarter (k : ℕ) : U (4*k) ↔ U k := by simpa using shortcutLabel_two_pow_mul st 2 k
  have nf : n=4*t+1 := by
    by_contra fail
    have eqn : n=4*t+3 := by dsimp [t] at *; rw [Nat.odd_iff] at on; omega
    have hit := (quarter (3*t+2)).mp (show U (4*(3*t+2)) by
      rwa [show 4*(3*t+2)=3*n-1 by omega])
    have middle := (st (2*t+1)).mpr (by simpa [shortcutStep_two_mul_add_one] using hit)
    apply no
    rwa [show n-1=2*(2*t+1) by omega,half]
  refine ⟨⟨t,nf,?_,?_⟩,?_⟩
  · apply (half (6*t+1)).mp
    rwa [show 2*(6*t+1)=3*n-1 by omega]
  · intro p
    exact no (by rw [show n-1=4*t by omega]; exact (quarter t).mpr p)
  intro z
  rw [Nat.odd_iff]
  by_contra bad
  let k := h/2-1
  have he : h-1=2*k+1 := by dsimp [k]; omega
  obtain ⟨s,hs⟩ := pow_three_even k
  change 3^(h-1)*Z=4*t+1 at nf
  rw [z,mul_one,he,pow_succ,hs] at nf
  omega

#print axioms floor_parity
end CollatzConjecture.PairedFloor
