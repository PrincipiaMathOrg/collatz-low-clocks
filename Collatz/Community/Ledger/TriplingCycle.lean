import Collatz.Community.Ledger.ShortcutBasics

/- A closed shortcut orbit above one cannot fit between s and 3s.
   Track a single adjacent gap from the two extreme images to the
   two preimages of the extremes. No cycle length or search bound. -/
namespace CollatzConjecture.TriplingCycle
open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem branch (x : ℕ) :
    x%2=0 ∧ 2*shortcutStep x=x ∨ x%2=1 ∧ 2*shortcutStep x=3*x+1 := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

def Neighbors (S : Finset ℕ) (x y : ℕ) : Prop :=
  x∈S ∧ y∈S ∧ x<y ∧ ∀ z∈S, z≤x ∨ y≤z

structure Strip (S : Finset ℕ) (n M : ℕ) : Prop where
  bounds : ∀ x∈S, n≤x ∧ x≤M
  width : M≤3*n
  forward : ∀ x∈S, shortcutStep x∈S
  back : ∀ y∈S, ∃ x∈S, shortcutStep x=y

theorem propagate {S : Finset ℕ} {n M x y : ℕ} (hs : Strip S n M)
    (ha : Neighbors S x y) (he : x%2=y%2) :
    Neighbors S (shortcutStep x) (shortcutStep y) := by
  obtain ⟨hx,hy,hxy,hgap⟩ := ha
  refine ⟨hs.forward _ hx,hs.forward _ hy,?_,?_⟩
  · have := branch x
    have := branch y
    omega
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := hs.back _ hz
    have := hs.width
    have := hs.bounds _ hx
    have := hs.bounds _ hy
    have := hs.bounds _ ht
    have := hgap _ ht
    have := branch t
    have := branch x
    have := branch y
    omega

/-- At the first parity split the adjacent pair is exactly A and 2n,
    where T(A)=M and T(2n)=n. -/
theorem transport {S : Finset ℕ} {n M A x y : ℕ} (hs : Strip S n M)
    (hA : A∈S) (ha : 2*M=3*A+1) (hb : 2*n∈S)
    (hn : Neighbors S x y) (d : ℕ) (hd : ¬2^d ∣ y-x) :
    ∃ r k : ℕ, 2^r*(2*n-A)=3^k*(y-x) := by
  induction d generalizing x y with
  | zero => simp at hd
  | succ d ih =>
    have hx := branch x
    have hy := branch y
    have bx := hs.bounds _ (hs.forward _ hn.1)
    have by' := hs.bounds _ (hs.forward _ hn.2.1)
    have wo := hs.width
    have xy := hn.2.2.1
    by_cases he : x%2=y%2
    · have step := propagate hs hn he
      have hg := step.2.2.1
      have hl : 2*(shortcutStep y-shortcutStep x)=y-x ∨
          2*(shortcutStep y-shortcutStep x)=3*(y-x) := by omega
      have hd' : ¬2^d ∣ shortcutStep y-shortcutStep x := by
        intro h
        have hu := Nat.mul_dvd_mul_left 2 h
        rw [pow_succ'] at hd
        apply hd
        rcases hl with hl|hl
        · rwa [hl] at hu
        rw [hl] at hu
        rw [←pow_succ']
        exact ((show Nat.Coprime 2 3 by decide).pow_left (d+1)).dvd_of_dvd_mul_left
          (by rwa [pow_succ'])
      obtain ⟨r,k,hr⟩ := ih step hd'
      rcases hl with hl|hl
      · refine ⟨r+1,k,?_⟩
        rw [pow_succ',mul_assoc,hr,mul_left_comm,hl]
      · refine ⟨r+1,k+1,?_⟩
        rw [pow_succ',mul_assoc,hr,mul_left_comm,hl,pow_succ,mul_assoc]
    · have := hn.2.2.2 _ hA
      have := hn.2.2.2 _ hb
      exact ⟨0,0,by simp only [pow_zero,one_mul];omega⟩

theorem power_gap {r k G H : ℕ} (he : 2^r*H=3^k*G) (hl : 4*G=3*H+1) :
    H=1 := by
  have hu : 2^(r+2)*H=3^k*(3*H+1) := by
    rw [←hl,pow_add,show (2:ℕ)^2=4 by decide]
    linarith only [he]
  have hd : 3^k ∣ H := by
    apply (((show Nat.Coprime 3 2 by decide).pow_left k).pow_right (r+2)).dvd_of_dvd_mul_left
    exact ⟨_,hu⟩
  obtain ⟨w,rfl⟩ := hd
  rw [mul_left_comm] at hu
  have hw := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^k) hu
  have hw1 : w ∣ 1 := by
    have := Nat.dvd_sub (show w ∣ 2^(r+2)*w from dvd_mul_left _ _)
      (show w ∣ 3*(3^k*w) from dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    rwa [hw,Nat.add_sub_cancel_left] at this
  simp only [Nat.eq_one_of_dvd_one hw1,mul_one] at hw ⊢
  cases r with
  | zero => change 4=3*3^k+1 at hw;omega
  | succ r =>
    clear he hl hu hw1
    have hh : 3^k%8=1 ∨ 3^k%8=3 := by
      clear hw
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ];omega
    rw [show r+1+2=r+3 by omega,pow_add,show (2:ℕ)^3=8 by decide] at hw
    omega

theorem impossible {S : Finset ℕ} {n M : ℕ} (hs : Strip S n M)
    (hn : 1<n) (hmin : n∈S) (hmax : M∈S) : False := by
  have hn' := hs.forward _ hmin
  have hm' := hs.forward _ hmax
  have bn := hs.bounds _ hn'
  have bm := hs.bounds _ hm'
  have wn := hs.width
  have en : 2*shortcutStep n=3*n+1 := by have := branch n;omega
  have em : 2*shortcutStep M=M := by have := branch M;omega
  obtain ⟨A,hA,hMA⟩ := hs.back _ hmax
  obtain ⟨B,hB,hnB⟩ := hs.back _ hmin
  have ea : 2*M=3*A+1 := by
    have := hs.bounds _ hA
    have := branch A
    omega
  have eb : B=2*n := by
    have := hs.bounds _ hB
    have := branch B
    omega
  rw [eb] at hB
  have adj : Neighbors S (shortcutStep M) (shortcutStep n) := by
    refine ⟨hm',hn',by omega,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hs.back _ hz
    have := hs.bounds _ hx
    have := branch x
    omega
  let d := shortcutStep n-shortcutStep M
  have hd : ¬2^d ∣ d := fun h =>
    (Nat.lt_two_pow_self (n:=d)).not_ge (Nat.le_of_dvd (by unfold d;omega) h)
  obtain ⟨r,k,h⟩ := transport hs hA ea hB adj d hd
  have hh := power_gap h (by omega)
  have := hs.bounds _ (hs.forward _ hn')
  have := hs.bounds _ (hs.forward _ hm')
  have := branch (shortcutStep n)
  have := branch (shortcutStep M)
  omega

/-- The entire periodic segment has high-to-low ratio greater than three. -/
theorem no_cycle {x s p : ℕ} (hs : 1<s) (hp : 0<p)
    (hb : ∀ i, i<p → s≤ shortcutStep^[i] x ∧ shortcutStep^[i] x≤3*s)
    (hc : shortcutStep^[p] x=x) : False := by
  let S := (range p).image (fun i => shortcutStep^[i] x)
  have ne : S.Nonempty := ⟨x,mem_image.mpr ⟨0,mem_range.mpr hp,rfl⟩⟩
  have h := fun y (hy : y∈S) => show s≤y ∧ y≤3*s from by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hb _ (mem_range.mp hi)
  have hn := S.min'_mem ne
  have hm := S.max'_mem ne
  apply impossible (n:=S.min' ne) (M:=S.max' ne) _ (hs.trans_le (h _ hn).1) hn hm
  refine ⟨fun y hy => ⟨min'_le _ _ hy,le_max' _ _ hy⟩,?_,?_,?_⟩
  · have := h _ hn
    have := h _ hm
    omega
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hi
    rw [←iterate_succ_apply' shortcutStep,Nat.succ_eq_add_one]
    by_cases he : i+1=p
    · rw [he,hc]
      exact mem_image.mpr ⟨0,mem_range.mpr hp,rfl⟩
    exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hi
    cases i with
    | zero =>
      refine ⟨_,mem_image.mpr ⟨p-1,mem_range.mpr (by omega),rfl⟩,?_⟩
      rw [←iterate_succ_apply' shortcutStep,Nat.succ_eq_add_one,show p-1+1=p by omega,hc,iterate_zero_apply]
    | succ i =>
      refine ⟨_,mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,?_⟩
      rw [iterate_succ_apply']

end CollatzConjecture.TriplingCycle
