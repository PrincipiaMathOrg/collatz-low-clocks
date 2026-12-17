import Mathlib

namespace CollatzConjecture.TriplingIntervalM96Coordinates

/-- The 35 classes of Sven's M37 (n-7aae115653) without the two pure ternary marks. -/
def retained : List (ℕ × ℕ) := [
  (16,10),
  (4,1),
  (8192,2031),
  (262144,194543),
  (1099511627776,1099511627759),
  (1099511627776,1099511627768),
  (1099511627776,1099511627775),
  (1099511627776,0),
  (72,55),
  (128,0),
  (16,9),
  (16,3),
  (32,6),
  (32,2),
  (64,4),
  (64,44),
  (128,88),
  (128,72),
  (256,144),
  (256,48),
  (512,96),
  (512,32),
  (1024,64),
  (1024,704),
  (1024,192),
  (1024,576),
  (512,352),
  (512,288),
  (256,16),
  (256,176),
  (128,8),
  (4608,3520),
  (4608,2368),
  (2304,1504),
  (2304,928)]

/-- The ternary residue `r` mod 3^14, charged only on helpers outside the given residues mod 32. -/
def selective (r : ℕ) (skip : List ℕ) : List (ℕ × ℕ) :=
  ((List.range 32).filter fun i => (r + i*4782969)%32 ∉ skip).map
    fun i => (32*4782969, r+i*4782969)

/-- M96: (3^14,1) skips 28 and 30 mod 32; (3^14,3^14-17) skips 28 (n-8da340fb7e). -/
def marks : List (ℕ × ℕ) := retained ++ selective 1 [28,30] ++ selective 4782952 [28]

theorem size : marks.length = 96 := by decide +kernel
theorem nodup : marks.Nodup := by decide +kernel

def profiles : List (ℕ × ℕ × ℕ) :=
  [(2,1,3),(2,2,4),(2,2,5),(2,3,5),(2,3,6),(2,4,6),(2,4,7),
   (3,0,3),(3,1,3),(3,1,4),(3,2,4),(3,2,5),(3,3,5)]

def coarseFree (d i : ℕ) : Prop :=
  ∀ c ∈ retained, c.1 ∣ 2^d*144 → (2^d*i)%c.1 ≠ c.2

instance (d i : ℕ) : Decidable (coarseFree d i) := by unfold coarseFree; infer_instance
def modulus (c : Fin 3) : ℕ := if c = 0 then 8 else 16
def residue (c : Fin 3) : ℕ := if c = 0 then 5 else if c = 1 then 9 else 1

theorem table : ∀ (d : Fin 7) (i : Fin 144) (t : Fin 2) (c : Fin 3),
    let D := d.val+2+t.val
    i.val%2=1 → (2^d.val*i.val)%9=1 → (3^D*i.val)%modulus c=residue c →
    coarseFree d.val i.val → (2+c.val,d.val,D) ∈ profiles := by decide +kernel

theorem reduce (k u m : ℕ) (h : m ∣ k*144) : (k*(u%144))%m = (k*u)%m := by
  obtain ⟨j,hj⟩ := h
  have e : k*u = k*(u%144)+m*(j*(u/144)) := by
    calc k*u = k*(u%144+144*(u/144)) := by rw [Nat.mod_add_div]
         _ = k*(u%144)+(k*144)*(u/144) := by ring
         _ = _ := by rw [hj]; ring
  rw [e]
  simp

/-- Every admitted free physical parent at M96 lies in the same thirteen index triples. -/
theorem coordinates {d D g u v : ℕ} (free : ∀ c∈marks, (2^d*u)%c.1 ≠ c.2)
    (adm : (2^d*u)%9=1) (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) : (g,d,D) ∈ profiles := by
  have hd : d<7 := by
    by_contra! h
    have div : 128∣2^d*u := (Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
    exact free (128,0) (by decide) (Nat.mod_eq_zero_of_dvd div)
  obtain ⟨t,ht⟩ : ∃ t : Fin 2, D=d+2+t.val := by
    rcases phase with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨q,hv⟩ := ov
  have useTable (c : Fin 3) (mark : (3^D*u)%modulus c=residue c) : (2+c.val,d,D) ∈ profiles := by
    have hm : modulus c ∣ 144 := by unfold modulus; split <;> decide
    have answer := table ⟨d,hd⟩ ⟨u%144,Nat.mod_lt _ (by decide)⟩ t c
    dsimp only at answer
    rw [←ht] at answer
    apply answer
    · obtain ⟨w,hw⟩ := ou; omega
    · rw [reduce _ _ _ (dvd_mul_of_dvd_right (by decide : 9∣144) _)]; exact adm
    · rw [reduce _ _ _ (dvd_mul_of_dvd_right hm _)]; exact mark
    · intro z hz hdiv; rw [reduce _ _ _ hdiv]
      exact free z (List.mem_append_left _ (List.mem_append_left _ hz))
  rcases (show g=2 ∨ g=3 ∨ 4≤g by omega) with rfl | rfl | high
  · apply useTable 0
    change (3^D*u)%8=5; rw [shape]; norm_num; omega
  · apply useTable 1
    change (3^D*u)%16=9; rw [shape]; norm_num; omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
    have e : 2^(4+j)*v=16*(2^j*v) := by rw [pow_add]; ring
    have noClockFour := useTable 2 (by change (3^D*u)%16=1; rw [shape,e]; omega)
    exact False.elim ((by simp [profiles] : (4,d,D) ∉ profiles) noClockFour)

#print axioms coordinates
#print axioms size
end CollatzConjecture.TriplingIntervalM96Coordinates
