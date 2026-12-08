import Collatz.Community.Ledger.HV18RunNondegenerate

/-! The published Evertse input is an explicit proposition, not a new axiom.
Its formulation uses lists of a fixed length; this is equivalent to vectors
on `Fin n`, and retains repeated positions in the subsum condition. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.HV18RunCarry

open List

def core (n : ℕ) : ℕ := ordCompl[2] (ordCompl[3] n)
def sixFree (z : ℤ) : ℕ := core z.natAbs
def freeProduct (L : List ℤ) : ℕ := (L.map sixFree).prod
def height (L : List ℤ) : ℕ := (L.map Int.natAbs).foldr max 0
def common (L : List ℤ) : ℕ := (L.map Int.natAbs : Multiset ℕ).gcd
def primitive (L : List ℤ) : List ℤ := L.map (fun z => z / (common L : ℤ))

theorem core_mul (m n : ℕ) : core (m*n) = core m * core n := by
  simp only [core, Nat.ordCompl_mul]

@[simp] theorem core_one : core 1 = 1 := by norm_num [core]

@[simp] theorem core_two_pow (a : ℕ) : core (2^a) = 1 := by
  have h3 : ordCompl[3] (2^a) = 2^a := by
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ (by decide)).mpr
    exact Or.inr (by
      intro h
      have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h
      norm_num at this)
  rw [core,h3,Nat.ordCompl_self_pow (by decide : Nat.Prime 2)]

@[simp] theorem core_three_pow (a : ℕ) : core (3^a) = 1 := by
  simp only [core,Nat.ordCompl_self_pow (by decide : Nat.Prime 3)]
  norm_num

theorem core_le (n : ℕ) : core n ≤ n :=
  (Nat.ordCompl_le _ _).trans (Nat.ordCompl_le _ _)

theorem core_dvd {m n : ℕ} (h : m ∣ n) : core m ∣ core n := by
  exact Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd h 3) 2

theorem core_smooth {g a b : ℕ} (h : g ∣ 2^a*3^b) : core g = 1 := by
  have hd := core_dvd h
  simpa only [core_mul,core_two_pow,core_three_pow,mul_one,Nat.dvd_one] using hd

theorem common_dvd {L : List ℤ} {z : ℤ} (hz : z ∈ L) : common L ∣ z.natAbs :=
  Multiset.gcd_dvd (by exact List.mem_map.mpr ⟨z,hz,rfl⟩)

theorem common_dvd_int {L : List ℤ} {z : ℤ} (hz : z ∈ L) : (common L : ℤ) ∣ z :=
  Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (common_dvd hz))

theorem common_pos {L : List ℤ} (h : ∃ z ∈ L, z ≠ 0) : 0 < common L := by
  apply Nat.pos_of_ne_zero
  rw [common,Multiset.gcd_ne_zero_iff]
  obtain ⟨z,hz,hn⟩ := h
  exact ⟨z.natAbs,List.mem_map.mpr ⟨z,hz,rfl⟩,by simpa using hn⟩

theorem primitive_recover (L : List ℤ) :
    (primitive L).map ((common L : ℤ)*·) = L := by
  simp only [primitive,List.map_map]
  calc
    _ = L.map id := List.map_congr_left (fun z hz => Int.mul_ediv_cancel' (common_dvd_int hz))
    _ = L := List.map_id L

theorem primitive_abs (L : List ℤ) :
    (primitive L).map Int.natAbs = (L.map Int.natAbs).map (· / common L) := by
  simp only [primitive,List.map_map]
  apply List.map_congr_left
  intro z hz
  simpa only [Function.comp_apply,Int.natAbs_natCast] using
    Int.natAbs_ediv_of_dvd (common_dvd_int hz)

theorem primitive_common {L : List ℤ} (hn : ∃ z ∈ L, z ≠ 0) :
    common (primitive L) = 1 := by
  have hg : 0 < common L := common_pos hn
  have he : (L.map Int.natAbs : Multiset ℕ) =
      ((primitive L).map Int.natAbs : Multiset ℕ).map (common L * ·) := by
    have hh := congrArg (List.map Int.natAbs) (primitive_recover L)
    simpa only [List.map_map,Function.comp_def,Int.natAbs_mul,Int.natAbs_natCast,
      Multiset.map_coe] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) hh.symm
  have hh := congrArg Multiset.gcd he
  rw [Multiset.gcd_map_mul] at hh
  have hh' : common L = common L * common (primitive L) := by simpa [common] using hh
  nlinarith

theorem height_bound {L : List ℤ} {H : ℕ} (h : ∀ z ∈ L, z.natAbs ≤ H) :
    height L ≤ H := by
  apply List.max_le_of_forall_le
  intro n hn
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
  exact h z hz

theorem le_height {L : List ℤ} {z : ℤ} (hz : z ∈ L) : z.natAbs ≤ height L :=
  List.le_max_of_le (List.mem_map.mpr ⟨z,hz,rfl⟩) le_rfl

theorem primitive_height_le (L : List ℤ) : height (primitive L) ≤ height L := by
  apply height_bound
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact (Int.natAbs_ediv_le_natAbs _ _).trans (le_height hx)

theorem primitive_indecomposable {L : List ℤ} (hL : Indecomposable L)
    (hn : ∃ z ∈ L, z ≠ 0) : Indecomposable (primitive L) := by
  have hg : (common L : ℤ) ≠ 0 := by exact_mod_cast (common_pos hn).ne'
  have hs : (common L : ℤ) * (primitive L).sum = L.sum := by
    have hh := congrArg List.sum (primitive_recover L)
    have he : ((primitive L).map ((common L:ℤ)*·)).sum =
        (common L:ℤ)*(primitive L).sum := by
      generalize primitive L = Q
      induction Q with
      | nil => simp
      | cons z Q ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
    exact he.symm.trans hh
  refine ⟨by rw [hL.1] at hs; exact (mul_eq_zero.mp hs).resolve_left hg,?_⟩
  intro M hm hM
  have hsub : M.map ((common L : ℤ)*·) <+ L := by
    calc
      _ <+ (primitive L).map ((common L : ℤ)*·) := hm.map _
      _ = L := primitive_recover L
  have hz : (M.map ((common L : ℤ)*·)).sum = 0 := by
    rw [List.sum_map_mul_left]; simp [hM]
  rcases hL.2 _ hsub hz with he | he
  · left
    exact List.map_eq_nil_iff.mp he
  · right
    exact hm.eq_of_length (by
      have := congrArg List.length he
      simpa only [List.length_map,primitive] using this)

theorem primitive_freeProduct {L : List ℤ} (hg : core (common L) = 1) :
    freeProduct (primitive L) = freeProduct L := by
  have hf : ∀ z ∈ L, sixFree (z/(common L:ℤ)) = sixFree z := by
    intro z hz
    have he := congrArg (fun x : ℤ => core x.natAbs)
      (Int.mul_ediv_cancel' (common_dvd_int hz))
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,core_mul,hg,one_mul,sixFree] using he
  simp only [freeProduct,primitive,List.map_map]
  congr 1
  exact List.map_congr_left hf

/-- Evertse (1984), Corollary 1, c=1, S0={2,3}. This explicit input is not
discharged by this module. The original paper states 0≤d<1. -/
def Evertse : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : ℝ, 0 ≤ d → d < 1 →
    Set.Finite {L : List ℤ | L.length = n ∧ Indecomposable L ∧ common L = 1 ∧
      (freeProduct L : ℝ) ≤ (height L : ℝ) ^ d}

/-- The rational exponent 15/16 suffices for the complete 4/3 survival bound. -/
theorem evertse_power_finite (hE : Evertse) (n : ℕ) (hn : 2 ≤ n) :
    Set.Finite {L : List ℤ | L.length = n ∧ Indecomposable L ∧ common L = 1 ∧
      freeProduct L ^ 16 ≤ height L ^ 15} := by
  apply (hE n hn (15/16) (by norm_num) (by norm_num)).subset
  intro L hL
  refine ⟨hL.1,hL.2.1,hL.2.2.1,?_⟩
  have hi : (freeProduct L : ℝ)^16 ≤ (height L : ℝ)^15 := by exact_mod_cast hL.2.2.2
  have hr : ((height L : ℝ)^(15/16:ℝ))^16 = (height L : ℝ)^15 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [← hr] at hi
  exact le_of_pow_le_pow_left₀ (by norm_num : (16:ℕ) ≠ 0) (by positivity) hi

end CollatzConjecture.HV18RunCarry
