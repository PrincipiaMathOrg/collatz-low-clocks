import Collatz.Community.Ledger.BankDensityTools
import Collatz.Community.Ledger.BankRayUnique
import Collatz.Community.Ledger.BankRayPurchases
import Collatz.Community.Ledger.BankCRTUnion

namespace CollatzConjecture.BankRayDensity
open BankOriginalPurchases BankExitWords BankRayIntervals BankRayCoordinate
open BankDensityTools Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def hit (i : Fin 5) (t n a z : ℕ) :=
  CRT (families i) (phase (families i) n t) n a z
def layer (i : Fin 5) (t z : ℕ) :=
  ∃ n a, Accepted n a ∧ hit i t n a z
def U (i : Fin 5) (z : ℕ) := ∃ t, layer i t z
def stage (i : Fin 5) (T z : ℕ) := ∃ t < T, layer i t z
def m (i : Fin 5) (n t : ℕ) := period (families i) (phase (families i) n t) n
def rate (i : Fin 5) (n t : ℕ) : ℝ := 1/(m i n t:ℝ)
def q : ℝ := 1/3
def target (i : Fin 5) : ℝ := 27*(BankCRTKeys.totals i:ℝ)/(26*3^77)

theorem purchase {i : Fin 5} {z l : ℕ} (u : U i z)
    (loc : Row314CommonRank.parent l = buyer (families i) z) :
    Row314CommonRank.Paid Row314PrepaidFrontier.old l := by
  obtain ⟨t,n,a,ha,x⟩ := u
  obtain ⟨_,_,eq,pay⟩ := BankRayPurchases.purchase i t ha
  exact (pay z ((eq z).mp x)).elim fun _ h => h.2.2.2 l loc

theorem single (i : Fin 5) (t n a : ℕ) : Has (hit i t n a) (rate i n t) := by
  obtain ⟨r,lt,eq⟩ := BankRayCoordinate.residue i (phase (families i) n t) n a
  exact progression lt eq

theorem lane (i : Fin 5) (t n : ℕ) (s : Finset ℕ) (hs : ∀ a ∈ s, Accepted n a) :
    Has (fun z => ∃ a ∈ s, hit i t n a z) (s.card*rate i n t) := by
  apply BankDensityTools.finite s (hit i t n) (rate i n t) (fun a _ => single i t n a)
  intro a ha b hb z x y
  exact (BankRayUnique.unique (i:=i) (t:=t) (u:=t) (z:=z) (hs a ha) (hs b hb) x y).2.1

theorem oneLayer (i : Fin 5) (t : ℕ) :
    Has (layer i t) (1473*rate i 15 t + 3977*rate i 14 t) := by
  have H := lane i t 15 words15.toFinset (fun _ h => Or.inl ⟨rfl,List.mem_toFinset.mp h⟩)
  have J := lane i t 14 words14.toFinset (fun _ h => Or.inr ⟨rfl,List.mem_toFinset.mp h⟩)
  have a15 : words15.toFinset.card = 1473 := BankCRTKeys.word_count (false,0)
  have a14 : words14.toFinset.card = 3977 := BankCRTKeys.word_count (true,0)
  rw [a15,Nat.cast_ofNat] at H
  rw [a14,Nat.cast_ofNat] at J
  apply plus H J
  · rintro z ⟨a,ha,x⟩ ⟨b,hb,y⟩
    have e : (15:ℕ)=14 := (BankRayUnique.unique (i:=i) (t:=t) (u:=t) (z:=z)
      (show Accepted 15 a from Or.inl ⟨rfl,List.mem_toFinset.mp ha⟩)
      (show Accepted 14 b from Or.inr ⟨rfl,List.mem_toFinset.mp hb⟩) x y).1
    exact (by decide : (15:ℕ) ≠ 14) e
  · intro z
    simp only [List.mem_toFinset]
    constructor
    · rintro ⟨n,a,h,x⟩
      rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact Or.inl ⟨a,h,x⟩
      · exact Or.inr ⟨a,h,x⟩
    · rintro (⟨a,h,x⟩ | ⟨a,h,x⟩)
      · exact ⟨15,a,Or.inl ⟨rfl,h⟩,x⟩
      · exact ⟨14,a,Or.inr ⟨rfl,h⟩,x⟩

theorem geometric (i : Fin 5) (n t : ℕ) : rate i n t = rate i n 0*q^t := by
  have E : m i n t = m i n 0*3^t := by
    unfold m phase period
    rw [← pow_add]
    congr 1
    omega
  unfold rate q
  rw [E,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,div_mul_div_comm,one_mul]

private theorem raw : ∀ i : Fin 5,
    3*(1473*m i 14 0+3977*m i 15 0)*(26*3^77) =
    27*BankCRTKeys.totals i*2*m i 14 0*m i 15 0 := by decide +kernel

theorem initial (i : Fin 5) :
    1473*rate i 15 0 + 3977*rate i 14 0 = target i*(1-q) := by
  have H : (3:ℝ)*(1473*m i 14 0+3977*m i 15 0)*(26*3^77) =
      27*(BankCRTKeys.totals i:ℝ)*2*m i 14 0*m i 15 0 := by exact_mod_cast raw i
  have pos (n : ℕ) : (0:ℝ) < m i n 0 := by
    exact_mod_cast (show 0 < m i n 0 by unfold m period; positivity)
  have p := pos 14
  have r := pos 15
  unfold rate target q
  field_simp
  linarith only [H]

theorem layers (i : Fin 5) (t : ℕ) : Has (stage i t) (target i*(1-q^t)) := by
  induction t with
  | zero =>
    rw [pow_zero,sub_self,mul_zero]
    exact BankDensityTools.empty (by simp [stage])
  | succ t ih =>
    have H := oneLayer i t
    rw [geometric i 15 t,geometric i 14 t,← mul_assoc,← mul_assoc,← add_mul,initial] at H
    rw [show target i*(1-q^(t+1)) = target i*(1-q^t) + target i*(1-q)*q^t by rw [pow_succ];ring]
    apply plus ih H
    · rintro z ⟨u,lt,n,a,ha,x⟩ ⟨j,b,hb,y⟩
      exact lt.ne (BankRayUnique.unique (i:=i) (t:=u) (u:=t) (z:=z) ha hb x y).2.2
    · intro z
      constructor
      · rintro ⟨u,lt,h⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
        · exact Or.inl ⟨u,l,h⟩
        · exact Or.inr h
      · rintro (⟨u,lt,h⟩ | h)
        · exact ⟨u,Nat.lt_succ_of_lt lt,h⟩
        · exact ⟨t,Nat.lt_succ_self _,h⟩

def depth (i : Fin 5) (t : ℕ) := (families i).w-(families i).v+(families i).base+t
def cover (i : Fin 5) (t z : ℕ) := 3^depth i t ∣ Y (families i) z
def cost (i : Fin 5) (t : ℕ) : ℝ := 1/(3:ℝ)^depth i t

theorem cover_hit {i : Fin 5} {t u z : ℕ} (le : t ≤ u) (h : layer i u z) : cover i t z := by
  obtain ⟨n,a,_,x⟩ := h
  let f := families i
  let k := phase f n u
  have E : 2^k*Y f z ≡ g f k*(2*value n a) [MOD period f k n] :=
    (coordinate i k n a z).mp x
  have div : g f k ∣ period f k n := by rw [T]; exact dvd_mul_right _ _
  have B : g f k ∣ 2^k*Y f z :=
    Nat.dvd_of_mod_eq_zero (Eq.trans (E.of_dvd div) (Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)))
  have co : Nat.Coprime (g f k) (2^k) := (show Nat.Coprime 3 2 by decide).pow _ _
  have dv : 3^depth i t ∣ g f k := by
    unfold g
    apply pow_dvd_pow
    unfold depth k phase f
    omega
  exact dvd_trans dv (co.dvd_of_dvd_mul_left B)

theorem covered (i : Fin 5) (t : ℕ) : Has (cover i t) (cost i t) := by
  let f := families i
  have co : Nat.Coprime (num f 0) (3^depth i t) := (show Nat.Coprime 2 3 by decide).pow _ _
  obtain ⟨r,lt,eq⟩ := BankLinearCRT.linear (show 0 < 3^depth i t by positivity) co (X f) 0
  unfold cost
  rw [show (3:ℝ)^depth i t = ((3^depth i t:ℕ):ℝ) by norm_cast]
  apply progression lt
  intro z
  rw [← eq z]
  exact Nat.modEq_zero_iff_dvd.symm

theorem density (i : Fin 5) : Has (U i) (target i) := by
  have lim : Tendsto (fun t : ℕ => q^t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold q; norm_num) (by unfold q; norm_num)
  refine BankDensityTools.squeeze (U i) (stage i) (cover i)
    (fun t => target i*(1-q^t)) (cost i) (target i)
    ?_ ?_ (layers i) (covered i) ?_ ?_
  · rintro t z ⟨u,_,h⟩
    exact ⟨u,h⟩
  · rintro t z ⟨u,h⟩
    rcases Nat.lt_or_ge u t with l | ge
    · exact Or.inl ⟨u,l,h⟩
    · exact Or.inr (cover_hit ge h)
  · have H : Tendsto (fun t : ℕ => target i*(1-q^t)) atTop (𝓝 (target i*(1-0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub lim)
    simpa using H
  · have H : Tendsto (fun t : ℕ => cost i 0*q^t) atTop (𝓝 (cost i 0*0)) :=
      tendsto_const_nhds.mul lim
    have e : cost i = fun t => cost i 0*q^t := by
      funext t
      unfold cost q depth
      rw [Nat.add_zero,pow_add (3:ℝ) _ t,div_pow,one_pow,div_mul_div_comm,one_mul]
    rw [e]
    simpa using H

theorem natural_density (i : Fin 5) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (U i)).card:ℝ) / N)
      atTop (𝓝 (27*(BankCRTKeys.totals i:ℝ)/(26*3^77))) := density i

#print axioms natural_density
#print axioms purchase
end
end CollatzConjecture.BankRayDensity
