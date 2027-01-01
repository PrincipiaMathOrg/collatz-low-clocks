import Collatz.Community.Ledger.MersenneWholeLink

/-!
# A delayed meeting with the second predecessor (S52a, n-0c7edd82dc §2)

Write L = 83 + 2*k. On an explicit progression of indices i, X i
meets X (i+2) at time L while X (i+1) is still separate. For i ≥ L
even independent clocks in [0,L] can meet only at (L,L) for the
outer pair. No minimum is asserted over predecessors below i.
-/
namespace CollatzConjecture.MersenneResidues
open Function
local notation "T" => shortcutStep
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

private theorem second_return {u c : ℕ}
    (h : T^[78] u = 1 ∧ sharpOdds 78 u = c) (k : ℕ) :
    T^[78+2*k] u = 1 ∧ sharpOdds (78+2*k) u = c+k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show 78+2*(k+1)=(78+2*k)+1+1 by omega]
    rw [iterate_succ_apply' T,iterate_succ_apply' T,sharp_succ,sharp_succ,
        iterate_succ_apply' T,ih.1,ih.2]
    rw [show T 1 = 2 by decide +kernel,show T 2 = 1 by decide +kernel,
        ite_eq_left (by decide : Even (2:ℕ)),ite_eq_right (by decide : ¬ Even (1:ℕ))]
    exact ⟨rfl,rfl⟩

private theorem second_translate {u c : ℕ}
    (h : T^[78] u = 1 ∧ sharpOdds 78 u = c) (k z : ℕ) :
    T^[78+2*k] (u + 2^(78+2*k)*z) = 1 + 3^(c+k)*z := by
  obtain ⟨e,s⟩ := second_return h k
  rw [(translate _ _ _).1,e,s]

private theorem second_traces :
    (T^[78] 254 = 1 ∧ sharpOdds 78 254 = 38) ∧
    (T^[78] 20584 = 1 ∧ sharpOdds 78 20584 = 33) ∧
    (T^[78] 2287 = 1 ∧ sharpOdds 78 2287 = 42) := by
  decide +kernel

/-- The three states at the common cutoff. The middle state comes from
    the last repunit. The last state comes from its immediate predecessor. -/
theorem second_cutoff {k x z b : ℕ} (hx : x = 254 + 2^(78+2*k)*z)
    (hz : 3^(37+k)*z = 5+32*b) :
    T^[78+2*k] x = 16 + 2^5*(3*b) ∧
    T^[78+2*k] (81*x+10) = 6 + 2^5*b ∧
    T^[78+2*k] (9*x+1) = 10936 + 2^5*(2187*b) := by
  obtain ⟨ex,ey,ea⟩ := second_traces
  have hx' : 3^(38+k)*z = 3*(5+32*b) := by
    rw [show 38+k=(37+k)+1 by omega,pow_succ',mul_assoc,hz]
  have hy' : 3^(33+k)*(81*z) = 5+32*b := by
    rw [← mul_assoc,show (81:ℕ)=3^4 by decide,← pow_add,show 33+k+4=37+k by omega,hz]
  have ha' : 3^(42+k)*(9*z) = 2187*(5+32*b) := by
    rw [← mul_assoc,show (9:ℕ)=3^2 by decide,← pow_add,show 42+k+2=7+(37+k) by omega,
        pow_add,mul_assoc,hz]
    rfl
  have hy : 81*x+10 = 20584+2^(78+2*k)*(81*z) := by rw [hx]; ring
  have ha : 9*x+1 = 2287+2^(78+2*k)*(9*z) := by rw [hx]; ring
  rw [hy,ha,hx,second_translate ex,second_translate ey,second_translate ea,hx',hy',ha']
  constructor
  · ring
  constructor <;> ring

private theorem second_last {u c v : ℕ}
    (h : T^[5] u = v ∧ sharpOdds 5 u = c) (t : ℕ) :
    T^[5] (u+2^5*t) = v + 3^c*t := by
  rw [(translate _ _ _).1,h.1,h.2]

/-- Exact endpoints after five more steps, including a direct lower
    bound with a large margin on the remaining branch. -/
theorem second_endpoints {k x z b : ℕ} (hx : x = 254 + 2^(78+2*k)*z)
    (hz : 3^(37+k)*z = 5+32*b) :
    T^[78+2*k+5] x = 2+9*b ∧ T^[78+2*k+5] (81*x+10) = 2+9*b ∧
    T^[78+2*k+5] (9*x+1) = 3077+19683*b := by
  obtain ⟨a,d,e⟩ := second_cutoff hx hz
  rw [add_comm (78+2*k) 5,iterate_add_apply T 5,iterate_add_apply T 5,iterate_add_apply T 5,a,d,e]
  rw [second_last (u:=16) (c:=1) (v:=2) (by decide +kernel),
      second_last (u:=6) (c:=2) (v:=2) (by decide +kernel),
      second_last (u:=10936) (c:=2) (v:=3077) (by decide +kernel)]
  constructor
  · ring
  constructor <;> ring

/-- Synchronous first contact for the two outer starts. The intervening
    start is still separate at the meeting time. -/
theorem second_meeting {k x z b : ℕ} (hx : x = 254 + 2^(78+2*k)*z)
    (hz : 3^(37+k)*z = 5+32*b) :
    T^[78+2*k+5] x = T^[78+2*k+5] (81*x+10) ∧
    T^[78+2*k+4] x ≠ T^[78+2*k+4] (81*x+10) ∧
    T^[78+2*k+5] (9*x+1) ≠ T^[78+2*k+5] (81*x+10) := by
  obtain ⟨a,d,_⟩ := second_cutoff hx hz
  obtain ⟨p,q,r⟩ := second_endpoints hx hz
  refine ⟨p.trans q.symm,?_,by omega⟩
  rw [add_comm (78+2*k) 4,iterate_add_apply T 4,iterate_add_apply T 4,a,d]
  have ex : T^[4] 16 = 1 ∧ sharpOdds 4 16 = 0 := by decide +kernel
  have ey : T^[4] 6 = 4 ∧ sharpOdds 4 6 = 2 := by decide +kernel
  rw [show 2^5*(3*b) = 2^4*(6*b) by ring,show 2^5*b = 2^4*(2*b) by ring,
      (translate 4 16 _).1,(translate 4 6 _).1,ex.1,ex.2,ey.1,ey.2]
  omega

private theorem second_disjoint {j m n : ℕ} (lt : j < m) (big : n+2 ≤ m)
    (ne : T^[n] (X j) ≠ T^[n] (X m)) :
    ∀ a b : ℕ, a ≤ n → b ≤ n → T^[a] (X j) ≠ T^[b] (X m) := by
  intro a b ha hb eq
  have same := short_synchrony lt (by omega : max a b+2 ≤ m) eq
  subst b
  apply ne
  rw [← Nat.sub_add_cancel ha,iterate_add_apply,iterate_add_apply,eq]

/- Multiplication by 11 inverts multiplication by 3 modulo 32. -/
private theorem second_digit (e : ℕ) : ∃ a < 32, 3^e * a % 32 = 5 := by
  induction e with
  | zero => exact ⟨5, by decide, by decide⟩
  | succ e ih =>
    obtain ⟨a, _, ha⟩ := ih
    refine ⟨11*a % 32, Nat.mod_lt _ (by decide), ?_⟩
    rw [Nat.mul_mod_mod, pow_succ, show 3^e * 3 * (11*a) = 33*(3^e*a) by ring]
    omega

theorem second_residue {i k z : ℕ} (hx : X i = 254 + 2^(78+2*k)*z) :
    ∃ v : ℕ, X (i+2) + 8 = 16*(4*v+3) := by
  have h : X (i+2) = 81*X i+10 := by
    change 9*(9*X i+1)+1 = _
    ring
  obtain ⟨w, hw⟩ := Nat.pow_dvd_pow 2 (show 6 ≤ 78+2*k by omega)
  rw [h, hx, hw, mul_assoc]
  exact ⟨321+81*(w*z), by omega⟩

/-- A full progression of repunit indices with both prescribed residues. -/
theorem second_progression (k : ℕ) :
    ∃ r : ℕ, r < 2^(78+2*k+5) ∧ ∀ i : ℕ, i % 2^(78+2*k+5) = r →
      ExactTwos (i+2) 3 ∧ ∃ z b : ℕ, X i = 254 + 2^(78+2*k)*z ∧
        3^(37+k)*z = 5 + 32*b := by
  let N := 78 + 2*k
  obtain ⟨a, ha, he⟩ := second_digit (37+k)
  have hsmall : 254 + 2^N*a < 2^(N+5) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ N by dsimp [N]; omega)
    have h' := Nat.mul_le_mul_left (2^N) (show a ≤ 31 by omega)
    rw [pow_add 2 N 5]
    omega
  obtain ⟨r, hr, hX⟩ := X_exists (N+5) (254 + 2^N*a)
  rw [Nat.mod_eq_of_lt hsmall] at hX
  refine ⟨r, hr, ?_⟩
  intro i hi
  have hm := (X_mod_iff (N+5) i r).mpr (hi.trans (Nat.mod_eq_of_lt hr).symm)
  let q := X i / 2^(N+5)
  have hx : X i = 254 + 2^N*(a+32*q) := by
    have h : X i % 2^(N+5) + 2^(N+5)*q = X i := Nat.mod_add_div _ _
    rw [hm, hX, pow_add 2 N 5] at h
    rw [← h]
    ring
  obtain ⟨v, hv⟩ := second_residue (k := k) hx
  have hb := Nat.mod_add_div (3^(37+k)*a) 32
  rw [he] at hb
  refine ⟨?_, a+32*q, (3^(37+k)*a)/32 + 3^(37+k)*q, hx, ?_⟩
  · unfold ExactTwos
    rw [← X_dvd_iff 3 (i+2), ← X_dvd_iff (3+1) (i+2)]
    omega
  · rw [mul_add, mul_add 32, ← add_assoc, hb, mul_left_comm _ 32]

/-- Only the last corner of the square gives contact from i. The
    entire square is disjoint for the closer predecessor i+1. -/
theorem second_square {k i z b : ℕ} (hx : X i = 254 + 2^(78+2*k)*z)
    (hz : 3^(37+k)*z = 5+32*b) (big : 78+2*k+5 ≤ i) :
    ∀ a c : ℕ, a ≤ 78+2*k+5 → c ≤ 78+2*k+5 →
      (T^[a] (X i) = T^[c] (X (i+2)) ↔ a = 78+2*k+5 ∧ c = 78+2*k+5) ∧
      T^[a] (X (i+1)) ≠ T^[c] (X (i+2)) := by
  obtain ⟨eq,ne,sep⟩ := second_meeting hx hz
  have hy : X (i+2) = 81 * X i + 10 := by
    change 9*(9*X i+1)+1 = _
    ring
  rw [← hy] at eq ne sep
  have d := second_disjoint (by omega : i < i+2) (by omega) ne
  have e := second_disjoint (j:=i+1) (by omega : i+1 < i+2) (by omega) sep
  intro a c ha hc
  refine ⟨⟨?_,?_⟩,e a c ha hc⟩
  · intro meet
    have same := short_synchrony (by omega : i < i+2)
      (by omega : max a c+2 ≤ i+2) meet
    by_cases h : a ≤ 78+2*k+4
    · exact (d a c h (by omega) meet).elim
    omega
  · rintro ⟨rfl,rfl⟩
    exact eq

/-- The construction applies at arbitrarily large actual repunits
    with index valuation exactly three and the specified residual digit. -/
theorem second_unbounded (k B : ℕ) :
    ∃ i : ℕ, B < i ∧ B < X i ∧ ExactTwos (i+2) 3 ∧
      (∃ v : ℕ, X (i+2) + 8 = 16*(4*v+3)) ∧
      ∀ a c : ℕ, a ≤ 78+2*k+5 → c ≤ 78+2*k+5 →
        (T^[a] (X i) = T^[c] (X (i+2)) ↔ a = 78+2*k+5 ∧ c = 78+2*k+5) ∧
        T^[a] (X (i+1)) ≠ T^[c] (X (i+2)) := by
  obtain ⟨r,hr,c⟩ := second_progression k
  let L := 78+2*k+5
  let i := r+2^L*(B+L+1)
  have big : B+L+1 ≤ i :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^L)).trans (Nat.le_add_left _ _)
  have res : i % 2^L = r := by
    unfold i
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  obtain ⟨vm,z,b,hx,hz⟩ := c i res
  have le (n : ℕ) : n ≤ X n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      change n+1 ≤ 9*X n+1
      omega
  exact ⟨i,by omega,lt_of_lt_of_le (by omega) (le i),vm,second_residue hx,
    second_square hx hz (show L ≤ i by omega)⟩

/-- A T-invariant predicate cannot first fail at i+2 on this family.
    No size assumption on the clock is needed for this implication. -/
theorem second_exclusion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n))
    {k i z b : ℕ} (hx : X i = 254 + 2^(78+2*k)*z)
    (hz : 3^(37+k)*z = 5+32*b)
    (prev : ∀ j : ℕ, 0 < j → j < i+2 → P (X j)) : P (X (i+2)) := by
  have iter (a n : ℕ) : P n ↔ P (T^[a] n) := by
    induction a generalizing n with
    | zero => rfl
    | succ a ih =>
      rw [iterate_succ_apply]
      exact (inv n).trans (ih _)
  have hi : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega,show X 0 = 0 by rfl] at hx
    omega
  have hy : X (i+2) = 81 * X i + 10 := by
    change 9*(9*X i+1)+1 = _
    ring
  apply (iter (78+2*k+5) _).mpr
  rw [hy,← (second_meeting hx hz).1]
  exact (iter _ _).mp (prev i hi (by omega))

#print axioms second_meeting
#print axioms second_unbounded
#print axioms second_exclusion

/-! ## The sharp first possible nonadjacent meeting at valuation three

A separate finite classification. The slope identity bounds the gap by
six. For each remaining gap the valuation fixes four low input bits,
leaving 512 residues for the kernel. No external search data is used.
-/

private def earlyTest (r x : ℕ) : Bool :=
  decide (T^[13] x = T^[13] (9^r*x + X r))

private theorem table_two :
    ∀ q : Fin 512, earlyTest 2 (14+16*(q:ℕ)) = true → (q:ℕ) = 227 := by
  decide +kernel

private theorem table_gap3 :
    ∀ q : Fin 512, earlyTest 3 (5+16*(q:ℕ)) = false := by
  decide +kernel

private theorem table_gap4 :
    ∀ q : Fin 512, earlyTest 4 (4+16*(q:ℕ)) = false := by
  decide +kernel

private theorem table_gap5 :
    ∀ q : Fin 512, earlyTest 5 (11+16*(q:ℕ)) = false := by
  decide +kernel

private theorem table_gap6 :
    ∀ q : Fin 512, earlyTest 6 (10+16*(q:ℕ)) = false := by
  decide +kernel

private theorem low_index : X 7622 % 2^13 = 3646 := by
  have a : (9:ℕ)^7622 % 65536 = 29169 := by decide +kernel
  rw [X_eq] at a
  omega

private theorem early_classify {r u : ℕ} (lo : 2 ≤ r) (hi : r ≤ 6)
    (small : u < 2^13) (val : (9^r*u+X r)%16 = 8)
    (hit : earlyTest r u = true) : r=2 ∧ u=3646 := by
  let q : Fin 512 := ⟨u/16,by omega⟩
  have eq : (q:ℕ)=u/16 := rfl
  rcases (by omega : r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6) with h|h|h|h|h <;> subst r
  · change (81*u+10)%16 = 8 at val
    rw [show u=14+16*(q:ℕ) by omega] at hit
    have e := table_two q hit
    exact ⟨rfl,by omega⟩
  · change (729*u+91)%16 = 8 at val
    rw [show u=5+16*(q:ℕ) by omega,table_gap3] at hit
    contradiction
  · change (6561*u+820)%16 = 8 at val
    rw [show u=4+16*(q:ℕ) by omega,table_gap4] at hit
    contradiction
  · change (59049*u+7381)%16 = 8 at val
    rw [show u=11+16*(q:ℕ) by omega,table_gap5] at hit
    contradiction
  · change (531441*u+66430)%16 = 8 at val
    rw [show u=10+16*(q:ℕ) by omega,table_gap6] at hit
    contradiction

private theorem early_necessary {j r : ℕ} (lo : 2 ≤ r) (big : 15 ≤ j+r)
    (val : ExactTwos (j+r) 3) (hit : T^[13] (X j) = T^[13] (X (j+r))) :
    r=2 ∧ j%8192=7622 := by
  have pr : 0 < r := by omega
  have hi : r ≤ 6 := by
    have s := meeting_slope pr big hit
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (sharp_le 13 (X j))
    rw [s] at h
    have l : 9^r ≤ 3^13 := (Nat.le_mul_of_pos_left _ (by positivity)).trans h
    by_contra! high
    have bound := Nat.pow_le_pow_right (by decide : 0 < 9) (by omega : 7 ≤ r)
    omega
  have h := (whole_link_iff pr big).mp hit 0
  simp only [mul_zero,add_zero] at h
  have test : earlyTest r (X j%2^13) = true := decide_eq_true h
  have vm : X (j+r)%16=8 := by
    unfold ExactTwos at val
    rw [← X_dvd_iff 3,← X_dvd_iff (3+1)] at val
    omega
  rw [lift_index] at vm
  have sm : (9^r*(X j%2^13)+X r)%16=8 := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^13),
      ← Nat.mul_mod,← Nat.add_mod]
    exact vm
  obtain ⟨gap,ux⟩ := early_classify lo hi (Nat.mod_lt _ (by decide)) sm test
  have e := (X_mod_iff 13 j 7622).mp (ux.trans low_index.symm)
  exact ⟨gap,e⟩

private theorem early_witness {j : ℕ} (res : j%8192=7622) :
    T^[13] (X j) = T^[13] (X (j+2)) ∧
    T^[12] (X j) ≠ T^[12] (X (j+2)) ∧
    T^[13] (X (j+1)) ≠ T^[13] (X (j+2)) := by
  let v := X j / 8192
  have mod : X j%2^13 = 3646 := ((X_mod_iff 13 j 7622).mpr res).trans low_index
  have e : X j = 3646+2^13*v := by
    rw [← mod]
    exact (Nat.mod_add_div _ _).symm
  have y : X (j+2) = 295336+2^13*(81*v) := by
    change 9*(9*X j+1)+1 = _
    rw [e]
    ring
  have a : X (j+1) = 32815+2^13*(9*v) := by
    change 9*X j+1 = _
    rw [e]
    ring
  have ex : T^[12] 3646=1948 ∧ sharpOdds 12 3646=7 ∧
      T^[13] 3646=974 ∧ sharpOdds 13 3646=7 := by decide +kernel
  have ey : T^[12] 295336=649 ∧ sharpOdds 12 295336=2 ∧
      T^[13] 295336=974 ∧ sharpOdds 13 295336=3 := by decide +kernel
  have ea : T^[13] 32815=236546 ∧ sharpOdds 13 32815=10 := by decide +kernel
  rw [y,a,e,(translate 13 3646 _).1,(translate 13 295336 _).1,(translate 13 32815 _).1,
    ex.2.2.1,ex.2.2.2,ey.2.2.1,ey.2.2.2,ea.1,ea.2]
  rw [show 2^13*v=2^12*(2*v) by ring,show 2^13*(81*v)=2^12*(162*v) by ring,
    (translate 12 3646 _).1,(translate 12 295336 _).1,ex.1,ex.2.1,ey.1,ey.2.1]
  omega

private theorem early_small :
    ∀ j : Fin 8, ∀ a b : Fin 14, T^[(a:ℕ)] (X j) ≠ T^[(b:ℕ)] (X 8) := by
  decide +kernel

/-- Complete classification through step thirteen for every nonadjacent
    predecessor when the final index has exactly three factors of two. -/
theorem nonadjacent_thirteen {m j a b : ℕ} (val : ExactTwos m 3)
    (gap : j+2 ≤ m) (ha : a ≤ 13) (hb : b ≤ 13) :
    T^[a] (X j) = T^[b] (X m) ↔
      m%8192=7624 ∧ j+2=m ∧ a=13 ∧ b=13 := by
  constructor
  · intro h
    by_cases big : 15 ≤ m
    · let r := m-j
      have er : j+r=m := by omega
      have same := short_synchrony (by omega : j < m)
        (by omega : max a b+2 ≤ m) h
      subst b
      have hit : T^[13] (X j) = T^[13] (X (j+r)) := by
        rw [er,← Nat.sub_add_cancel ha,iterate_add_apply,iterate_add_apply,h]
      have vr : ExactTwos (j+r) 3 := er.symm ▸ val
      obtain ⟨g,res⟩ := early_necessary (by omega : 2 ≤ r) (by omega) vr hit
      have eq : m=j+2 := by omega
      rw [eq] at h
      have no := (early_witness res).2.1
      by_cases small : a ≤ 12
      · apply (no ?_).elim
        rw [← Nat.sub_add_cancel small,iterate_add_apply,iterate_add_apply,h]
      omega
    · unfold ExactTwos at val
      have em : m=8 := by omega
      subst m
      exact (early_small ⟨j,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ h).elim
  · rintro ⟨res,eq,rfl,rfl⟩
    rw [← eq]
    exact (early_witness (by omega : j%8192=7622)).1

/-- On the winning residue, even including the adjacent predecessor
    introduces no additional contact in this square. -/
theorem first_thirteen {m j a b : ℕ} (res : m%8192=7624)
    (lt : j < m) (ha : a ≤ 13) (hb : b ≤ 13) :
    T^[a] (X j) = T^[b] (X m) ↔ j+2=m ∧ a=13 ∧ b=13 := by
  by_cases gap : j+2 ≤ m
  · have vm : ExactTwos m 3 := by unfold ExactTwos; omega
    rw [nonadjacent_thirteen vm gap ha hb,and_iff_right res]
  · have h : j=m-2+1 := by omega
    have sep := (early_witness (by omega : (m-2)%8192=7622)).2.2
    rw [← h,Nat.sub_add_cancel (by omega : 2 ≤ m)] at sep
    exact ⟨fun hit => (second_disjoint lt (by omega) sep a b ha hb hit).elim,
      fun z => (gap z.1.le).elim⟩

#print axioms nonadjacent_thirteen
#print axioms first_thirteen
end CollatzConjecture.MersenneResidues
