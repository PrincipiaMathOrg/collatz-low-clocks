import Collatz.Ledger.ShortcutHeightCap

/-!
# Opposite incoming parities in the same residue class

The number of classes is q, with q coprime to three. A conflict is
forced in a window whose size depends only on q and the first q+1
heights. The initial start can be any point of an injective orbit.
-/

namespace CollatzConjecture.ForcedParentConflict

open Function

private theorem twice (x : ℕ) :
    2 * shortcutStep x = (if Even x then 1 else 3) * x + (if Even x then 0 else 1) := by
  by_cases hx : Even x
  · have hm := Nat.even_iff.mp hx
    simp [shortcutStep, hx]
    omega
  · have hm : x % 2 ≠ 0 := fun he => hx (Nat.even_iff.mpr he)
    simp [shortcutStep, hx]
    omega

/-- One step of reverse transport doubles the known modulus. -/
theorem lift_one {m x y : ℕ} (hc : m.Coprime 3)
    (hh : Nat.ModEq m (shortcutStep x) (shortcutStep y))
    (hp : Even x ↔ Even y) : Nat.ModEq (2 * m) x y := by
  have h := hh.mul_left' 2
  rw [twice x, twice y] at h
  by_cases he : Even x
  · simpa [he, hp.mp he] using h
  · have hy : ¬ Even y := fun he' => he (hp.mpr he')
    simp only [ite_eq_right he, ite_eq_right hy] at h
    have h23 : Nat.Coprime 2 3 := by decide
    exact (Nat.ModEq.add_right_cancel' 1 h).cancel_left_of_coprime (h23.mul_left hc)

/-- With no conflict along the two stretches, a repeated residue lifts
all the way to their initial states. -/
theorem lift_many {q : ℕ} (hc : q.Coprime 3) (x y t : ℕ)
    (ht : Nat.ModEq q (shortcutStep^[t] x) (shortcutStep^[t] y))
    (ha : ∀ i < t, Nat.ModEq q (shortcutStep^[i+1] x) (shortcutStep^[i+1] y) →
      (Even (shortcutStep^[i] x) ↔ Even (shortcutStep^[i] y))) :
    Nat.ModEq (2^t * q) x y := by
  induction t generalizing x y with
  | zero => simpa using ht
  | succ t ih =>
    rw [iterate_succ_apply, iterate_succ_apply] at ht
    have hm := ih (shortcutStep x) (shortcutStep y) ht (by
      intro i hi
      simpa only [iterate_succ_apply] using ha (i+1) (Nat.succ_lt_succ hi))
    have hm' : Nat.ModEq q (shortcutStep x) (shortcutStep y) :=
      hm.of_dvd (dvd_mul_left _ _)
    have he : Even x ↔ Even y := ha 0 (by omega) (by simpa using hm')
    have hcop : Nat.Coprime (2^t * q) 3 :=
      ((by decide : Nat.Coprime 2 3).pow_left t).mul_left hc
    rw [pow_succ', mul_assoc]
    exact lift_one hcop hm he

/-- A finite collision criterion. Only unequal initial heights and
a bound on their size are needed. -/
theorem pair_conflict {q t x y : ℕ} (hc : q.Coprime 3)
    (hneq : x ≠ y) (hx : x < 2^t * q) (hy : y < 2^t * q)
    (ht : Nat.ModEq q (shortcutStep^[t] x) (shortcutStep^[t] y)) :
    ∃ i < t, Nat.ModEq q (shortcutStep^[i+1] x) (shortcutStep^[i+1] y) ∧
      ¬ (Even (shortcutStep^[i] x) ↔ Even (shortcutStep^[i] y)) := by
  by_contra! hf
  have h := lift_many hc x y t ht hf
  exact hneq (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h)

/-- Within the first L+q edges of an injective shortcut orbit, one pair
of targets agrees modulo q with opposite incoming parity. Only positions
0 through q need the height cap. -/
theorem window {q L x : ℕ} (hq : 0 < q) (hc : q.Coprime 3)
    (hi : Injective (fun j => shortcutStep^[j] x))
    (cap : ∀ d ≤ q, shortcutStep^[d] x < 2^L * q) :
    ∃ i j, i < j ∧ j < L + q ∧
      Nat.ModEq q (shortcutStep^[i+1] x) (shortcutStep^[j+1] x) ∧
      ¬ (Even (shortcutStep^[i] x) ↔ Even (shortcutStep^[j] x)) := by
  let f : ℕ → ℕ := fun i => shortcutStep^[L+i] x % q
  have hcard : (Finset.range q).card < (Finset.range (q+1)).card := by simp
  have hmem : ∀ a ∈ Finset.range (q+1), f a ∈ Finset.range q :=
    fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hp : ∃ a b : ℕ, a < b ∧ b ≤ q ∧ f a = f b := by
    obtain ⟨a, ha, b, hb, hn, he⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmem
    simp only [Finset.mem_range] at ha hb
    rcases lt_or_gt_of_ne hn with hab | hba
    · exact ⟨a, b, hab, by omega, he⟩
    · exact ⟨b, a, hba, by omega, he.symm⟩
  obtain ⟨a, b, hab, hb, he⟩ := hp
  let d := b-a
  have hd : 0 < d := by unfold d; omega
  have hdq : d ≤ q := by unfold d; omega
  have ht : Nat.ModEq q (shortcutStep^[L+a] x)
      (shortcutStep^[L+a] (shortcutStep^[d] x)) := by
    rw [← iterate_add_apply, show L+a+d = L+b by unfold d; omega]
    exact he
  have hneq : x ≠ shortcutStep^[d] x := by
    intro h
    have hh : 0 = d := hi (by simpa using h)
    omega
  have hh : 2^L * q ≤ (2:ℕ)^(L+a) * q :=
    Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i, hit, heq, hpar⟩ := pair_conflict hc hneq
    (lt_of_lt_of_le (by simpa using cap 0 (by omega)) hh)
    (lt_of_lt_of_le (cap d hdq) hh) ht
  refine ⟨i, i+d, by omega, by unfold d; omega, ?_, ?_⟩
  · rwa [← iterate_add_apply, show i+1+d = i+d+1 by omega] at heq
  · rwa [← iterate_add_apply] at hpar


/-- The doubled target is accessible from one of the specified sources. -/
def Mark (S : Finset ℕ) (z : ℕ) : Prop :=
  ∃ a ∈ S, ∃ k : ℕ, shortcutStep^[k] a = 2*z

private theorem clock_eq {x a i u v : ℕ}
    (hi : Injective (fun j => shortcutStep^[j] x))
    (hu : shortcutStep^[u] a = shortcutStep^[i] x)
    (hv : shortcutStep^[v] a = shortcutStep^[i] x) : u = v := by
  have aux (p q : ℕ) (hp : shortcutStep^[p] a = shortcutStep^[i] x)
      (hq : shortcutStep^[q] a = shortcutStep^[i] x) (hle : p ≤ q) : p = q := by
    have h : (q-p)+i = i := hi (by
      change shortcutStep^[(q-p)+i] x = shortcutStep^[i] x
      rw [iterate_add_apply, ← hp, ← iterate_add_apply, Nat.sub_add_cancel hle]
      exact hq.trans hp.symm)
    omega
  rcases le_total u v with h|h
  · exact aux u v hu hv h
  · exact (aux v u hv hu h).symm

/-- Once a source has visited the path, a later doubled target can only
be reached on an even departure. This excludes reusing an old arrival. -/
theorem inherited_even {x a d i u v : ℕ}
    (hi : Injective (fun j => shortcutStep^[j] x))
    (hd : d ≤ i) (hu : shortcutStep^[u] a = shortcutStep^[d] x)
    (hv : shortcutStep^[v] a = 2 * shortcutStep^[i+1] x) :
    Even (shortcutStep^[i] x) := by
  have hh : shortcutStep^[(i-d)+u] a = shortcutStep^[i] x := by
    rw [iterate_add_apply, hu, ← iterate_add_apply, Nat.sub_add_cancel hd]
  have h1 : shortcutStep^[((i-d)+u)+1] a = shortcutStep^[i+1] x := by
    rw [iterate_succ_apply', hh, iterate_succ_apply']
  have h2 : shortcutStep^[v+1] a = shortcutStep^[i+1] x := by
    rw [iterate_succ_apply', hv]
    simp [shortcutStep, even_two_mul]
  have he := clock_eq hi h1 h2
  have he' : (i-d)+u = v := by omega
  rw [he', hv] at hh
  exact hh ▸ even_two_mul _

/-- For every finite set of sources containing the original start, its
doubled-target accessibility agrees exactly with incoming parity on a tail. -/
theorem eventual_mark {x : ℕ} (hi : Injective (fun j => shortcutStep^[j] x))
    (S : Finset ℕ) (hx : x ∈ S) :
    ∃ N, ∀ i ≥ N, Mark S (shortcutStep^[i+1] x) ↔ Even (shortcutStep^[i] x) := by
  have one (a : ℕ) : ∃ N, ∀ i ≥ N, ∀ v : ℕ,
      shortcutStep^[v] a = 2 * shortcutStep^[i+1] x → Even (shortcutStep^[i] x) := by
    by_cases h : ∃ i v : ℕ, shortcutStep^[v] a = 2 * shortcutStep^[i+1] x
    · obtain ⟨i,v,hv⟩ := h
      have hit : shortcutStep^[v+1] a = shortcutStep^[i+1] x := by
        rw [iterate_succ_apply', hv]
        simp [shortcutStep, even_two_mul]
      exact ⟨i+1, fun _ hle _ hnext => inherited_even hi hle hit hnext⟩
    · exact ⟨0, fun i _ v hv => (h ⟨i,v,hv⟩).elim⟩
  choose B hB using one
  refine ⟨S.sup B, fun i hle => ⟨?_, ?_⟩⟩
  · rintro ⟨a,ha,v,hv⟩
    exact hB a i ((Finset.le_sup ha).trans hle) v hv
  · intro he
    refine ⟨x,hx,i,?_⟩
    rw [iterate_succ_apply', twice, if_pos he, if_pos he]
    simp

/-- No prime-to-three residue test can tell whether a doubled target
is reachable from S on an entire sufficiently late window. The modulus
can be chosen separately on every window, after seeing the path. -/
theorem marked_windows {x : ℕ} (hi : Injective (fun j => shortcutStep^[j] x))
    (S : Finset ℕ) (hx : x ∈ S) :
    ∃ N, ∀ b ≥ N, ∀ q L : ℕ, 0 < q → q.Coprime 3 →
      (∀ d ≤ q, shortcutStep^[d+b] x < 2^L * q) →
      ∃ i j, i < j ∧ j < L + q ∧
        Nat.ModEq q (shortcutStep^[i+1+b] x) (shortcutStep^[j+1+b] x) ∧
        ¬ (Mark S (shortcutStep^[i+1+b] x) ↔ Mark S (shortcutStep^[j+1+b] x)) := by
  obtain ⟨N,hN⟩ := eventual_mark hi S hx
  refine ⟨N, ?_⟩
  intro b hb q L hq hc hcap
  have hi' : Injective (fun j => shortcutStep^[j] (shortcutStep^[b] x)) := by
    intro i j h
    have he : i+b = j+b := hi (by
      simpa only [iterate_add_apply] using h)
    omega
  obtain ⟨i,j,hij,hj,hm,hp⟩ := window (L:=L) hq hc hi' (by
    intro d hd
    rw [← iterate_add_apply]
    exact hcap d hd)
  refine ⟨i,j,hij,hj,?_,?_⟩
  · simpa only [iterate_add_apply] using hm
  · rw [show i+1+b = i+b+1 by omega, show j+1+b = j+b+1 by omega,
      hN (i+b) (by omega), hN (j+b) (by omega)]
    simpa only [iterate_add_apply] using hp

end CollatzConjecture.ForcedParentConflict
